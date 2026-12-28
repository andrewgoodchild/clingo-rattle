//! Syntax trees of programs, `clingo_ast_t`. A node counts who has it, as its users do too.

use crate::attributes::*;
use crate::control::Location;
use crate::glue::*;
use crate::symbols::{Symbol, compare, put, stored};
use crate::{kinds, unpool};
use std::cell::UnsafeCell;
use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};
use std::cmp::Ordering;

unsafe extern "C" {
    safe fn glue_kind_name(kind: i32) -> *const u8;
    safe fn glue_attribute_name(attribute: i32) -> *const u8;
}

/// What an attribute has. The order is clingo's.
#[derive(Clone)]
pub enum Val {
    Num(i32),
    Sym(Symbol),
    At(Location),
    Str(&'static str),
    Node(Ast),
    Maybe(Option<Ast>),
    Strs(Vec<&'static str>),
    Nodes(Vec<Ast>),
}

pub struct Node {
    owners: AtomicUsize,
    pub kind: i32,
    values: UnsafeCell<Vec<(i32, Val)>>,
}

/// One owner of a node.
pub struct Ast(*mut Node);

impl Clone for Ast {
    fn clone(&self) -> Ast {
        unsafe { Ast::shared(self.0) }
    }
}

impl Drop for Ast {
    fn drop(&mut self) {
        if self.0.is_null() {
            return;
        }
        let prev = self.node().owners.fetch_sub(1, AtomicOrdering::AcqRel);
        if prev == 1 {
            std::sync::atomic::fence(AtomicOrdering::Acquire);
            drop(unsafe { Box::from_raw(self.0) });
        } else if prev == 0 {
            // Defensive guard against double-release underflow.
            self.node().owners.store(0, AtomicOrdering::Relaxed);
        }
    }
}

/// A string that stays, with a zero after it.
pub fn fixed(text: &str) -> &'static str {
    let at = stored(text);
    let mut size = 0;
    unsafe {
        while *at.add(size) != 0 {
            size += 1;
        }
        std::str::from_utf8_unchecked(std::slice::from_raw_parts(at, size))
    }
}

impl Ast {
    pub fn new(kind: i32, values: Vec<(i32, Val)>) -> Ast {
        Ast(Box::into_raw(Box::new(Node { owners: AtomicUsize::new(1), kind, values: UnsafeCell::new(values) })))
    }

    /// One more owner of a node that someone else has.
    pub unsafe fn shared(it: *mut Node) -> Ast {
        if !it.is_null() {
            unsafe { (*it).owners.fetch_add(1, AtomicOrdering::Relaxed) };
        }
        Ast(it)
    }

    /// Leaves this ownership to whoever gets the pointer.
    pub fn give(self) -> *mut Node {
        let it = self.0;
        std::mem::forget(self);
        it
    }

    pub fn pointer(&self) -> *mut Node {
        self.0
    }

    pub fn node(&self) -> &Node {
        unsafe { &*self.0 }
    }

    pub fn kind(&self) -> i32 {
        self.node().kind
    }

    /// No one keeps such a slice while an attribute is set.
    pub fn values(&self) -> &[(i32, Val)] {
        self.node().values()
    }

    pub fn find(&self, attribute: i32) -> Option<&Val> {
        self.values().iter().find(|it| it.0 == attribute).map(|it| &it.1)
    }

    pub fn number(&self, attribute: i32) -> i32 {
        match self.find(attribute) {
            Some(Val::Num(it)) => *it,
            _ => 0,
        }
    }

    pub fn string(&self, attribute: i32) -> &'static str {
        match self.find(attribute) {
            Some(Val::Str(it)) => *it,
            _ => "",
        }
    }

    pub fn nodes(&self, attribute: i32) -> &[Ast] {
        match self.find(attribute) {
            Some(Val::Nodes(it)) => it,
            _ => &[],
        }
    }

    /// The node there, if there is one.
    pub fn child(&self, attribute: i32) -> Option<&Ast> {
        match self.find(attribute) {
            Some(Val::Node(it)) | Some(Val::Maybe(Some(it))) => Some(it),
            _ => None,
        }
    }

    pub fn place(&self) -> Option<Location> {
        match self.find(LOCATION) {
            Some(Val::At(it)) => Some(*it),
            _ => None,
        }
    }

    /// A copy with other values for these attributes.
    pub fn with(&self, changes: &[(i32, Val)]) -> Ast {
        let mut values = self.values().to_vec();
        for (attribute, value) in changes.iter() {
            for it in values.iter_mut() {
                if it.0 == *attribute {
                    it.1 = value.clone();
                }
            }
        }
        Ast::new(self.kind(), values)
    }

    fn deep_copy(&self) -> Ast {
        let copy = |it: &Val| match it {
            Val::Node(it) => Val::Node(it.deep_copy()),
            Val::Maybe(Some(it)) => Val::Maybe(Some(it.deep_copy())),
            Val::Nodes(all) => Val::Nodes(all.iter().map(|it| it.deep_copy()).collect()),
            it => it.clone(),
        };
        Ast::new(self.kind(), self.values().iter().map(|it| (it.0, copy(&it.1))).collect())
    }

    /// Compares all but locations.
    fn compare(&self, other: &Ast) -> Ordering {
        if self.0 == other.0 {
            return Ordering::Equal;
        }
        let mut order = self.kind().cmp(&other.kind());
        let mut left = self.values().iter().filter(|it| it.0 != LOCATION);
        let mut right = other.values().iter().filter(|it| it.0 != LOCATION);
        while order == Ordering::Equal {
            order = match (left.next(), right.next()) {
                (None, None) => return order,
                (None, _) => Ordering::Less,
                (_, None) => Ordering::Greater,
                (Some(a), Some(b)) => a.1.compare(&b.1),
            };
        }
        order
    }

    fn hash(&self) -> u64 {
        let mut out = mixed(17, self.kind() as u64);
        for it in self.values().iter().filter(|it| it.0 != LOCATION) {
            out = mixed(out, it.0 as u64);
            out = match &it.1 {
                Val::Num(it) => mixed(out, *it as u64),
                Val::Sym(it) => mixed(out, *it),
                Val::At(_) => out,
                Val::Str(it) => mixed(out, it.as_ptr() as u64),
                Val::Node(it) => mixed(out, it.hash()),
                Val::Maybe(it) => mixed(out, it.as_ref().map_or(1, |it| it.hash())),
                Val::Strs(all) => all.iter().fold(mixed(out, all.len() as u64), |out, it| mixed(out, it.as_ptr() as u64)),
                Val::Nodes(all) => all.iter().fold(mixed(out, all.len() as u64), |out, it| mixed(out, it.hash())),
            };
        }
        out
    }
}

impl Node {
    pub fn values(&self) -> &[(i32, Val)] {
        unsafe { &*self.values.get() }
    }
}

fn mixed(a: u64, b: u64) -> u64 {
    let it = (a.rotate_left(23) ^ b).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    it ^ it >> 29
}

fn compare_lists(a: &[Ast], b: &[Ast]) -> Ordering {
    for i in 0..a.len().min(b.len()) {
        let order = a[i].compare(&b[i]);
        if order != Ordering::Equal {
            return order;
        }
    }
    a.len().cmp(&b.len())
}

impl Val {
    fn rank(&self) -> i32 {
        match self {
            Val::Num(_) => 0,
            Val::Sym(_) => 1,
            Val::At(_) => 2,
            Val::Str(_) => 3,
            Val::Node(_) => 4,
            Val::Maybe(_) => 5,
            Val::Strs(_) => 6,
            Val::Nodes(_) => 7,
        }
    }

    fn compare(&self, other: &Val) -> Ordering {
        match (self, other) {
            (Val::Num(a), Val::Num(b)) => a.cmp(b),
            (Val::Sym(a), Val::Sym(b)) => compare(*a, *b),
            (Val::Str(a), Val::Str(b)) => a.as_bytes().cmp(b.as_bytes()),
            (Val::Node(a), Val::Node(b)) => a.compare(b),
            (Val::Maybe(a), Val::Maybe(b)) => match (a, b) {
                (Some(a), Some(b)) => a.compare(b),
                _ => a.is_some().cmp(&b.is_some()),
            },
            (Val::Strs(a), Val::Strs(b)) => {
                for i in 0..a.len().min(b.len()) {
                    let order = a[i].as_bytes().cmp(b[i].as_bytes());
                    if order != Ordering::Equal {
                        return order;
                    }
                }
                a.len().cmp(&b.len())
            }
            (Val::Nodes(a), Val::Nodes(b)) => compare_lists(a, b),
            _ => self.rank().cmp(&other.rank()),
        }
    }
}

/// Where a pointer to a node points.
fn at<'a>(it: *mut Node) -> &'a Node {
    unsafe { &*it }
}

/// The value of an attribute, to read or to set.
fn value<'a>(it: *mut Node, attribute: i32) -> Done<&'a mut Val> {
    let node = at(it);
    match unsafe { &mut *node.values.get() }.iter_mut().find(|it| it.0 == attribute) {
        Some(it) => Ok(&mut it.1),
        None => {
            let names = unsafe { (string(glue_kind_name(node.kind)), string(glue_attribute_name(attribute))) };
            fail(&format!("ast '{}' does not have attribute '{}'", names.0, names.1))
        }
    }
}

const OTHER_TYPE: &str = "bad_variant_access";

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn glue_ast_new(kind: i32) -> *mut Node {
    Ast::new(kind, Vec::new()).give()
}

/// Adds a value of a node that is being built.
#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn glue_ast_put(it: *mut Node, attribute: i32, kind: i32, value: u64, size: usize) {
    if it.is_null() {
        return;
    }
    unsafe {
        let value = match kind {
            0 => Val::Num(value as i32),
            1 => Val::Sym(value),
            2 => {
                if value == 0 {
                    return;
                }
                Val::At((*(value as *const Location)).kept())
            }
            3 => Val::Str(fixed(&string(value as *const u8))),
            4 => {
                if value == 0 {
                    return;
                }
                Val::Node(Ast::shared(value as *mut Node))
            }
            5 => Val::Maybe(if value == 0 { None } else { Some(Ast::shared(value as *mut Node)) }),
            6 => Val::Strs(slice(value as *const *const u8, size).iter().map(|it| fixed(&string(*it))).collect()),
            _ => Val::Nodes(
                slice(value as *const *mut Node, size)
                    .iter()
                    .filter(|it| !it.is_null())
                    .map(|it| Ast::shared(*it))
                    .collect(),
            ),
        };
        (*at(it).values.get()).push((attribute, value));
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_acquire(it: *mut Node) {
    if !it.is_null() {
        std::mem::forget(unsafe { Ast::shared(it) });
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_ast_release(it: *mut Node) {
    if !it.is_null() {
        drop(Ast(it));
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_copy(it: *mut Node, out: *mut *mut Node) -> bool {
    unsafe { *out = Ast::new(at(it).kind, at(it).values().to_vec()).give() };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_deep_copy(it: *mut Node, out: *mut *mut Node) -> bool {
    unsafe { *out = Ast::shared(it).deep_copy().give() };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_less_than(a: *mut Node, b: *mut Node) -> bool {
    unsafe { Ast::shared(a).compare(&Ast::shared(b)) == Ordering::Less }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_equal(a: *mut Node, b: *mut Node) -> bool {
    unsafe { Ast::shared(a).compare(&Ast::shared(b)) == Ordering::Equal }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_hash(it: *mut Node) -> usize {
    unsafe { Ast::shared(it).hash() as usize }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_get_type(it: *mut Node, out: *mut i32) -> bool {
    unsafe { *out = at(it).kind };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_to_string_size(it: *mut Node, size: *mut usize) -> bool {
    unsafe { *size = Ast::shared(it).shown().len() + 1 };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_to_string(it: *mut Node, out: *mut u8, size: usize) -> bool {
    done(unsafe { give(&Ast::shared(it).shown(), out, size) })
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_unpool(it: *mut Node, which: i32, f: u64, data: u64) -> bool {
    let it = unsafe { Ast::shared(it) };
    let all = unpool::unpool(&it, which).unwrap_or_else(|| vec![it]);
    done(all.iter().try_for_each(|it| call(f, &[it.pointer() as u64, data])))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_has_attribute(it: *mut Node, attribute: i32, out: *mut bool) -> bool {
    unsafe { *out = at(it).values().iter().any(|it| it.0 == attribute) };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_type(it: *mut Node, attribute: i32, out: *mut i32) -> bool {
    unsafe { put(out, value(it, attribute).map(|it| it.rank())) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_get_number(it: *mut Node, attribute: i32, out: *mut i32) -> bool {
    let found = value(it, attribute).and_then(|it| if let Val::Num(it) = it { Ok(*it) } else { fail(OTHER_TYPE) });
    unsafe { put(out, found) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_get_symbol(it: *mut Node, attribute: i32, out: *mut Symbol) -> bool {
    let found = value(it, attribute).and_then(|it| if let Val::Sym(it) = it { Ok(*it) } else { fail(OTHER_TYPE) });
    unsafe { put(out, found) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_get_location(it: *mut Node, attribute: i32, out: *mut Location) -> bool {
    let found = value(it, attribute).and_then(|it| if let Val::At(it) = it { Ok(*it) } else { fail(OTHER_TYPE) });
    unsafe { put(out, found) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_get_string(it: *mut Node, attribute: i32, out: *mut *const u8) -> bool {
    let found = value(it, attribute).and_then(|it| if let Val::Str(it) = it { Ok(it.as_ptr()) } else { fail(OTHER_TYPE) });
    unsafe { put(out, found) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_get_ast(it: *mut Node, attribute: i32, out: *mut *mut Node) -> bool {
    let found = value(it, attribute).and_then(|it| if let Val::Node(it) = it { Ok(it.clone().give()) } else { fail(OTHER_TYPE) });
    unsafe { put(out, found) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_get_optional_ast(it: *mut Node, attribute: i32, out: *mut *mut Node) -> bool {
    let found = value(it, attribute).and_then(|it| match it {
        Val::Maybe(Some(it)) => Ok(it.clone().give()),
        Val::Maybe(None) => Ok(std::ptr::null_mut()),
        _ => fail(OTHER_TYPE),
    });
    unsafe { put(out, found) }
}

/// Sets an attribute that has this type already.
fn set(it: *mut Node, attribute: i32, new: Val) -> bool {
    let old = value(it, attribute).and_then(|slot| {
        if slot.rank() != new.rank() {
            return fail(OTHER_TYPE);
        }
        Ok(std::mem::replace(slot, new))
    });
    match old {
        Ok(old) => {
            drop(old);
            true
        }
        Err(err) => done(Err(err)),
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_ast_attribute_set_number(it: *mut Node, attribute: i32, new: i32) -> bool {
    set(it, attribute, Val::Num(new))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_ast_attribute_set_symbol(it: *mut Node, attribute: i32, new: Symbol) -> bool {
    set(it, attribute, Val::Sym(new))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_set_location(it: *mut Node, attribute: i32, new: *const Location) -> bool {
    set(it, attribute, Val::At(unsafe { (*new).kept() }))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_set_string(it: *mut Node, attribute: i32, new: *const u8) -> bool {
    set(it, attribute, Val::Str(fixed(&unsafe { string(new) })))
}

fn given(it: *mut Node) -> Done<Ast> {
    if it.is_null() { fail("ast must not be null") } else { Ok(unsafe { Ast::shared(it) }) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_ast_attribute_set_ast(it: *mut Node, attribute: i32, new: *mut Node) -> bool {
    match given(new) {
        Ok(new) => set(it, attribute, Val::Node(new)),
        Err(it) => done(Err(it)),
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_ast_attribute_set_optional_ast(it: *mut Node, attribute: i32, new: *mut Node) -> bool {
    set(it, attribute, Val::Maybe(given(new).ok()))
}

fn strings<'a>(it: *mut Node, attribute: i32) -> Done<&'a mut Vec<&'static str>> {
    if let Val::Strs(it) = value(it, attribute)? { Ok(it) } else { fail(OTHER_TYPE) }
}

fn list<'a>(it: *mut Node, attribute: i32) -> Done<&'a mut Vec<Ast>> {
    if let Val::Nodes(it) = value(it, attribute)? { Ok(it) } else { fail(OTHER_TYPE) }
}

fn within(at: usize, end: usize) -> Done {
    if at < end { Ok(()) } else { fail("index out of range") }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_get_string_at(it: *mut Node, attribute: i32, i: usize, out: *mut *const u8) -> bool {
    unsafe { put(out, strings(it, attribute).and_then(|it| within(i, it.len()).map(|_| it[i].as_ptr()))) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_set_string_at(it: *mut Node, attribute: i32, i: usize, new: *const u8) -> bool {
    let new = fixed(&unsafe { string(new) });
    done(strings(it, attribute).and_then(|it| within(i, it.len()).map(|_| it[i] = new)))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_insert_string_at(it: *mut Node, attribute: i32, i: usize, new: *const u8) -> bool {
    let new = fixed(&unsafe { string(new) });
    done(strings(it, attribute).and_then(|it| within(i, it.len() + 1).map(|_| it.insert(i, new))))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_ast_attribute_delete_string_at(it: *mut Node, attribute: i32, i: usize) -> bool {
    done(strings(it, attribute).and_then(|it| {
        within(i, it.len())?;
        it.remove(i);
        Ok(())
    }))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_size_string_array(it: *mut Node, attribute: i32, size: *mut usize) -> bool {
    unsafe { put(size, strings(it, attribute).map(|it| it.len())) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_get_ast_at(it: *mut Node, attribute: i32, i: usize, out: *mut *mut Node) -> bool {
    unsafe { put(out, list(it, attribute).and_then(|it| within(i, it.len()).map(|_| it[i].clone().give()))) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_ast_attribute_set_ast_at(it: *mut Node, attribute: i32, i: usize, new: *mut Node) -> bool {
    let old = given(new).and_then(|new| {
        let all = list(it, attribute)?;
        within(i, all.len())?;
        Ok(std::mem::replace(&mut all[i], new))
    });
    match old {
        Ok(old) => {
            drop(old);
            true
        }
        Err(err) => done(Err(err)),
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_ast_attribute_insert_ast_at(it: *mut Node, attribute: i32, i: usize, new: *mut Node) -> bool {
    done(given(new).and_then(|new| {
        let all = list(it, attribute)?;
        within(i, all.len() + 1)?;
        all.insert(i, new);
        Ok(())
    }))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_ast_attribute_delete_ast_at(it: *mut Node, attribute: i32, i: usize) -> bool {
    let old = list(it, attribute).and_then(|it| {
        within(i, it.len())?;
        Ok(it.remove(i))
    });
    match old {
        Ok(old) => {
            drop(old);
            true
        }
        Err(err) => done(Err(err)),
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_attribute_size_ast_array(it: *mut Node, attribute: i32, size: *mut usize) -> bool {
    unsafe { put(size, list(it, attribute).map(|it| it.len())) }
}

/// The name and the parameters that a `#program` gives.
pub fn part(it: &Ast) -> Option<(String, Vec<String>)> {
    if it.kind() != kinds::PROGRAM {
        return None;
    }
    Some((it.string(NAME).to_string(), it.nodes(PARAMETERS).iter().map(|it| it.string(NAME).to_string()).collect()))
}
