//! Symbols, signatures and strings. Each is stored once and never goes away, as with clingo, so that a symbol is just its
//! address and a tag.

use crate::glue::{Done, done, fail, give, slice, string, terminated};
use grounder::values::{Value, Values};
use std::cmp::Ordering;
use std::collections::HashMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicPtr, Ordering as Order};

pub type Symbol = u64;

pub const INF: u64 = 0;
pub const NUM: u64 = 1;
pub const STR: u64 = 4;
pub const FUN: u64 = 5;
pub const SUP: u64 = 7;

/// What a string or a function is.
pub struct Entry {
    pub text: String,
    pub name: Vec<u8>,
    pub is_positive: bool,
    pub args: Vec<Symbol>,
}

pub struct Signature {
    pub text: String,
    name: *const u8,
    pub arity: u32,
    pub is_positive: bool,
}

struct Store {
    entries: HashMap<(u64, bool, String, Vec<Symbol>), Symbol>,
    signatures: HashMap<(String, u32, bool), u64>,
    strings: HashMap<String, *const u8>,
}

static LOCK: Mutex<bool> = Mutex::new(false);
static STORE: AtomicPtr<Store> = AtomicPtr::new(std::ptr::null_mut());

fn with<T>(f: impl FnOnce(&mut Store) -> T) -> T {
    let guard = LOCK.lock();
    let mut store = STORE.load(Order::Acquire);
    if store.is_null() {
        store = Box::into_raw(Box::new(Store { entries: HashMap::new(), signatures: HashMap::new(), strings: HashMap::new() }));
        STORE.store(store, Order::Release);
    }
    // Only one thread is here.
    let out = f(unsafe { &mut *store });
    drop(guard);
    out
}

/// A string that stays where it is.
pub fn stored(text: &str) -> *const u8 {
    with(|store| match store.strings.get(text) {
        Some(it) => *it,
        None => {
            let it = Box::leak(Box::new(terminated(text))).as_ptr();
            store.strings.insert(text.to_string(), it);
            it
        }
    })
}

fn add(tag: u64, is_positive: bool, text: &str, args: &[Symbol]) -> Symbol {
    with(|store| {
        let key = (tag, is_positive, text.to_string(), args.to_vec());
        if let Some(it) = store.entries.get(&key) {
            return *it;
        }
        let entry = Box::into_raw(Box::new(Entry { text: text.to_string(), name: terminated(text), is_positive, args: args.to_vec() }));
        debug_assert!((entry as u64) & 7 == 0);
        let symbol = (entry as u64) | tag;
        store.entries.insert(key, symbol);
        symbol
    })
}

pub fn number(it: i32) -> Symbol {
    (it as u32 as u64) << 3 | NUM
}

pub fn text(it: &str) -> Symbol {
    add(STR, true, it, &[])
}

pub fn function(name: &str, args: &[Symbol], is_positive: bool) -> Symbol {
    add(FUN, is_positive, name, args)
}

pub fn tag(symbol: Symbol) -> u64 {
    symbol & 7
}

pub fn number_of(symbol: Symbol) -> i32 {
    (symbol >> 3) as u32 as i32
}

/// Only for strings and functions.
pub fn entry(symbol: Symbol) -> &'static Entry {
    debug_assert!(matches!(tag(symbol), STR | FUN));
    unsafe { &*((symbol & !7) as *const Entry) }
}

pub fn compare(a: Symbol, b: Symbol) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    // Constants come before strings, and functions after.
    let rank = |it: Symbol| match tag(it) {
        FUN if entry(it).args.is_empty() && !entry(it).text.is_empty() => 2,
        it => it,
    };
    let order = rank(a).cmp(&rank(b));
    if order != Ordering::Equal {
        return order;
    }
    match tag(a) {
        NUM => number_of(a).cmp(&number_of(b)),
        STR => entry(a).text.cmp(&entry(b).text),
        _ => {
            let (x, y) = (entry(a), entry(b));
            let mut order = y.is_positive.cmp(&x.is_positive).then(x.args.len().cmp(&y.args.len())).then_with(|| x.text.cmp(&y.text));
            for i in 0..x.args.len() {
                if order != Ordering::Equal {
                    break;
                }
                order = compare(x.args[i], y.args[i]);
            }
            order
        }
    }
}

/// A string as it is written in a program.
pub fn quoted(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('\n', "\\n").replace('"', "\\\""))
}

pub fn show(symbol: Symbol, out: &mut String) {
    match tag(symbol) {
        INF => out.push_str("#inf"),
        SUP => out.push_str("#sup"),
        NUM => out.push_str(&number_of(symbol).to_string()),
        STR => out.push_str(&quoted(&entry(symbol).text)),
        _ => {
            let it = entry(symbol);
            if !it.is_positive {
                out.push('-');
            }
            out.push_str(&it.text);
            if !it.args.is_empty() || it.text.is_empty() {
                out.push('(');
                for i in 0..it.args.len() {
                    if i > 0 {
                        out.push(',');
                    }
                    show(it.args[i], out);
                }
                out.push_str(if it.args.len() == 1 && it.text.is_empty() { ",)" } else { ")" });
            }
        }
    }
}

pub fn shown(symbol: Symbol) -> String {
    let mut out = String::new();
    show(symbol, &mut out);
    out
}

/// The symbols of one control's values, and the other way round.
#[derive(Default)]
pub struct Names {
    symbols: Vec<Symbol>,
    values: HashMap<Symbol, u32>,
}

/// Marks a value whose symbol isn't known yet. No symbol has this tag.
const UNKNOWN: u64 = 6;

impl Names {
    pub fn symbol(&mut self, id: u32, values: &Values) -> Symbol {
        if self.symbols.len() < values.len() {
            self.symbols.resize(values.len(), UNKNOWN);
        }
        if self.symbols[id as usize] != UNKNOWN {
            return self.symbols[id as usize];
        }
        let named = |name: u32, args: &[Symbol]| {
            let name = values.name_of(name);
            match name.strip_prefix('-') {
                Some(rest) => function(rest, args, false),
                None => function(name, args, true),
            }
        };
        let symbol = match values.get(id) {
            Value::Inf => INF,
            Value::Sup => SUP,
            Value::Num(it) => number(it as i32),
            Value::Str(it) => text(values.name_of(it)),
            Value::Sym(it) => named(it, &[]),
            Value::Fun(name, all) => {
                let args: Vec<Symbol> = all.iter().map(|it| self.symbol(*it, values)).collect();
                named(name, &args)
            }
        };
        self.symbols[id as usize] = symbol;
        self.values.insert(symbol, id);
        symbol
    }

    pub fn value(&mut self, symbol: Symbol, values: &mut Values) -> u32 {
        if let Some(it) = self.values.get(&symbol) {
            return *it;
        }
        let id = match tag(symbol) {
            INF => values.add(Value::Inf),
            SUP => values.add(Value::Sup),
            NUM => values.add(Value::Num(number_of(symbol) as i64)),
            STR => {
                let name = values.name(&entry(symbol).text);
                values.add(Value::Str(name))
            }
            _ => {
                let it = entry(symbol);
                let args: Vec<u32> = it.args.iter().map(|it| self.value(*it, values)).collect();
                let name = values.name(&format!("{}{}", if it.is_positive { "" } else { "-" }, it.text));
                values.add(if args.is_empty() { Value::Sym(name) } else { Value::Fun(name, &args) })
            }
        };
        self.values.insert(symbol, id);
        id
    }
}

pub fn signature(name: &str, arity: u32, is_positive: bool) -> u64 {
    let at = stored(name);
    with(|store| {
        let key = (name.to_string(), arity, is_positive);
        *store.signatures.entry(key).or_insert_with(|| {
            Box::into_raw(Box::new(Signature { text: name.to_string(), name: at, arity, is_positive })) as u64
        })
    })
}

pub fn signature_of(it: u64) -> &'static Signature {
    unsafe { &*(it as *const Signature) }
}

fn mix(it: u64) -> usize {
    let mut it = it.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    it ^= it >> 32;
    it.wrapping_mul(0xD6E8_FEB8_6659_FD93) as usize
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_signature_create(name: *const u8, arity: u32, positive: bool, out: *mut u64) -> bool {
    unsafe { *out = signature(&string(name), arity, positive) };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_signature_name(it: u64) -> *const u8 {
    signature_of(it).name
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_signature_arity(it: u64) -> u32 {
    signature_of(it).arity
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_signature_is_positive(it: u64) -> bool {
    signature_of(it).is_positive
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_signature_is_negative(it: u64) -> bool {
    !signature_of(it).is_positive
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_signature_is_equal_to(a: u64, b: u64) -> bool {
    a == b
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_signature_is_less_than(a: u64, b: u64) -> bool {
    let (a, b) = (signature_of(a), signature_of(b));
    b.is_positive.cmp(&a.is_positive).then(a.arity.cmp(&b.arity)).then_with(|| a.text.cmp(&b.text)) == Ordering::Less
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_signature_hash(it: u64) -> usize {
    mix(it)
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_create_number(it: i32, out: *mut Symbol) {
    unsafe { *out = number(it) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_create_supremum(out: *mut Symbol) {
    unsafe { *out = SUP }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_create_infimum(out: *mut Symbol) {
    unsafe { *out = INF }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_create_string(it: *const u8, out: *mut Symbol) -> bool {
    unsafe { *out = text(&string(it)) };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_create_id(name: *const u8, positive: bool, out: *mut Symbol) -> bool {
    unsafe { *out = function(&string(name), &[], positive) };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_create_function(name: *const u8, args: *const Symbol, size: usize, positive: bool, out: *mut Symbol) -> bool {
    unsafe {
        let name = string(name);
        if !positive && name.is_empty() {
            return done(fail("tuples must not have signs"));
        }
        *out = function(&name, slice(args, size), positive);
    }
    true
}

fn expect(symbol: Symbol, is_it: bool) -> Done<&'static Entry> {
    if is_it { Ok(entry(symbol)) } else { fail("unexpected") }
}

/// Runs what may fail and stores what it gives.
pub unsafe fn put<T>(out: *mut T, result: Done<T>) -> bool {
    done(result.map(|it| unsafe { *out = it }))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_number(symbol: Symbol, out: *mut i32) -> bool {
    unsafe { put(out, if tag(symbol) == NUM { Ok(number_of(symbol)) } else { fail("unexpected") }) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_name(symbol: Symbol, out: *mut *const u8) -> bool {
    unsafe { put(out, expect(symbol, tag(symbol) == FUN).map(|it| it.name.as_ptr())) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_string(symbol: Symbol, out: *mut *const u8) -> bool {
    unsafe { put(out, expect(symbol, tag(symbol) == STR).map(|it| it.name.as_ptr())) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_is_positive(symbol: Symbol, out: *mut bool) -> bool {
    unsafe { put(out, expect(symbol, tag(symbol) == FUN).map(|it| it.is_positive)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_is_negative(symbol: Symbol, out: *mut bool) -> bool {
    unsafe { put(out, expect(symbol, tag(symbol) == FUN).map(|it| !it.is_positive)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_arguments(symbol: Symbol, out: *mut *const Symbol, size: *mut usize) -> bool {
    done(expect(symbol, tag(symbol) == FUN).map(|it| unsafe {
        *out = it.args.as_ptr();
        *size = it.args.len();
    }))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_symbol_type(symbol: Symbol) -> i32 {
    tag(symbol) as i32
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_to_string_size(symbol: Symbol, size: *mut usize) -> bool {
    unsafe { *size = shown(symbol).len() + 1 };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbol_to_string(symbol: Symbol, out: *mut u8, size: usize) -> bool {
    done(unsafe { give(&shown(symbol), out, size) })
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_symbol_is_equal_to(a: Symbol, b: Symbol) -> bool {
    a == b
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_symbol_is_less_than(a: Symbol, b: Symbol) -> bool {
    compare(a, b) == Ordering::Less
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_symbol_hash(symbol: Symbol) -> usize {
    mix(symbol)
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_add_string(it: *const u8, out: *mut *const u8) -> bool {
    unsafe { *out = stored(&string(it)) };
    true
}
