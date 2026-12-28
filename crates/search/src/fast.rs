//! Reads and writes that cost little. They are checked as others are, but `all[i]` also notes where in the source it is,
//! each time, and that takes longer than the read itself.

#[inline(always)]
pub fn read<T: Copy>(all: &[T], i: usize) -> T {
    match all.get(i) {
        Some(it) => *it,
        None => gone(),
    }
}

#[inline(always)]
pub fn put<T>(all: &mut [T], i: usize, value: T) {
    match all.get_mut(i) {
        Some(it) => *it = value,
        None => gone(),
    }
}

#[inline(always)]
pub fn of<T>(all: &mut [T], i: usize) -> &mut T {
    match all.get_mut(i) {
        Some(it) => it,
        None => gone(),
    }
}

/// The place after this one, for a loop that checks it before it is used.
#[inline(always)]
pub fn next(i: usize) -> usize {
    i.wrapping_add(1)
}

#[cold]
#[inline(never)]
fn gone() -> ! {
    panic!("no such place")
}

/// Reads one of many small numbers.
#[inline(always)]
pub fn small(all: &[u32], i: usize) -> usize {
    read(all, i) as usize
}

#[inline(always)]
pub fn set_small(all: &mut [u32], i: usize, it: usize) {
    put(all, i, it as u32);
}
