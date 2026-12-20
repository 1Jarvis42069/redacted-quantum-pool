//! Index-addressed chunk iterators for the serial `p3-maybe-rayon` backend.
//!
//! `par_chunks*` used to return `std` chunk iterators, whose `for_each` is always
//! serial. These types do the same split, and their inherent `for_each` /
//! `for_each_init` / `enumerate` run through `wasm_pool` when the closure is
//! `Fn + Sync`. `zip` is left to `Iterator`: an inherent `zip` would hide the
//! std one, and FRI zips these chunks with iterators that are not index-split.
//!
//! `Iterator::for_each` cannot grow a `Sync` bound, so an opaque `impl Iterator`
//! (the return of `par_row_chunks` in `p3-matrix`) stays serial. Call sites that
//! name these types directly, including `.enumerate().for_each_init`, do not.

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
use alloc::vec::Vec;
#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
use core::cell::UnsafeCell;
use core::iter::{ExactSizeIterator, Iterator};
use core::marker::PhantomData;

/// One worker's scratch. Only that worker writes the cell, and only after
/// `parallel_for_id` has handed it this slot.
#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
struct Slot<S> {
    cell: UnsafeCell<Option<S>>,
}

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
unsafe impl<S: Send> Sync for Slot<S> {}

/// How many worker ids `for_each_init` can address. Coordinator is 0,
/// helpers take 1, 2, ... The wasm harness we ship uses at most 8 threads.
#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
const INIT_SLOTS: usize = 64;

pub trait IndexSplit {
    type Item;
    type Raw: Copy + Sync;
    fn split_raw(&self) -> Self::Raw;
    fn split_len(&self) -> usize;
    /// # Safety
    /// `rel < split_len()`, and each `rel` is used for at most one live item.
    /// Mutable items must not overlap.
    unsafe fn at(raw: Self::Raw, rel: usize) -> Self::Item;
}

fn drive<F>(n: usize, f: F)
where
    F: Fn(usize) + Sync,
{
    #[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
    {
        crate::wasm_pool::parallel_for(n, f);
    }
    #[cfg(not(all(target_arch = "wasm32", target_feature = "atomics")))]
    {
        for i in 0..n {
            f(i);
        }
    }
}

fn drive_init<S, INIT, OP>(n: usize, init: INIT, op: OP)
where
    S: Send,
    INIT: Fn() -> S + Sync,
    OP: Fn(usize, &mut S) + Sync,
{
    #[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
    {
        let slots: Vec<Slot<S>> = (0..INIT_SLOTS)
            .map(|_| Slot {
                cell: UnsafeCell::new(None),
            })
            .collect();
        let slots_ptr = slots.as_ptr() as usize;
        crate::wasm_pool::parallel_for_id(n, move |i, wid| {
            assert!(wid < INIT_SLOTS, "worker id exceeds for_each_init slots");
            let state = unsafe {
                &mut *((*(slots_ptr as *const Slot<S>).add(wid)).cell.get())
            };
            if state.is_none() {
                *state = Some(init());
            }
            op(i, state.as_mut().unwrap());
        });
        // `slots` stays alive until the pool returns.
        drop(slots);
    }
    #[cfg(not(all(target_arch = "wasm32", target_feature = "atomics")))]
    {
        let mut state = init();
        for i in 0..n {
            op(i, &mut state);
        }
    }
}

macro_rules! drive_methods {
    () => {
        pub fn for_each<F>(self, f: F)
        where
            F: Fn(<Self as IndexSplit>::Item) + Sync,
        {
            let n = self.split_len();
            let raw = self.split_raw();
            drive(n, move |i| {
                let item = unsafe { <Self as IndexSplit>::at(raw, i) };
                f(item);
            });
        }

        pub fn for_each_init<INIT, OP, S>(self, init: INIT, op: OP)
        where
            S: Send,
            INIT: Fn() -> S + Sync,
            OP: Fn(&mut S, <Self as IndexSplit>::Item) + Sync,
        {
            let n = self.split_len();
            let raw = self.split_raw();
            drive_init(n, init, move |i, state| {
                let item = unsafe { <Self as IndexSplit>::at(raw, i) };
                op(state, item);
            });
        }

        pub fn enumerate(self) -> ParEnum<Self> {
            ParEnum { inner: self, count: 0 }
        }

        // No inherent `zip`. An inherent method shadows `Iterator::zip` even when
        // its bound fails, and FRI zips these chunks with opaque `par_rows()` /
        // `par_iter()` values that are not index-split. Those stay serial.

        pub fn map<Out, FM>(self, f: FM) -> ParMap<Self, FM>
        where
            FM: FnMut(<Self as IndexSplit>::Item) -> Out,
        {
            ParMap { inner: self, f }
        }
    };
}

#[derive(Clone, Copy)]
pub struct SliceRaw {
    ptr: usize,
    len: usize,
    cs: usize,
    exact: bool,
    origin: usize,
}

fn nchunks(len: usize, cs: usize, exact: bool) -> usize {
    if exact {
        len / cs
    } else {
        len.div_ceil(cs)
    }
}

fn chunk_range(len: usize, cs: usize, exact: bool, abs: usize) -> (usize, usize) {
    let start = abs * cs;
    if exact {
        (start, start + cs)
    } else {
        (start, (start + cs).min(len))
    }
}

pub struct ParChunks<'a, T> {
    raw: SliceRaw,
    _lt: PhantomData<&'a [T]>,
}

impl<'a, T: Sync> ParChunks<'a, T> {
    pub fn new(slice: &'a [T], chunk_size: usize, exact: bool) -> Self {
        assert!(chunk_size != 0, "chunk size must be non-zero");
        Self {
            raw: SliceRaw {
                ptr: slice.as_ptr() as usize,
                len: slice.len(),
                cs: chunk_size,
                exact,
                origin: 0,
            },
            _lt: PhantomData,
        }
    }

    drive_methods!();
}

impl<'a, T: Sync> IndexSplit for ParChunks<'a, T> {
    type Item = &'a [T];
    type Raw = SliceRaw;

    fn split_raw(&self) -> SliceRaw {
        self.raw
    }

    fn split_len(&self) -> usize {
        nchunks(self.raw.len, self.raw.cs, self.raw.exact).saturating_sub(self.raw.origin)
    }

    unsafe fn at(raw: SliceRaw, rel: usize) -> Self::Item {
        let (start, end) = chunk_range(raw.len, raw.cs, raw.exact, raw.origin + rel);
        unsafe { core::slice::from_raw_parts((raw.ptr as *const T).add(start), end - start) }
    }
}

impl<'a, T: Sync> Iterator for ParChunks<'a, T> {
    type Item = &'a [T];

    fn next(&mut self) -> Option<Self::Item> {
        if self.split_len() == 0 {
            return None;
        }
        let item = unsafe { <Self as IndexSplit>::at(self.raw, 0) };
        self.raw.origin += 1;
        Some(item)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.split_len();
        (n, Some(n))
    }
}

impl<'a, T: Sync> ExactSizeIterator for ParChunks<'a, T> {}

pub struct ParChunksMut<'a, T> {
    raw: SliceRaw,
    _lt: PhantomData<&'a mut [T]>,
}

impl<'a, T: Send> ParChunksMut<'a, T> {
    pub fn new(slice: &'a mut [T], chunk_size: usize, exact: bool) -> Self {
        assert!(chunk_size != 0, "chunk size must be non-zero");
        Self {
            raw: SliceRaw {
                ptr: slice.as_mut_ptr() as usize,
                len: slice.len(),
                cs: chunk_size,
                exact,
                origin: 0,
            },
            _lt: PhantomData,
        }
    }

    drive_methods!();
}

impl<'a, T: Send> IndexSplit for ParChunksMut<'a, T> {
    type Item = &'a mut [T];
    type Raw = SliceRaw;

    fn split_raw(&self) -> SliceRaw {
        self.raw
    }

    fn split_len(&self) -> usize {
        nchunks(self.raw.len, self.raw.cs, self.raw.exact).saturating_sub(self.raw.origin)
    }

    unsafe fn at(raw: SliceRaw, rel: usize) -> Self::Item {
        let (start, end) = chunk_range(raw.len, raw.cs, raw.exact, raw.origin + rel);
        unsafe { core::slice::from_raw_parts_mut((raw.ptr as *mut T).add(start), end - start) }
    }
}

impl<'a, T: Send> Iterator for ParChunksMut<'a, T> {
    type Item = &'a mut [T];

    fn next(&mut self) -> Option<Self::Item> {
        if self.split_len() == 0 {
            return None;
        }
        let item = unsafe { <Self as IndexSplit>::at(self.raw, 0) };
        self.raw.origin += 1;
        Some(item)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.split_len();
        (n, Some(n))
    }
}

impl<'a, T: Send> ExactSizeIterator for ParChunksMut<'a, T> {}

#[derive(Clone, Copy)]
pub struct EnumRaw<R> {
    count: usize,
    inner: R,
}

pub struct ParEnum<I> {
    inner: I,
    count: usize,
}

impl<I: IndexSplit> IndexSplit for ParEnum<I> {
    type Item = (usize, I::Item);
    type Raw = EnumRaw<I::Raw>;

    fn split_raw(&self) -> Self::Raw {
        EnumRaw {
            count: self.count,
            inner: self.inner.split_raw(),
        }
    }

    fn split_len(&self) -> usize {
        self.inner.split_len()
    }

    unsafe fn at(raw: Self::Raw, rel: usize) -> Self::Item {
        (raw.count + rel, unsafe { I::at(raw.inner, rel) })
    }
}

impl<I: IndexSplit> ParEnum<I> {
    drive_methods!();
}

impl<I> Iterator for ParEnum<I>
where
    I: Iterator + IndexSplit,
{
    type Item = (usize, <I as Iterator>::Item);

    fn next(&mut self) -> Option<Self::Item> {
        let item = self.inner.next()?;
        let i = self.count;
        self.count += 1;
        Some((i, item))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

impl<I> ExactSizeIterator for ParEnum<I> where I: ExactSizeIterator + IndexSplit {}

pub struct ParMap<I, F> {
    inner: I,
    f: F,
}

impl<I: Iterator, F, B> Iterator for ParMap<I, F>
where
    F: FnMut(I::Item) -> B,
{
    type Item = B;

    fn next(&mut self) -> Option<B> {
        self.inner.next().map(&mut self.f)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

impl<I, F, B> ExactSizeIterator for ParMap<I, F>
where
    I: ExactSizeIterator,
    F: FnMut(I::Item) -> B,
{
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use alloc::vec::Vec;
    use core::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn chunks_match_std() {
        let v: Vec<u32> = (0..10).collect();
        let got: Vec<Vec<u32>> = ParChunks::new(&v, 3, false).map(|c| c.to_vec()).collect();
        let expect: Vec<Vec<u32>> = v.chunks(3).map(|c| c.to_vec()).collect();
        assert_eq!(got, expect);
        let got: Vec<Vec<u32>> = ParChunks::new(&v, 3, true).map(|c| c.to_vec()).collect();
        let expect: Vec<Vec<u32>> = v.chunks_exact(3).map(|c| c.to_vec()).collect();
        assert_eq!(got, expect);
    }

    #[test]
    fn enumerate_for_each_writes_by_index() {
        let v: Vec<u32> = (0..10).collect();
        let mut out = vec![0u32; 3];
        let p = out.as_mut_ptr() as usize;
        ParChunks::new(&v, 3, true).enumerate().for_each(move |(i, c)| {
            unsafe { *(p as *mut u32).add(i) = c.iter().sum() };
        });
        assert_eq!(out, vec![3, 12, 21]);
    }

    #[test]
    fn zip_for_each_pairs_by_index() {
        let a = [1u32, 2, 3, 4];
        let b = [10u32, 20, 30, 40];
        let mut out = [0u32; 2];
        let p = out.as_mut_ptr() as usize;
        ParChunks::new(&a, 2, true)
            .zip(ParChunks::new(&b, 2, true))
            .enumerate()
            .for_each(move |(i, (x, y))| {
                unsafe { *(p as *mut u32).add(i) = x[0] + y[0] };
            });
        assert_eq!(out, [11, 33]);
    }

    #[test]
    fn chunks_mut_for_each_is_disjoint() {
        let mut v = vec![0u32; 8];
        ParChunksMut::new(&mut v, 2, true)
            .enumerate()
            .for_each(|(i, c)| {
                c[0] = i as u32;
                c[1] = i as u32;
            });
        assert_eq!(v, vec![0, 0, 1, 1, 2, 2, 3, 3]);
    }

    #[test]
    fn for_each_init_runs_init_once_serially() {
        let calls = AtomicUsize::new(0);
        let mut v = vec![0u32; 4];
        ParChunksMut::new(&mut v, 1, true)
            .enumerate()
            .for_each_init(
                || {
                    calls.fetch_add(1, Ordering::Relaxed);
                    5u32
                },
                |state, (_i, c)| c[0] = *state,
            );
        assert_eq!(calls.load(Ordering::Relaxed), 1);
        assert_eq!(v, vec![5, 5, 5, 5]);
    }
}
