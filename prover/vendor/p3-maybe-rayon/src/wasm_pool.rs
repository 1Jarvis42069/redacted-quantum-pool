//! Lock-free wasm32 shared-memory pool. One job at a time.
//! A `parallel_for` entered while a job is already running executes on the
//! calling thread only, so nested `par_*` loops cannot deadlock the pool.

use core::arch::wasm32::{memory_atomic_notify, memory_atomic_wait32};
use core::sync::atomic::{AtomicI32, AtomicU32, AtomicUsize, Ordering};

static NUM_WORKERS: AtomicI32 = AtomicI32::new(0);
static NEXT_WORKER: AtomicUsize = AtomicUsize::new(0);
static DEPTH: AtomicU32 = AtomicU32::new(0);
static JOB_EPOCH: AtomicI32 = AtomicI32::new(0);
static JOB_NEXT: AtomicUsize = AtomicUsize::new(0);
static JOB_TOTAL: AtomicUsize = AtomicUsize::new(0);
static JOB_PER: AtomicUsize = AtomicUsize::new(0);
static JOB_TASKS: AtomicUsize = AtomicUsize::new(0);
static JOB_REMAINING: AtomicI32 = AtomicI32::new(0);
static JOB_FN: AtomicUsize = AtomicUsize::new(0);
static JOB_CTX: AtomicUsize = AtomicUsize::new(0);

/// True while the coordinator is inside `publish_and_run` (including the wait).
/// Nested `parallel_for` sees this and runs inline. A global counter is enough:
/// the pool never has two jobs, and every worker of the current job is already
/// inside it.
pub(crate) fn in_job() -> bool {
    DEPTH.load(Ordering::Acquire) > 0
}

/// At most this many tasks. Larger loops run contiguous index ranges so a
/// 2^22 element loop does not pay an atomic fetch per element.
const MAX_TASKS: usize = 2048;

fn plan(total: usize) -> (usize, usize) {
    let tasks = total.min(MAX_TASKS);
    let per = total.div_ceil(tasks);
    (total.div_ceil(per), per)
}

#[inline(always)]
fn run_job_items(worker_id: usize) {
    let total = JOB_TOTAL.load(Ordering::Acquire);
    let per = JOB_PER.load(Ordering::Acquire);
    let tasks = JOB_TASKS.load(Ordering::Acquire);
    let fn_addr = JOB_FN.load(Ordering::Acquire);
    let ctx = JOB_CTX.load(Ordering::Acquire) as *const ();
    let func: fn(*const (), usize, usize) = unsafe { core::mem::transmute(fn_addr) };
    loop {
        let task = JOB_NEXT.fetch_add(1, Ordering::Relaxed);
        if task >= tasks {
            break;
        }
        let start = task * per;
        let end = (start + per).min(total);
        for idx in start..end {
            func(ctx, idx, worker_id);
        }
    }
}

fn publish_and_run(total: usize, fn_addr: usize, ctx: usize) {
    let workers = NUM_WORKERS.load(Ordering::Acquire);
    let (tasks, per) = plan(total);
    DEPTH.store(1, Ordering::Release);
    JOB_FN.store(fn_addr, Ordering::Relaxed);
    JOB_CTX.store(ctx, Ordering::Relaxed);
    JOB_TOTAL.store(total, Ordering::Relaxed);
    JOB_PER.store(per, Ordering::Relaxed);
    JOB_TASKS.store(tasks, Ordering::Relaxed);
    JOB_NEXT.store(0, Ordering::Relaxed);
    JOB_REMAINING.store(workers + 1, Ordering::Release);

    JOB_EPOCH.fetch_add(1, Ordering::Release);
    unsafe {
        memory_atomic_notify(JOB_EPOCH.as_ptr(), workers as u32);
    }

    struct ClearDepth;
    impl Drop for ClearDepth {
        fn drop(&mut self) {
            DEPTH.store(0, Ordering::Release);
        }
    }
    // Drop after the wait, so a worker still inside an item cannot start a second job.
    let _clear = ClearDepth;

    run_job_items(0);

    if JOB_REMAINING.fetch_sub(1, Ordering::AcqRel) > 1 {
        loop {
            let rem = JOB_REMAINING.load(Ordering::Acquire);
            if rem == 0 {
                break;
            }
            unsafe {
                let _ = memory_atomic_wait32(JOB_REMAINING.as_ptr(), rem, -1);
            }
        }
    }
}

pub fn parallel_for<F: Fn(usize) + Sync>(total: usize, f: F) {
    let workers = NUM_WORKERS.load(Ordering::Acquire);
    if in_job() || workers <= 0 || total <= 1 {
        for i in 0..total {
            f(i);
        }
        return;
    }

    fn trampoline<F: Fn(usize) + Sync>(ctx: *const (), idx: usize, _worker: usize) {
        let f = unsafe { &*(ctx as *const F) };
        f(idx);
    }

    publish_and_run(total, trampoline::<F> as *const () as usize, (&f as *const F) as usize);
}

/// Like `parallel_for`, but the callback also receives a stable per-thread id
/// (0 on the coordinator, 1.. on helpers). `for_each_init` uses it to keep one
/// scratch value per worker.
pub fn parallel_for_id<F: Fn(usize, usize) + Sync>(total: usize, f: F) {
    let workers = NUM_WORKERS.load(Ordering::Acquire);
    if in_job() || workers <= 0 || total <= 1 {
        for i in 0..total {
            f(i, 0);
        }
        return;
    }

    fn trampoline<F: Fn(usize, usize) + Sync>(ctx: *const (), idx: usize, worker: usize) {
        let f = unsafe { &*(ctx as *const F) };
        f(idx, worker);
    }

    publish_and_run(total, trampoline::<F> as *const () as usize, (&f as *const F) as usize);
}

pub fn worker_entry() {
    // 0 is reserved for the coordinator.
    let worker_id = NEXT_WORKER.fetch_add(1, Ordering::Relaxed) + 1;
    let mut last_epoch = JOB_EPOCH.load(Ordering::Acquire);
    NUM_WORKERS.fetch_add(1, Ordering::AcqRel);
    unsafe {
        memory_atomic_notify(NUM_WORKERS.as_ptr(), 1);
    }

    loop {
        let epoch = JOB_EPOCH.load(Ordering::Acquire);
        if epoch < 0 {
            break;
        }
        if epoch == last_epoch {
            unsafe {
                let _ = memory_atomic_wait32(JOB_EPOCH.as_ptr(), last_epoch, -1);
            }
            continue;
        }
        last_epoch = epoch;
        run_job_items(worker_id);
        if JOB_REMAINING.fetch_sub(1, Ordering::AcqRel) == 1 {
            unsafe {
                memory_atomic_notify(JOB_REMAINING.as_ptr(), 1);
            }
        }
    }
}

pub fn workers_ready() -> i32 {
    NUM_WORKERS.load(Ordering::Acquire)
}

pub fn workers_shutdown() {
    let workers = NUM_WORKERS.load(Ordering::Acquire);
    JOB_EPOCH.store(-1, Ordering::Release);
    unsafe {
        memory_atomic_notify(JOB_EPOCH.as_ptr(), (workers.max(1) + 1) as u32);
    }
}
