//! Worker entry points for the shared-memory pool.
//! The job statics live in `p3-maybe-rayon` so the `par_chunks` adapters and
//! this prover publish one job at a time. The `no_mangle` names stay in this
//! crate: the cdylib is what Node and the browser look up.

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
pub use p3_maybe_rayon::parallel_for;

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
#[unsafe(no_mangle)]
pub extern "C" fn wasm_worker_entry() {
    p3_maybe_rayon::worker_entry();
}

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
#[unsafe(no_mangle)]
pub extern "C" fn wasm_workers_ready() -> i32 {
    p3_maybe_rayon::workers_ready()
}

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
#[unsafe(no_mangle)]
pub extern "C" fn wasm_workers_shutdown() {
    p3_maybe_rayon::workers_shutdown();
}
