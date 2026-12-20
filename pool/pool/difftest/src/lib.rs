//! TEST-ONLY differential harness: hand-written streaming verifier vs pristine Plonky3 v0.8.0.
//!
//! Three verdicts per proof:
//! - `stock`: pristine `p3_uni_stark_stock::verify` (symbolic quotient degree, library FRI, canonical-PoW pins).
//! - `lib`:   library transcript capture (`streaming::capture_with_queries`, i.e. vendored verify_inner + p3
//!            PcsVerifierTranscript/FriShape) -> the Setup the library would derive.
//! - `chain`: the exact on-chain sequence: binwire Input -> 8 `advance_with_queries_for` stages with Progress
//!            framed/decoded between stages -> attach checks -> setup frame -> per-query packed payload framed
//!            into the query buffer -> `accept_once` receipt -> `verify_cached_for` on a `Frontier` -> payout checks.
use std::panic::{AssertUnwindSafe, catch_unwind};

use p3_challenger::CanObserve;
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField32, PrimeField64};
use p3_symmetric::{CryptographicHasher, MerkleCap};
pub use pool_stmt::t128s10::*;
pub use p3_field;
use pool_stmt::{binwire, packed, setup, streaming, wire};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

/// program/src/lifecycle.rs:75 (`QUERY_FRAME`); the program crate is not linkable on the host.
pub const QUERY_FRAME: usize = 4 + 4800;
pub const PID: [u8; 32] = pool_stmt::POOL_PROGRAM_ID;
pub type Cap = MerkleCap<Val, [u8; 32]>;

pub fn sha(b: &[u8]) -> [u8; 32] { pool_stmt::SolSha256.hash_iter(b.iter().copied()) }

pub fn quiet<T>(f: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(r) => r,
        Err(e) => Err(format!("PANIC {}", e.downcast_ref::<&str>().map(|s| s.to_string())
            .or_else(|| e.downcast_ref::<String>().cloned()).unwrap_or_default())),
    }
}
pub fn silence_panics() { std::panic::set_hook(Box::new(|_| {})); }

#[derive(Clone)]
pub struct Case { pub nq: usize, pub proof_bytes: Vec<u8>, pub pis: Vec<Val>, pub label: String }
impl Case {
    pub fn proof(&self) -> Proof { postcard::from_bytes(&self.proof_bytes).unwrap() }
}

// ---------------------------------------------------------------- proof generation (honest prover)
pub fn gen_case(nq: usize, seed: u64) -> Case {
    use p3_field::PrimeField64;
    let a = air();
    let mut rng = StdRng::seed_from_u64(seed);
    let mut rnd = || -> [Val; DIGEST] { core::array::from_fn(|_| rng.random::<Val>()) };
    let (sk, nk, r, sk2, nk2, r2) = (rnd(), rnd(), rnd(), rnd(), rnd(), rnd());
    let mut rng = StdRng::seed_from_u64(seed ^ 0x5eed);
    let pub_sign: u8 = (rng.random::<u32>() & 1) as u8;
    let v_in: u64 = 1 + (rng.random::<u64>() % (1u64 << 40));
    let pub_amount: u64 = if pub_sign == 0 { rng.random::<u64>() % (v_in + 1) } else { rng.random::<u64>() % (1u64 << 40) };
    let v_out = if pub_sign == 0 { v_in - pub_amount } else { v_in + pub_amount };
    let mut tree = pool_stmt::notetree::NoteTree::new();
    let prefix = (rng.random::<u32>() % 9) as usize;
    for _ in 0..prefix { let d: [Val; DIGEST] = core::array::from_fn(|_| rng.random::<Val>()); tree.append(d).unwrap(); }
    let idx = tree.append(a.leaf(sk, nk, r, v_in)).unwrap();
    for _ in 0..(rng.random::<u32>() % 4) { let d: [Val; DIGEST] = core::array::from_fn(|_| rng.random::<Val>()); tree.append(d).unwrap(); }
    let (siblings, _) = tree.proof(idx).unwrap();
    let w = pool_stmt::air::Witness { sk, nk, r, v_in, v_out, pre_out: a.pre_commit(sk2, nk2, r2), index: idx, siblings };
    let recipient: [u8; 32] = core::array::from_fn(|_| rng.random::<u8>());
    let (trace, pis) = a.generate(&w, &recipient, 1, pub_amount, pub_sign);
    let d = pool_stmt::statement_digest(&pis.iter().map(|v| v.as_canonical_u64()).collect::<Vec<_>>());
    let os: [u8; 32] = core::array::from_fn(|_| rng.random::<u8>());
    let bind = pool_stmt::witness_blinding(&w.sk, &w.nk, &w.r, w.v_in, w.index, &w.siblings);
    let cfg = prover_config_with_queries(&os, &d, &bind, LOG_ARITY, LOG_FINAL, nq);
    let proof: ProverProof = p3_uni_stark::prove(&cfg, &a, trace, &pis).expect("prove");
    Case { nq, proof_bytes: postcard::to_allocvec(&proof).unwrap(), pis,
        label: format!("q{nq}-seed{seed:#x}-sign{pub_sign}-idx{idx}") }
}
pub fn save_case(dir: &std::path::Path, i: usize, c: &Case) {
    std::fs::create_dir_all(dir).unwrap();
    std::fs::write(dir.join(format!("proof-{i}.postcard")), &c.proof_bytes).unwrap();
    let pv: Vec<u8> = c.pis.iter().flat_map(|x| x.as_canonical_u64().to_le_bytes()).collect();
    std::fs::write(dir.join(format!("public-{i}.bin")), pv).unwrap();
    std::fs::write(dir.join(format!("label-{i}.txt")), &c.label).unwrap();
}
pub fn load_case(dir: &std::path::Path, i: usize, nq: usize) -> Option<Case> {
    let proof_bytes = std::fs::read(dir.join(format!("proof-{i}.postcard"))).ok()?;
    let pis = std::fs::read(dir.join(format!("public-{i}.bin"))).ok()?.chunks_exact(8)
        .map(|b| Val::from_u64(u64::from_le_bytes(b.try_into().unwrap()))).collect();
    let label = std::fs::read_to_string(dir.join(format!("label-{i}.txt"))).unwrap_or_default();
    Some(Case { nq, proof_bytes, pis, label })
}

// ---------------------------------------------------------------- stock (pristine Plonky3) verifier
pub type StockCfg = p3_uni_stark_stock::StarkConfig<PcsOf<pool_stmt::VerifierRng>, Challenge, Challenger>;
pub fn stock_config(nq: usize, suite: pool_stmt::SecuritySuite, pid: &[u8; 32]) -> StockCfg {
    use pool_stmt::{Compress, FieldHash, SolSha256, VerifierRng};
    let val_mmcs = ValMmcsOf::<VerifierRng>::new(FieldHash::new(SolSha256), Compress::new(SolSha256), 0, VerifierRng);
    let ch_mmcs = ChallengeMmcsOf::<VerifierRng>::new(ValMmcsOf::<VerifierRng>::new(FieldHash::new(SolSha256), Compress::new(SolSha256), 0, VerifierRng));
    let pcs = PcsOf::<VerifierRng>::new(pool_stmt::Dft::<Val>::default(), val_mmcs,
        fri_params_with_queries(ch_mmcs, LOG_ARITY, LOG_FINAL, nq), EXT_DEGREE, VerifierRng);
    let mut ch = Challenger::from_hasher(Vec::new(), SolSha256);
    for b in pool_stmt::pool_dom_for(suite, pid, pool_stmt::CLUSTER_GENESIS_HASH) { ch.observe(Val::new(b as u32)); }
    StockCfg::new(pcs, ch)
}
pub fn suite_of(nq: usize) -> pool_stmt::SecuritySuite { pool_stmt::SecuritySuite::from_queries(nq).unwrap() }
pub fn stock_verify(nq: usize, proof: &Proof, pis: &[Val]) -> Result<(), String> {
    stock_verify_with(&stock_config(nq, suite_of(nq), &PID), proof, pis)
}
pub fn stock_verify_with(cfg: &StockCfg, proof: &Proof, pis: &[Val]) -> Result<(), String> {
    quiet(|| {
        let bytes = postcard::to_allocvec(proof).map_err(|e| format!("ser {e}"))?;
        let sp: p3_uni_stark_stock::Proof<StockCfg> = postcard::from_bytes(&bytes).map_err(|e| format!("de {e}"))?;
        p3_uni_stark_stock::verify(cfg, &air(), &sp, pis).map_err(|e| format!("{e:?}"))
    })
}

// ---------------------------------------------------------------- library transcript capture
pub fn lib_setup(nq: usize, proof: &Proof, pis: &[Val]) -> Result<Vec<u8>, String> {
    quiet(|| streaming::capture_with_queries(proof, pis, nq, streaming::periodic)
        .map(|s| binwire::encode_setup(&s)).map_err(|e| e.to_string()))
}

// ---------------------------------------------------------------- on-chain pipeline
pub fn strip(proof: &Proof) -> Proof {
    let mut p: Proof = postcard::from_bytes(&postcard::to_allocvec(proof).unwrap()).unwrap();
    p.opening_proof.1.input_openings.clear();
    p.opening_proof.1.commit_phase_openings.clear();
    p
}
pub fn input_wire(proof: &Proof, pis: &[Val]) -> Result<Vec<u8>, String> {
    binwire::encode_input(&setup::Input { proof: strip(proof), public: pis.to_vec() }).map_err(|e| e.to_string())
}
/// Runs ops 30..37 then the op-39 attach checks. Returns the session's setup frame.
pub fn chain_setup(wire_in: &[u8], nq: usize, pid: &[u8; 32]) -> Result<Vec<u8>, String> {
    chain_setup_stages(wire_in, nq, pid, &[0, 1, 2, 3, 4, 5, 6, 7])
}
pub fn chain_setup_stages(wire_in: &[u8], nq: usize, pid: &[u8; 32], stages: &[u8]) -> Result<Vec<u8>, String> {
    quiet(|| {
        let mut prog = vec![0u8; setup::PROGRESS_BYTES];
        let mut out = vec![0u8; streaming::SETUP_FRAME_BYTES];
        for &stage in stages {
            let mut state = if prog.iter().all(|&b| b == 0) { setup::Progress::empty() } else {
                binwire::decode_progress(wire::decode(&prog, setup::PROGRESS_BYTES)?)?
            };
            let r = setup::advance_with_queries_for(&mut state, wire_in, stage, nq, pid)?;
            if let Some(s) = r {
                let bytes = binwire::encode_setup(&s);
                state.output_digest = sha(&bytes);
                out = wire::encode(&bytes, streaming::SETUP_FRAME_BYTES)?;
            }
            prog = wire::encode(&binwire::encode_progress(&state), setup::PROGRESS_BYTES)?;
        }
        // op 39 attach (lifecycle.rs:620-662): digest, phase 8, output digest, statement re-decode.
        let progress = binwire::decode_progress(wire::decode(&prog, setup::PROGRESS_BYTES)?)?;
        if !(progress.phase == 8 && progress.digest == sha(wire_in)) { return Err("attach: progress".into()); }
        if sha(wire::decode(&out, streaming::SETUP_FRAME_BYTES)?) != progress.output_digest { return Err("attach: output".into()); }
        let st = binwire::decode_input(wire_in)?;
        if st.public.len() != 49 { return Err("attach: publics".into()); }
        Ok(out)
    }).map_err(|e| e.to_string())
}
pub fn setup_from_frame(frame: &[u8]) -> Result<streaming::Setup, String> {
    binwire::decode_setup(wire::decode(frame, streaming::SETUP_FRAME_BYTES)?).map_err(|e| e.to_string())
}

/// Session state that lives in program accounts between transactions.
#[derive(Clone)]
pub struct Session { pub nq: usize, pub receipts: Vec<u8>, pub setup_frame: Vec<u8>, pub cache: Vec<u8> }
impl Session {
    pub fn new(nq: usize, setup_frame: Vec<u8>) -> Self {
        let cb = if nq == 42 { streaming::CACHE_BYTES_T192 } else { streaming::CACHE_BYTES_T128 };
        Session { nq, receipts: vec![0; 42 * 32], setup_frame, cache: vec![0; cb] }
    }
    /// Mirrors program/src/lib.rs:263-306 (op 22, non-monolith build): frame -> accept_once -> packed -> cached verify.
    pub fn submit(&mut self, q: usize, payload: &[u8]) -> Result<(), String> {
        if q >= self.nq { return Err("q out of range".into()); }
        let nq = self.nq;
        let frame = wire::encode(payload, QUERY_FRAME)?;
        let (receipts, setup_frame, cache) = (&mut self.receipts, &self.setup_frame, &mut self.cache);
        quiet(|| {
            let payload = wire::decode(&frame, QUERY_FRAME)?;
            let receipt: &mut [u8; 32] = (&mut receipts[q * 32..q * 32 + 32]).try_into().unwrap();
            streaming::accept_once(receipt, payload, || {
                let setup = binwire::decode_setup(wire::decode(setup_frame, streaming::SETUP_FRAME_BYTES)?).map_err(|_| "bad setup")?;
                let query = packed::decode(payload)?;
                let mut f = streaming::Frontier::new(cache)?;
                setup.verify_cached_for(q, nq, query, &mut f)
            }).map_err(|e| e.to_string())
        })
    }
    /// Payout guards 15 and 16 (lifecycle.rs:677, 686).
    pub fn payout_ok(&self) -> bool {
        self.receipts[..self.nq * 32].chunks_exact(32).all(|r| r.iter().any(|&b| b != 0)) && self.cache[0] as usize == self.nq
    }
    pub fn wire_for(&self, q: usize, full: &streaming::Query) -> Vec<u8> {
        let setup = setup_from_frame(&self.setup_frame).unwrap();
        let mut c = self.cache.clone();
        let f = streaming::Frontier::new(&mut c).unwrap();
        packed::encode(&setup.prune_query(q, full, &f))
    }
}

/// Honest full (unpruned) query packets, produced by the off-chain expander after host verification.
pub fn honest_queries(c: &Case) -> Result<Vec<streaming::Query>, String> {
    quiet(|| streaming::prepare_with_queries(&c.proof(), &c.pis, c.nq).map(|(_, q)| q).map_err(|e| e.to_string()))
}

/// Full streaming run with the given packets. Ok(true) = payout would be allowed.
pub fn chain_run(nq: usize, wire_in: &[u8], queries: &[streaming::Query], pid: &[u8; 32]) -> Result<bool, String> {
    let frame = chain_setup(wire_in, nq, pid)?;
    let mut s = Session::new(nq, frame);
    for q in 0..nq {
        let w = s.wire_for(q, queries.get(q).ok_or("missing query")?);
        s.submit(q, &w).map_err(|e| format!("q{q}: {e}"))?;
    }
    Ok(s.payout_ok())
}

// ---------------------------------------------------------------- packed payload editing (31-bit LSB-first)
pub const FIELDS: usize = 395;
pub const FIELD_BYTES: usize = (FIELDS * 31).div_ceil(8);
pub fn unpack(p: &[u8]) -> Vec<u32> {
    (0..FIELDS).map(|i| {
        let bit = i * 31; let mut w = 0u64;
        for k in 0..5 { if bit / 8 + k < FIELD_BYTES { w |= (p[bit / 8 + k] as u64) << (8 * k); } }
        ((w >> (bit % 8)) & 0x7fff_ffff) as u32
    }).collect()
}
pub fn repack(p: &[u8], fields: &[u32]) -> Vec<u8> {
    let mut out = Vec::new(); let mut acc = 0u64; let mut bits = 0;
    for &x in fields { acc |= (x as u64) << bits; bits += 31; while bits >= 8 { out.push(acc as u8); acc >>= 8; bits -= 8; } }
    if bits > 0 { out.push(acc as u8); }
    out.extend_from_slice(&p[FIELD_BYTES..]);
    out
}
/// (offset of length byte, length) for each of the 5 paths.
pub fn paths(p: &[u8]) -> Vec<(usize, usize)> {
    let mut o = FIELD_BYTES; let mut v = vec![];
    for _ in 0..5 { let n = p[o] as usize; v.push((o, n)); o += 1 + 32 * n; }
    v
}

// ---------------------------------------------------------------- field helpers
pub fn bump_ext(c: &mut Challenge, k: usize) {
    let mut v: Vec<Val> = <Challenge as BasedVectorSpace<Val>>::as_basis_coefficients_slice(c).to_vec(); v[k] += Val::ONE;
    *c = <Challenge as BasedVectorSpace<Val>>::from_basis_coefficients_slice(&v).unwrap();
}
pub fn flip_cap(cap: &mut Cap, entry: usize, byte: usize) {
    let mut v = cap.as_ref().to_vec(); v[entry][byte] ^= 1; *cap = MerkleCap::new(v);
}
pub fn canon(v: Val) -> u32 { v.as_canonical_u32() }
