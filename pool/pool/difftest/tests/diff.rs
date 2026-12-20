//! TEST-ONLY. Differential + mutation campaign: stock Plonky3 v0.8.0 vs the hand-written streaming verifier.
//! Env: DIFF_N (honest proofs per suite, default 3), DIFF_REGEN=1 to regenerate fixtures into difftest/out/regen-q<nq>/ (never overwrites difftest/out/q<nq>/ in place).
//! Each test prints a tally line `TALLY <name> total=.. agree=.. disagree=..`; any disagreement is listed and fails the test.
use pool_difftest::*;
use p3_field::PrimeCharacteristicRing;
use std::path::PathBuf;

fn out_dir_for(nq: usize, regen: Option<&str>) -> PathBuf {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("out");
    match regen {
        None => base.join(format!("q{nq}")),
        Some("" | "1") => base.join(format!("regen-q{nq}")),
        Some(tag) => base.join(format!("regen-{tag}-q{nq}")),
    }
}
#[test]
fn diff_regen_uses_separate_directory() {
    let normal = out_dir_for(42, None);
    let regen = out_dir_for(42, Some("1"));
    assert_ne!(normal, regen, "DIFF_REGEN must not overwrite out/q42 in place");
    assert!(regen.ends_with("out/regen-q42"));
    assert!(out_dir_for(28, Some("exp")).ends_with("out/regen-exp-q28"));
}
fn n_cases() -> usize { std::env::var("DIFF_N").ok().and_then(|s| s.parse().ok()).unwrap_or(3) }
fn cases(nq: usize) -> Vec<Case> {
    let regen = std::env::var("DIFF_REGEN").ok();
    let dir = out_dir_for(nq, regen.as_deref());
    (0..n_cases()).map(|i| {
        if regen.is_none() { if let Some(c) = load_case(&dir, i, nq) { return c; } }
        let c = gen_case(nq, 0xD1FF_0000 + (nq as u64) * 1000 + i as u64);
        save_case(&dir, i, &c); c
    }).collect()
}
fn case0(nq: usize) -> Case { cases(nq).remove(0) }

/// Accept = full on-chain pipeline would allow payout.
fn chain_accepts(nq: usize, proof: &Proof, pis: &[Val], packets: &[pool_stmt::streaming::Query]) -> Result<bool, String> {
    let w = input_wire(proof, pis)?;
    chain_run(nq, &w, packets, &PID)
}

// ------------------------------------------------------------------ 1. honest equivalence
fn honest(nq: usize) {
    silence_panics();
    let cs = cases(nq);
    for c in &cs {
        let p = c.proof();
        assert_eq!(stock_verify(nq, &p, &c.pis), Ok(()), "stock rejects honest {}", c.label);
        let lib = lib_setup(nq, &p, &c.pis).expect("lib capture");
        let w = input_wire(&p, &c.pis).unwrap();
        let frame = chain_setup(&w, nq, &PID).expect("chain setup");
        assert_eq!(wire_decode(&frame), lib, "on-chain Setup != library Setup for {}", c.label);
        let qs = honest_queries(c).unwrap();
        let mut s = Session::new(nq, frame);
        let mut max_live = 0usize;
        let mut wire_total = 0usize;
        for q in 0..nq {
            let wq = s.wire_for(q, &qs[q]);
            wire_total += wq.len();
            s.submit(q, &wq).unwrap_or_else(|e| panic!("{} q{q}: {e}", c.label));
            max_live = max_live.max(live_slots(&s.cache));
        }
        assert!(s.payout_ok());
        let bound = pool_stmt::packed::live_cache_bound_for(nq);
        println!("HONEST {} ok; max live cache slots {max_live} (bound {bound}, slots {}); query wire bytes {wire_total}",
            c.label, (s.cache.len() - 8) / 36);
        assert!(max_live <= bound, "live cache above proven bound");
    }
    println!("TALLY honest-q{nq} total={} agree={} disagree=0", cs.len(), cs.len());
}
fn wire_decode(frame: &[u8]) -> Vec<u8> { pool_stmt::wire::decode(frame, pool_stmt::streaming::SETUP_FRAME_BYTES).unwrap().to_vec() }
fn live_slots(cache: &[u8]) -> usize { cache[8..].chunks_exact(36).filter(|s| s[..4] != [0; 4]).count() }
#[test] fn honest_t128() { honest(28) }
#[test] fn honest_t192() { honest(42) }

#[test]
fn cross_suite_and_binding() {
    silence_panics();
    let c = case0(28); let p = c.proof();
    // A 28-query proof checked as T192 (and vice versa) must fail in both verifiers.
    assert!(stock_verify(42, &p, &c.pis).is_err(), "stock accepts q28 proof as q42");
    let w = input_wire(&p, &c.pis).unwrap();
    assert!(chain_setup(&w, 42, &PID).is_err(), "chain accepts q28 proof as q42");
    let c42 = case0(42); let p42 = c42.proof();
    assert!(stock_verify(28, &p42, &c42.pis).is_err());
    assert!(chain_setup(&input_wire(&p42, &c42.pis).unwrap(), 28, &PID).is_err());
    // Other program id: transcript differs; stock with matching pid also rejects.
    let other = [0x11u8; 32];
    assert!(stock_verify_with(&stock_config(28, suite_of(28), &other), &p, &c.pis).is_err());
    assert!(chain_setup(&w, 28, &other).is_err(), "chain accepts a proof bound to another program id");
    // Unsupported query counts are refused.
    for nq in [0usize, 27, 29, 41, 43] { assert!(chain_setup(&w, nq, &PID).is_err(), "nq={nq} accepted"); }
    println!("TALLY cross-suite total=9 agree=9 disagree=0");
}

// ------------------------------------------------------------------ 2. setup-level proof mutants
type Mut = (String, Box<dyn Fn(&mut Proof, &mut Vec<Val>)>);
fn setup_mutants(p: &Proof, npis: usize) -> Vec<Mut> {
    let mut m: Vec<Mut> = vec![];
    macro_rules! add { ($name:expr, $f:expr) => { m.push(($name, Box::new($f))); } }
    for b in [0usize, 31] {
        add!(format!("commit.trace[{b}]"), move |p: &mut Proof, _: &mut Vec<Val>| flip_cap(&mut p.commitments.trace, 0, b));
        add!(format!("commit.quotient[{b}]"), move |p: &mut Proof, _: &mut Vec<Val>| flip_cap(&mut p.commitments.quotient_chunks, 0, b));
        add!(format!("commit.random[{b}]"), move |p: &mut Proof, _: &mut Vec<Val>| flip_cap(p.commitments.random.as_mut().unwrap(), 0, b));
    }
    add!("commit.random=None".into(), |p: &mut Proof, _: &mut Vec<Val>| p.commitments.random = None);
    let ov = &p.opened_values;
    for i in 0..ov.trace_local.len() { add!(format!("ov.trace_local[{i}]"), move |p: &mut Proof, _: &mut Vec<Val>| bump_ext(&mut p.opened_values.trace_local[i], i % 8)); }
    for i in 0..ov.trace_next.as_ref().unwrap().len() { add!(format!("ov.trace_next[{i}]"), move |p: &mut Proof, _: &mut Vec<Val>| bump_ext(&mut p.opened_values.trace_next.as_mut().unwrap()[i], (i + 3) % 8)); }
    for c in 0..ov.quotient_chunks.len() { for j in 0..ov.quotient_chunks[c].len() {
        add!(format!("ov.quotient[{c}][{j}]"), move |p: &mut Proof, _: &mut Vec<Val>| bump_ext(&mut p.opened_values.quotient_chunks[c][j], j % 8));
    } }
    for j in 0..ov.random.as_ref().unwrap().len() { add!(format!("ov.random[{j}]"), move |p: &mut Proof, _: &mut Vec<Val>| bump_ext(&mut p.opened_values.random.as_mut().unwrap()[j], j % 8)); }
    add!("ov.trace_local.push".into(), |p: &mut Proof, _: &mut Vec<Val>| p.opened_values.trace_local.push(Challenge::ZERO));
    add!("ov.trace_local.pop".into(), |p: &mut Proof, _: &mut Vec<Val>| { p.opened_values.trace_local.pop(); });
    add!("ov.trace_next=None".into(), |p: &mut Proof, _: &mut Vec<Val>| p.opened_values.trace_next = None);
    add!("ov.quotient.pop".into(), |p: &mut Proof, _: &mut Vec<Val>| { p.opened_values.quotient_chunks.pop(); });
    add!("ov.random=None".into(), |p: &mut Proof, _: &mut Vec<Val>| p.opened_values.random = None);
    // hidden (random-codeword) openings carried by the hiding PCS
    let hid = &p.opening_proof.0;
    for r in 0..hid.len() { for mi in 0..hid[r].len() { for pt in 0..hid[r][mi].len() { for v in 0..hid[r][mi][pt].len() {
        add!(format!("hidden[{r}][{mi}][{pt}][{v}]"), move |p: &mut Proof, _: &mut Vec<Val>| bump_ext(&mut p.opening_proof.0[r][mi][pt][v], v % 8));
    } } } }
    add!("hidden[0].pop".into(), |p: &mut Proof, _: &mut Vec<Val>| { p.opening_proof.0[0].pop(); });
    add!("hidden[0][0][0].push".into(), |p: &mut Proof, _: &mut Vec<Val>| p.opening_proof.0[0][0][0].push(Challenge::ZERO));
    let fri = &p.opening_proof.1;
    for i in 0..fri.commit_phase_commits.len() { add!(format!("fri.commit[{i}]"), move |p: &mut Proof, _: &mut Vec<Val>| flip_cap(&mut p.opening_proof.1.commit_phase_commits[i], 0, 7)); }
    add!("fri.commits.pop".into(), |p: &mut Proof, _: &mut Vec<Val>| { p.opening_proof.1.commit_phase_commits.pop(); });
    add!("fri.commits.push".into(), |p: &mut Proof, _: &mut Vec<Val>| { let c = p.opening_proof.1.commit_phase_commits[0].clone(); p.opening_proof.1.commit_phase_commits.push(c); });
    for i in 0..fri.final_poly.len() { add!(format!("fri.final_poly[{i}]"), move |p: &mut Proof, _: &mut Vec<Val>| bump_ext(&mut p.opening_proof.1.final_poly[i], i % 8)); }
    add!("fri.final_poly.pop".into(), |p: &mut Proof, _: &mut Vec<Val>| { p.opening_proof.1.final_poly.pop(); });
    add!("fri.final_poly.push0".into(), |p: &mut Proof, _: &mut Vec<Val>| p.opening_proof.1.final_poly.push(Challenge::ZERO));
    add!("pow.batch=1".into(), |p: &mut Proof, _: &mut Vec<Val>| p.opening_proof.1.batch_pow_witness = Val::ONE);
    for i in 0..fri.commit_pow_witnesses.len() { add!(format!("pow.commit[{i}]=1"), move |p: &mut Proof, _: &mut Vec<Val>| p.opening_proof.1.commit_pow_witnesses[i] = Val::ONE); }
    add!("pow.commit.pop".into(), |p: &mut Proof, _: &mut Vec<Val>| { p.opening_proof.1.commit_pow_witnesses.pop(); });
    add!("pow.commit.push0".into(), |p: &mut Proof, _: &mut Vec<Val>| p.opening_proof.1.commit_pow_witnesses.push(Val::ZERO));
    add!("pow.query=1".into(), |p: &mut Proof, _: &mut Vec<Val>| p.opening_proof.1.query_pow_witness = Val::ONE);
    add!("pow.ood=1".into(), |p: &mut Proof, _: &mut Vec<Val>| p.ood_pow_witness = Val::ONE);
    add!("degree_bits+1".into(), |p: &mut Proof, _: &mut Vec<Val>| p.degree_bits += 1);
    add!("degree_bits-1".into(), |p: &mut Proof, _: &mut Vec<Val>| p.degree_bits -= 1);
    for i in 0..npis { add!(format!("pis[{i}]+1"), move |_: &mut Proof, v: &mut Vec<Val>| v[i] += Val::ONE); }
    add!("pis.push0".into(), |_: &mut Proof, v: &mut Vec<Val>| v.push(Val::ZERO));
    add!("pis.pop".into(), |_: &mut Proof, v: &mut Vec<Val>| { v.pop(); });
    m
}
fn setup_campaign(nq: usize) {
    silence_panics();
    let c = case0(nq); let honest_p = c.proof();
    let qs = honest_queries(&c).unwrap();
    let ms = setup_mutants(&honest_p, c.pis.len());
    let (mut agree, mut dis) = (0, vec![]);
    for (name, f) in &ms {
        let (mut p, mut pis) = (c.proof(), c.pis.clone());
        f(&mut p, &mut pis);
        let stock = stock_verify(nq, &p, &pis).is_ok();
        // Packets: prefer the expander on the mutated proof (it host-verifies, so usually fails); else honest packets.
        let pk = quiet(|| pool_stmt::streaming::prepare_with_queries(&p, &pis, nq).map(|x| x.1).map_err(|e| e.to_string())).unwrap_or(qs.clone());
        let chain = matches!(chain_accepts(nq, &p, &pis, &pk), Ok(true));
        if stock == chain && !stock { agree += 1 } else { dis.push(format!("{name}: stock={stock} chain={chain}")); }
    }
    for d in &dis { println!("DISAGREE/ACCEPT q{nq} {d}"); }
    println!("TALLY setup-mutants-q{nq} total={} agree={agree} disagree={}", ms.len(), dis.len());
    // KNOWN FINDING F1 (REPORT-REVIEWER-VERIFIER.md): the on-chain setup never pins the three FRI PoW witnesses to the
    // canonical zero (stock: fri/src/verifier.rs check_canonical_pow_witnesses). Any other disagreement fails.
    let f1 = ["pow.batch=1: stock=false chain=true", "pow.commit[0]=1: stock=false chain=true",
              "pow.commit[1]=1: stock=false chain=true", "pow.query=1: stock=false chain=true"];
    let unknown: Vec<_> = dis.iter().filter(|d| !f1.contains(&d.as_str())).collect();
    assert!(unknown.is_empty(), "NEW setup mutant disagreement or acceptance: {unknown:?}");
    if std::env::var("DIFF_STRICT").is_ok() { assert!(dis.is_empty(), "F1 still open: {dis:?}"); }
}
#[test] fn setup_mutants_t128() { setup_campaign(28) }
#[test] fn setup_mutants_t192() { setup_campaign(42) }

// ------------------------------------------------------------------ 3. stock-side query-data mutants (FRI openings)
#[test]
fn stock_opening_mutants() {
    silence_panics();
    for nq in [28usize, 42] {
        let c = case0(nq);
        let base = c.proof();
        let mut ms: Vec<(String, Box<dyn Fn(&mut Proof)>)> = vec![];
        let io = &base.opening_proof.1.input_openings;
        for b in 0..io.len() {
            for qi in [0usize, nq / 2, nq - 1] {
                let widths = io[b].opened_values[qi].len();
                for mi in [0usize, widths - 1] {
                    ms.push((format!("io[{b}].ov[{qi}][{mi}][0]"), Box::new(move |p: &mut Proof| p.opening_proof.1.input_openings[b].opened_values[qi][mi][0] += Val::ONE)));
                    ms.push((format!("io[{b}].salt[{qi}][{mi}][0]"), Box::new(move |p: &mut Proof| p.opening_proof.1.input_openings[b].opening_proof.0[qi][mi][0] += Val::ONE)));
                }
            }
            let ns = io[b].opening_proof.1.sibling_hashes.len();
            for s in [0usize, ns / 2, ns - 1] { ms.push((format!("io[{b}].sib[{s}]"), Box::new(move |p: &mut Proof| p.opening_proof.1.input_openings[b].opening_proof.1.sibling_hashes[s][3] ^= 1))); }
        }
        let cp = &base.opening_proof.1.commit_phase_openings;
        for r in 0..cp.len() {
            for qi in [0usize, nq - 1] {
                ms.push((format!("cp[{r}].sv[{qi}][0]"), Box::new(move |p: &mut Proof| bump_ext(&mut p.opening_proof.1.commit_phase_openings[r].sibling_values[qi][0], 1))));
                ms.push((format!("cp[{r}].salt[{qi}]"), Box::new(move |p: &mut Proof| p.opening_proof.1.commit_phase_openings[r].opening_proof.0[qi][0][0] += Val::ONE)));
            }
            let ns = cp[r].opening_proof.1.sibling_hashes.len();
            for s in [0usize, ns - 1] { ms.push((format!("cp[{r}].sib[{s}]"), Box::new(move |p: &mut Proof| p.opening_proof.1.commit_phase_openings[r].opening_proof.1.sibling_hashes[s][0] ^= 1))); }
        }
        let mut dis = vec![];
        for (name, f) in &ms {
            let mut p = c.proof(); f(&mut p);
            let stock = stock_verify(nq, &p, &c.pis).is_ok();
            let expander = quiet(|| pool_stmt::streaming::prepare_with_queries(&p, &c.pis, nq).map(|_| ()).map_err(|e| e.to_string())).is_ok();
            if stock || expander { dis.push(format!("{name}: stock={stock} expander={expander}")); }
        }
        for d in &dis { println!("DISAGREE/ACCEPT q{nq} {d}"); }
        println!("TALLY stock-opening-mutants-q{nq} total={} agree={} disagree={}", ms.len(), ms.len() - dis.len(), dis.len());
        assert!(dis.is_empty(), "{dis:?}");
    }
}

// ------------------------------------------------------------------ 4. wire-level query mutants
struct Run { nq: usize, sessions: Vec<Session>, wires: Vec<Vec<u8>>, qs: Vec<pool_stmt::streaming::Query> }
fn honest_run(c: &Case) -> Run {
    let nq = c.nq; let p = c.proof();
    let frame = chain_setup(&input_wire(&p, &c.pis).unwrap(), nq, &PID).unwrap();
    let qs = honest_queries(c).unwrap();
    let mut s = Session::new(nq, frame);
    let (mut sessions, mut wires) = (vec![], vec![]);
    for q in 0..nq { sessions.push(s.clone()); let w = s.wire_for(q, &qs[q]); s.submit(q, &w).unwrap(); wires.push(w); }
    sessions.push(s);
    Run { nq, sessions, wires, qs }
}
/// Submit `bad` as query q on the pre-q session snapshot. Must fail and leave receipts and cache untouched.
fn must_reject(r: &Run, q: usize, bad: &[u8], what: &str, dis: &mut Vec<String>) -> usize {
    let mut s = r.sessions[q].clone();
    let before = (s.receipts.clone(), s.cache.clone());
    match s.submit(q, bad) {
        Ok(()) => { dis.push(format!("q{q} {what}: ACCEPTED")); }
        Err(_) if (s.receipts.clone(), s.cache.clone()) != before => dis.push(format!("q{q} {what}: state changed on reject")),
        Err(_) => {}
    }
    1
}
fn wire_campaign(nq: usize) {
    silence_panics();
    let c = case0(nq); let r = honest_run(&c);
    let mut dis = vec![]; let mut n = 0;
    let p = r.nq;
    for &q in &[0usize, 1, p / 2, p - 1] {
        let w = &r.wires[q];
        let fields = unpack(w);
        // every one of the 395 field elements: +1 mod p, and a large canonical replacement
        for i in 0..FIELDS {
            let mut f = fields.clone(); f[i] = (f[i] + 1) % 0x7f00_0001; n += must_reject(&r, q, &repack(w, &f), &format!("field[{i}]+1"), &mut dis);
            let mut f = fields.clone(); f[i] = if f[i] == 0x7f00_0000 { 0 } else { 0x7f00_0000 }; n += must_reject(&r, q, &repack(w, &f), &format!("field[{i}]=p-1"), &mut dis);
        }
        // noncanonical values (p and 2^31-1) at first/middle/last field
        for i in [0usize, 197, FIELDS - 1] { for v in [0x7f00_0001u32, 0x7fff_ffff] {
            let mut f = fields.clone(); f[i] = v; n += must_reject(&r, q, &repack(w, &f), &format!("field[{i}]={v:#x}"), &mut dis);
        } }
        // padding bits of the last packed byte
        for bit in 5..8 { let mut b = w.clone(); b[FIELD_BYTES - 1] |= 1 << bit; n += must_reject(&r, q, &b, &format!("padding bit {bit}"), &mut dis); }
        // every sibling hash (one bit each), and path-length / frame-boundary shifts
        let ps = paths(w);
        for (t, &(off, len)) in ps.iter().enumerate() {
            for s in 0..len { let mut b = w.clone(); b[off + 1 + 32 * s + (s % 32)] ^= 0x10; n += must_reject(&r, q, &b, &format!("tree{t} sib{s}"), &mut dis); }
            // shorten this path by one hash (frame shifts the rest)
            if len > 0 { let mut b = w.clone(); b[off] -= 1; b.drain(off + 1..off + 33); n += must_reject(&r, q, &b, &format!("tree{t} drop sib0"), &mut dis); }
            // claim one more hash: append 32 bytes of zeros
            { let mut b = w.clone(); b[off] += 1; for _ in 0..32 { b.insert(off + 1, 0); } n += must_reject(&r, q, &b, &format!("tree{t} extra sib"), &mut dis); }
            // move one hash from this path to the next (same total length)
            if t + 1 < ps.len() && len > 0 { let mut b = w.clone(); b[off] -= 1; let noff = ps[t + 1].0 - 32; b[noff] = ps[t + 1].1 as u8 + 1;
                // byte at noff was the last hash's last byte of path t; re-layout explicitly
                let mut x = w.clone(); let h: Vec<u8> = x[off + 1 + 32 * (len - 1)..off + 1 + 32 * len].to_vec();
                x[off] -= 1; x.drain(off + 1 + 32 * (len - 1)..off + 1 + 32 * len); let no = off + 1 + 32 * (len - 1);
                x[no] += 1; for (k, byte) in h.iter().enumerate() { x.insert(no + 1 + k, *byte); }
                let _ = b; n += must_reject(&r, q, &x, &format!("tree{t}->tree{} shift last sib", t + 1), &mut dis); }
            // full (unpruned) path where pruned: non-canonical wire form
            let full = &r.qs[q]; let full_w = pool_stmt::packed::encode(full);
            if full_w != *w { n += must_reject(&r, q, &full_w, "unpruned full paths", &mut dis); }
        }
        // trailing / short / empty
        { let mut b = w.clone(); b.push(0); n += must_reject(&r, q, &b, "trailing byte", &mut dis); }
        n += must_reject(&r, q, &w[..w.len() - 1], "short by 1", &mut dis);
        n += must_reject(&r, q, &[], "empty", &mut dis);
        // substitution: another query's honest packet in this slot
        let other = (q + 1) % p; n += must_reject(&r, q, &r.wires[other], &format!("packet of q{other}"), &mut dis);
    }
    for d in &dis { println!("DISAGREE/ACCEPT q{nq} {d}"); }
    println!("TALLY wire-mutants-q{nq} total={n} agree={} disagree={}", n - dis.len(), dis.len());
    assert!(dis.is_empty(), "{dis:?}");
}
#[test] fn wire_mutants_t128() { wire_campaign(28) }
#[test] fn wire_mutants_t192() { wire_campaign(42) }

// ------------------------------------------------------------------ 5. stream state: order, replay, resend, cache, cross-session
#[test]
fn stream_state() {
    silence_panics();
    let mut checks = 0;
    for nq in [28usize, 42] {
        let cs = cases(nq); let r = honest_run(&cs[0]); let r2 = honest_run(&cs[1]);
        // skip: q+1 before q
        for q in [0usize, 5, nq - 2] { let mut s = r.sessions[q].clone(); assert!(s.submit(q + 1, &r.wires[q + 1]).is_err(), "skip accepted"); checks += 1; }
        // replay of an accepted query: idempotent, no state change
        { let mut s = r.sessions[6].clone(); let before = s.cache.clone(); assert!(s.submit(3, &r.wires[3]).is_ok()); assert_eq!(s.cache, before); checks += 1; }
        // conflicting resend for an accepted slot
        { let mut s = r.sessions[6].clone(); let mut b = r.wires[3].clone(); b.push(0); assert!(s.submit(3, &b).is_err()); checks += 1; }
        // q >= nq
        { let mut s = r.sessions[nq].clone(); assert!(s.submit(nq, &r.wires[0]).is_err()); checks += 1; }
        // payout before all queries
        assert!(!r.sessions[nq - 1].payout_ok()); checks += 1;
        // header forged to nq without receipts (cache is program-owned; this shows receipts are independently required)
        { let mut s = r.sessions[3].clone(); s.cache[0] = nq as u8; assert!(!s.payout_ok()); checks += 1; }
        // cross-session: session B's packets against session A's state, at each position
        let mut cross_rej = 0;
        for q in 0..nq { let mut s = r.sessions[q].clone(); let w = { let mut t = r2.sessions[q].clone(); let _ = &mut t; r2.wires[q].clone() }; if s.submit(q, &w).is_err() { cross_rej += 1; } }
        assert_eq!(cross_rej, nq, "cross-session packet accepted"); checks += nq;
        // cache tampering: flip a byte in every occupied slot value, one at a time, and run the rest of the stream
        let mut tamper_total = 0; let mut tamper_detected = 0;
        for q in [1usize, nq / 2] {
            let s0 = &r.sessions[q];
            let occupied: Vec<usize> = (0..(s0.cache.len() - 8) / 36).filter(|&i| s0.cache[8 + i * 36..8 + i * 36 + 4] != [0; 4]).collect();
            for &slot in occupied.iter().step_by((occupied.len() / 24).max(1)) {
                let mut s = s0.clone(); s.cache[8 + slot * 36 + 4 + 9] ^= 1; tamper_total += 1;
                let mut failed = false;
                for k in q..nq { let w = s.wire_for(k, &r.qs[k]); if s.submit(k, &w).is_err() { failed = true; break; } }
                if failed || !s.payout_ok() { tamper_detected += 1; }
            }
        }
        println!("CACHE-TAMPER q{nq}: {tamper_detected}/{tamper_total} tampered cached nodes detected later in the stream");
        assert_eq!(tamper_detected, tamper_total, "a tampered cached node was accepted");
        checks += tamper_total;
        // cache from session B used in session A (same suite): must fail for q>0
        { let mut s = r.sessions[nq / 2].clone(); s.cache = r2.sessions[nq / 2].cache.clone();
          let w = s.wire_for(nq / 2, &r.qs[nq / 2]); assert!(s.submit(nq / 2, &w).is_err(), "foreign cache accepted"); checks += 1; }
    }
    println!("TALLY stream-state total={checks} agree={checks} disagree=0");
}

// ------------------------------------------------------------------ 6. setup stage sequencing (ops 30..37)
#[test]
fn stage_sequencing() {
    silence_panics();
    let c = case0(28); let w = input_wire(&c.proof(), &c.pis).unwrap();
    let mut n = 0;
    for bad in [vec![0u8, 1, 2, 3, 4, 5, 7, 6], vec![0, 1, 2, 4, 3, 5, 6, 7], vec![1, 0, 2, 3, 4, 5, 6, 7], vec![0, 1, 2, 3, 4, 5, 6], vec![0, 1, 2, 3, 5, 6, 7], vec![0, 1, 2, 3, 4, 6, 7], vec![0, 1, 2, 3, 4, 5, 8]] {
        assert!(chain_setup_stages(&w, 28, &PID, &bad).is_err(), "stage order {bad:?} accepted"); n += 1;
    }
    // Replaying an already-done stage is a no-op by design (setup.rs:144); the result must be the honest frame.
    let honest = chain_setup(&w, 28, &PID).unwrap();
    for replay in [vec![0u8, 0, 1, 2, 3, 4, 5, 6, 7], vec![0, 1, 2, 3, 4, 2, 5, 6, 7], vec![0, 1, 2, 3, 4, 5, 6, 7, 7], vec![0, 1, 2, 3, 4, 5, 6, 7, 4, 5, 6]] {
        assert_eq!(chain_setup_stages(&w, 28, &PID, &replay).as_ref(), Ok(&honest), "replay {replay:?} changed the setup"); n += 1;
    }
    // Input swapped mid-setup: run stages 0..3 on w, 4..7 on another proof's wire.
    let c2 = cases(28).remove(1); let w2 = input_wire(&c2.proof(), &c2.pis).unwrap();
    let r = quiet(|| {
        let mut st = pool_stmt::setup::Progress::empty();
        for s in 0..4 { pool_stmt::setup::advance_with_queries_for(&mut st, &w, s, 28, &PID)?; }
        for s in 4..8 { pool_stmt::setup::advance_with_queries_for(&mut st, &w2, s, 28, &PID)?; }
        Ok(())
    }.map_err(|e: &str| e.to_string()));
    assert!(r.is_err(), "input swap mid-setup accepted"); n += 1;
    println!("TALLY stage-sequencing total={n} agree={n} disagree=0");
}

// ------------------------------------------------------------------ 7. F2: salt-length binding (postcard query path)
#[derive(serde::Serialize, serde::Deserialize)]
struct QueryMirror {
    inputs: Vec<p3_fri::BatchMultiOpening<Val, ValMmcsOf<pool_stmt::VerifierRng>>>,
    fri: Vec<p3_fri::CommitPhaseMultiStep<Challenge, ChallengeMmcsOf<pool_stmt::VerifierRng>>>,
}
#[test]
fn f2_salt_length_shift() {
    silence_panics();
    let c = case0(28); let p = c.proof();
    let (setup, qs) = pool_stmt::streaming::prepare_with_queries(&p, &c.pis, 28).unwrap();
    let mut m: QueryMirror = postcard::from_bytes(&postcard::to_allocvec(&qs[0]).unwrap()).unwrap();
    // Tree 2 (8 quotient matrices, width 16): hash stream is row0|salt0|row1|salt1|... (streaming.rs:257).
    // Move the boundary: salt0 keeps 9 elements, row1 = [salt0[9], row1[..15]], salt1 = [row1[15], salt1..] (11).
    let b = &mut m.inputs[2];
    let (rows, salts) = (&mut b.opened_values[0], &mut b.opening_proof.0[0]);
    let s0_last = salts[0].pop().unwrap();
    let r1_last = rows[1].pop().unwrap();
    rows[1].insert(0, s0_last);
    salts[1].insert(0, r1_last);
    assert_ne!(postcard::to_allocvec(&m).unwrap(), postcard::to_allocvec(&qs[0]).unwrap(), "row changed");
    let shifted: pool_stmt::streaming::Query = postcard::from_bytes(&postcard::to_allocvec(&m).unwrap()).unwrap();
    let r = setup.verify_query(0, &shifted);
    println!("F2 shifted-salt query: verify_query -> {r:?}");
    // Merkle binding broken: a different row 1 passes the input-tree root check; rejection only comes later.
    assert!(r.is_err());
    assert_eq!(r, Err("input salt length rejected"), "salt-length check present (F2 fixed)");
    // Production (packed) path: fixed 10-element salts are re-chunked on decode, so the shifted boundary cannot be
    // expressed; the re-decoded query hashes a different leaf and fails at the input-tree root.
    let re = pool_stmt::packed::decode(&pool_stmt::packed::encode(&shifted)).unwrap();
    let rr = setup.verify_query(0, &re);
    println!("F2 same query through packed encode/decode: verify_query -> {rr:?}");
    assert_eq!(rr, Err("input opening rejected"));
    // Stock rejects the same shape change in a full proof (hiding_mmcs.rs:180-186 salt count/length pins).
    let mut sp = c.proof();
    let io = &mut sp.opening_proof.1.input_openings[2];
    let s = io.opening_proof.0[0][0].pop().unwrap(); let r1 = io.opened_values[0][1].pop().unwrap();
    io.opened_values[0][1].insert(0, s); io.opening_proof.0[0][1].insert(0, r1);
    let st = stock_verify(28, &sp, &c.pis);
    println!("F2 stock on shifted proof: {st:?}");
    assert!(st.is_err());
    println!("TALLY f2-salt-shift total=3 agree=2 disagree=1 (postcard path only)");
}

// ------------------------------------------------------------------ 8. guard isolation (kill tests for redundant layers)
// Honest-proof mutants are all caught by Merkle binding first, so the algebraic and shape guards behind it are never
// exercised in isolation. These tests reach them directly: a forged Setup (as if on-chain setup were wrong), and
// malformed postcard-level queries (the monolith/lab query path; the packed production format cannot express them).
fn forge_frame(frame: &[u8], f: impl FnOnce(&mut Vec<u8>)) -> Vec<u8> {
    let mut b = pool_stmt::wire::decode(frame, pool_stmt::streaming::SETUP_FRAME_BYTES).unwrap().to_vec();
    f(&mut b);
    pool_stmt::wire::encode(&b, pool_stmt::streaming::SETUP_FRAME_BYTES).unwrap()
}
#[test]
fn guard_isolation() {
    silence_panics();
    let c = case0(28); let r = honest_run(&c);
    let mut n = 0;
    // forged final polynomial: last coefficient word +1 (kept canonical). Merkle still passes; only S193 catches it.
    let bump = |b: &mut Vec<u8>| { let l = b.len(); let mut w = u32::from_le_bytes(b[l - 4..].try_into().unwrap()); w = (w + 1) % 0x7f00_0001; b[l - 4..].copy_from_slice(&w.to_le_bytes()); };
    let forged = forge_frame(&r.sessions[0].setup_frame, bump);
    let mut rej = 0;
    for q in 0..28 { let mut s = r.sessions[q].clone(); s.setup_frame = forged.clone(); if s.submit(q, &r.wires[q]).is_err() { rej += 1; } }
    assert_eq!(rej, 28, "forged final polynomial accepted for some query"); n += 1;
    // forged setup version
    let forged = forge_frame(&r.sessions[0].setup_frame, |b| b[1] = 2);
    let mut s = r.sessions[0].clone(); s.setup_frame = forged; assert!(s.submit(0, &r.wires[0]).is_err(), "setup version 2 accepted"); n += 1;
    // malformed postcard queries against the honest setup
    let (setup, qs) = pool_stmt::streaming::prepare_with_queries(&c.proof(), &c.pis, 28).unwrap();
    let base: QueryMirror = postcard::from_bytes(&postcard::to_allocvec(&qs[0]).unwrap()).unwrap();
    let ok = postcard::from_bytes::<pool_stmt::streaming::Query>(&postcard::to_allocvec(&base).unwrap()).unwrap();
    assert_eq!(setup.verify_query(0, &ok), Ok(()), "honest mirror round trip");
    let cases: Vec<(&str, Box<dyn Fn(&mut QueryMirror)>)> = vec![
        ("extra input batch", Box::new(|m| { let x = postcard::to_allocvec(&m.inputs[2]).unwrap(); m.inputs.push(postcard::from_bytes(&x).unwrap()); })),
        ("extra FRI round", Box::new(|m| { let x = postcard::to_allocvec(&m.fri[1]).unwrap(); m.fri.push(postcard::from_bytes(&x).unwrap()); })),
        ("input: extra salt set", Box::new(|m| { let x = m.inputs[1].opening_proof.0[0].clone(); m.inputs[1].opening_proof.0.push(x); })),
        ("input: extra opened row set", Box::new(|m| { let x = m.inputs[1].opened_values[0].clone(); m.inputs[1].opened_values.push(x); })),
        ("input: extra sibling hash", Box::new(|m| m.inputs[1].opening_proof.1.sibling_hashes.push([0; 32]))),
        ("fri: extra sibling value", Box::new(|m| m.fri[0].sibling_values[0].push(Challenge::ZERO))),
        ("fri: extra sibling set", Box::new(|m| { let x = m.fri[0].sibling_values[0].clone(); m.fri[0].sibling_values.push(x); })),
        ("fri: extra salt set", Box::new(|m| { let x = m.fri[0].opening_proof.0[0].clone(); m.fri[0].opening_proof.0.push(x); })),
        ("fri: extra salt row", Box::new(|m| { let x = m.fri[0].opening_proof.0[0][0].clone(); m.fri[0].opening_proof.0[0].push(x); })),
        ("fri: extra sibling hash", Box::new(|m| m.fri[1].opening_proof.1.sibling_hashes.push([0; 32]))),
    ];
    let mut dis = vec![];
    for (name, f) in &cases {
        let mut m: QueryMirror = postcard::from_bytes(&postcard::to_allocvec(&base).unwrap()).unwrap(); f(&mut m);
        let q: pool_stmt::streaming::Query = postcard::from_bytes(&postcard::to_allocvec(&m).unwrap()).unwrap();
        let res = quiet(|| setup.verify_query(0, &q).map_err(|e| e.to_string()));
        if res.is_ok() { dis.push(name.to_string()); }
        n += 1;
    }
    println!("TALLY guard-isolation total={n} agree={} disagree={}", n - dis.len(), dis.len());
    assert!(dis.is_empty(), "malformed query accepted: {dis:?}");
}

// ------------------------------------------------------------------ 9. codec guards (frames, magic, canonical fields, input digest)
#[test]
fn codec_guards() {
    silence_panics();
    use pool_stmt::{binwire, wire, setup, streaming::SETUP_FRAME_BYTES as SF};
    let c = case0(28); let p = c.proof();
    let w = input_wire(&p, &c.pis).unwrap();
    let frame = chain_setup(&w, 28, &PID).unwrap();
    let mut n = 0;
    // wire.rs frame guards
    assert!(wire::decode(&frame[..SF - 1], SF).is_err(), "short frame"); n += 1;
    { let mut f = frame.clone(); f[..4].copy_from_slice(&((SF - 3) as u32).to_le_bytes()); assert!(wire::decode(&f, SF).is_err(), "length past frame"); n += 1; }
    { let mut f = frame.clone(); *f.last_mut().unwrap() = 1; assert!(wire::decode(&f, SF).is_err(), "nonzero padding"); n += 1; }
    // binwire magic and canonical fields
    let sb = wire::decode(&frame, SF).unwrap().to_vec();
    { let mut b = sb.clone(); b[0] ^= 0xff; assert!(binwire::decode_setup(&b).is_err(), "setup magic"); n += 1; }
    { let mut b = sb.clone(); let l = b.len(); b[l - 4..].copy_from_slice(&0x7f00_0001u32.to_le_bytes()); assert!(binwire::decode_setup(&b).is_err(), "noncanonical setup field"); n += 1; }
    { let mut b = w.clone(); b[0] ^= 0xff; assert!(binwire::decode_input(&b).is_err(), "input magic"); n += 1; }
    { let mut st = setup::Progress::empty(); setup::advance_with_queries_for(&mut st, &w, 0, 28, &PID).unwrap();
      let mut b = binwire::encode_progress(&st); b[0] ^= 0xff; assert!(binwire::decode_progress(&b).is_err(), "progress magic"); n += 1; }
    // input digest binding (setup.rs:143): swap mid-setup to a different encoding of the SAME proof (F1 variant),
    // which yields the same Setup, so only the digest check can notice.
    let mut p2 = c.proof(); p2.opening_proof.1.batch_pow_witness = Val::ONE;
    let w2 = input_wire(&p2, &c.pis).unwrap(); assert_ne!(w, w2);
    let r = quiet(|| { let mut st = setup::Progress::empty();
        for s in 0..4 { setup::advance_with_queries_for(&mut st, &w, s, 28, &PID)?; }
        for s in 4..8 { setup::advance_with_queries_for(&mut st, &w2, s, 28, &PID)?; } Ok(()) }.map_err(|e: &str| e.to_string()));
    assert!(r.is_err(), "input changed mid-setup accepted"); n += 1;
    // oversized input (setup.rs:145)
    { let mut b = w.clone(); b.resize(setup::MAX_INPUT_BYTES + 1, 0); let mut st = setup::Progress::empty();
      assert!(quiet(|| setup::advance_with_queries_for(&mut st, &b, 0, 28, &PID).map(|_| ()).map_err(|e| e.to_string())).is_err()); n += 1; }
    println!("TALLY codec-guards total={n} agree={n} disagree=0");
}

// ------------------------------------------------------------------ 10. forged Setup challenges (transcript-derived values)
// The on-chain Setup holds every transcript-derived value the query check consumes. Each one is altered in isolation
// (as if the transcript replay had produced a different value) and the honest query must then be rejected. This pins
// that verify_query really uses alpha, both betas, the query index, zeta / zeta*g, the claimed evaluations, the input
// roots and the FRI commits, i.e. that none of them is dead state.
#[derive(serde::Serialize, serde::Deserialize, Clone)]
struct PointM { point: Challenge, values: Vec<Challenge> }
#[derive(serde::Serialize, serde::Deserialize, Clone)]
struct MatrixM { shift: Val, log_height: usize, points: Vec<PointM> }
#[derive(serde::Serialize, serde::Deserialize, Clone)]
struct ClaimM { root: Cap, matrices: Vec<MatrixM> }
#[derive(serde::Serialize, serde::Deserialize, Clone)]
struct SetupM { version: u32, claims: Vec<ClaimM>, alpha: Challenge, betas: Vec<Challenge>, indices: Vec<usize>, commits: Vec<Cap>, final_poly: Vec<Challenge> }
#[test]
fn setup_challenge_forgery() {
    silence_panics();
    let mut n = 0; let mut dis = vec![];
    for nq in [28usize, 42] {
        let c = case0(nq);
        let (setup, qs) = pool_stmt::streaming::prepare_with_queries(&c.proof(), &c.pis, nq).unwrap();
        let base: SetupM = postcard::from_bytes(&postcard::to_allocvec(&setup).unwrap()).unwrap();
        let rt: pool_stmt::streaming::Setup = postcard::from_bytes(&postcard::to_allocvec(&base).unwrap()).unwrap();
        for q in [0usize, nq - 1] { assert_eq!(rt.verify_query(q, &qs[q]), Ok(()), "honest mirror round trip q{q}"); }
        let cases: Vec<(String, Box<dyn Fn(&mut SetupM, usize)>)> = vec![
            ("alpha".into(), Box::new(|s, _| bump_ext(&mut s.alpha, 3))),
            ("beta[0]".into(), Box::new(|s, _| bump_ext(&mut s.betas[0], 0))),
            ("beta[1]".into(), Box::new(|s, _| bump_ext(&mut s.betas[1], 5))),
            ("index bit0".into(), Box::new(|s, q| s.indices[q] ^= 1)),
            ("index bit2 (inside arity-8 coset)".into(), Box::new(|s, q| s.indices[q] ^= 4)),
            ("index bit21".into(), Box::new(|s, q| s.indices[q] ^= 1 << 21)),
            ("index = other query's".into(), Box::new(|s, q| { let o = s.indices[(q + 1) % s.indices.len()]; s.indices[q] = if o == s.indices[q] { o ^ 1 } else { o }; })),
            ("index out of range".into(), Box::new(|s, q| s.indices[q] |= 1 << 22)),
            ("zeta (trace point 0)".into(), Box::new(|s, _| bump_ext(&mut s.claims[1].matrices[0].points[0].point, 1))),
            ("zeta*g (trace point 1)".into(), Box::new(|s, _| bump_ext(&mut s.claims[1].matrices[0].points[1].point, 2))),
            ("claimed trace value".into(), Box::new(|s, _| bump_ext(&mut s.claims[1].matrices[0].points[0].values[7], 0))),
            ("claimed hidden value".into(), Box::new(|s, _| { let v = &mut s.claims[1].matrices[0].points[1].values; let l = v.len(); bump_ext(&mut v[l - 1], 4) })),
            ("claimed quotient value".into(), Box::new(|s, _| bump_ext(&mut s.claims[2].matrices[7].points[0].values[0], 7))),
            ("claimed random value".into(), Box::new(|s, _| bump_ext(&mut s.claims[0].matrices[0].points[0].values[0], 6))),
            ("input root 0".into(), Box::new(|s, _| flip_cap(&mut s.claims[0].root, 0, 0))),
            ("input root 2".into(), Box::new(|s, _| flip_cap(&mut s.claims[2].root, 0, 31))),
            ("FRI commit 0".into(), Box::new(|s, _| flip_cap(&mut s.commits[0], 0, 9))),
            ("FRI commit 1".into(), Box::new(|s, _| flip_cap(&mut s.commits[1], 0, 17))),
            ("final_poly[0]".into(), Box::new(|s, _| bump_ext(&mut s.final_poly[0], 0))),
            ("final_poly[127]".into(), Box::new(|s, _| bump_ext(&mut s.final_poly[127], 1))),
            ("drop a claimed point".into(), Box::new(|s, _| { s.claims[1].matrices[0].points.pop(); })),
            ("log_height 13".into(), Box::new(|s, _| s.claims[0].matrices[0].log_height = 13)),
        ];
        for q in [0usize, nq / 2, nq - 1] {
            for (name, f) in &cases {
                let mut m = base.clone(); f(&mut m, q);
                let forged: pool_stmt::streaming::Setup = postcard::from_bytes(&postcard::to_allocvec(&m).unwrap()).unwrap();
                let r = quiet(|| forged.verify_query(q, &qs[q]).map_err(|e| e.to_string()));
                if r.is_ok() { dis.push(format!("q{nq}/{q} {name}: ACCEPTED")); }
                n += 1;
            }
        }
    }
    for d in &dis { println!("DISAGREE/ACCEPT {d}"); }
    println!("TALLY setup-forgery total={n} agree={} disagree={}", n - dis.len(), dis.len());
    assert!(dis.is_empty(), "forged setup value accepted: {dis:?}");
}

// ------------------------------------------------------------------ 11. non-canonical aliases of honest values (packed.rs:53 kill test)
// A 31-bit packed field holding x + p decodes to the same field element as the honest x if the canonical check is
// missing, giving a second byte encoding of an honest query (receipt/resend malleability). Every honest field small
// enough to have an alias (x < 2^31 - p) is replaced by x + p; each must be rejected with state untouched.
#[test]
fn noncanonical_alias() {
    silence_panics();
    let (mut n, mut dis) = (0, vec![]);
    for nq in [28usize, 42] {
        let c = case0(nq); let r = honest_run(&c);
        for &q in &[0usize, nq - 1] {
            let fields = unpack(&r.wires[q]);
            for i in 0..FIELDS {
                if fields[i] >= 0x8000_0000 - 0x7f00_0001 { continue; }
                let mut f = fields.clone(); f[i] += 0x7f00_0001;
                n += must_reject(&r, q, &repack(&r.wires[q], &f), &format!("field[{i}] alias x+p"), &mut dis);
            }
        }
    }
    for d in &dis { println!("DISAGREE/ACCEPT {d}"); }
    println!("TALLY noncanonical-alias total={n} agree={} disagree={}", n - dis.len(), dis.len());
    assert!(n > 0, "no aliasable field found"); assert!(dis.is_empty(), "{dis:?}");
}

// ------------------------------------------------------------------ 12. guard pins (audit round 3, section A)
// The round-2 freeze gate's guard-mutation sweep (difftest/tools/guard_mutation.py) found guards that no test here
// pinned: every input the suite fed them was also rejected by a later check. Each case below reaches one guard with
// an input that, with that guard disabled, is either ACCEPTED, PANICS, or is rejected by a different, later check.
// The assertions compare the exact error so the guard that fires is pinned. Two guards have no such input
// (S FRI idx range, P zeta in trace domain); their backstops are shown in `guard_backstops`. S row width has one only
// through cross-batch precedence (`guard_pins_row_width`, V7 C1).
fn no_panic<T>(f: impl FnOnce() -> Result<T, &'static str>) -> Result<T, String> {
    match catch_unwind(AssertUnwindSafe(f)) { Ok(r) => r.map_err(|e| e.to_string()), Err(_) => Err("PANIC".into()) }
}
fn forge_setup(base: &SetupM, f: impl FnOnce(&mut SetupM)) -> pool_stmt::streaming::Setup {
    let mut m = base.clone(); f(&mut m);
    postcard::from_bytes(&postcard::to_allocvec(&m).unwrap()).unwrap()
}
fn mirror_query(q: &pool_stmt::streaming::Query, f: impl FnOnce(&mut QueryMirror)) -> pool_stmt::streaming::Query {
    let mut m: QueryMirror = postcard::from_bytes(&postcard::to_allocvec(q).unwrap()).unwrap(); f(&mut m);
    postcard::from_bytes(&postcard::to_allocvec(&m).unwrap()).unwrap()
}
/// LDE point the input openings of query `q` are taken at (streaming.rs:122).
fn query_x(index: usize) -> Val {
    <Val as p3_field::Field>::GENERATOR
        * <Val as p3_field::TwoAdicField>::two_adic_generator(22).exp_u64(p3_util::reverse_bits_len(index, 22) as u64)
}
use std::panic::{AssertUnwindSafe, catch_unwind};

#[test]
fn guard_pins_query() {
    silence_panics();
    let mut n = 0;
    let c = case0(28);
    let (setup, qs) = pool_stmt::streaming::prepare_with_queries(&c.proof(), &c.pis, 28).unwrap();
    let base: SetupM = postcard::from_bytes(&postcard::to_allocvec(&setup).unwrap()).unwrap();
    let q = 0usize;
    assert_eq!(no_panic(|| forge_setup(&base, |_| {}).verify_query(q, &qs[q])), Ok(()), "honest mirror round trip");
    // S index range (streaming.rs:90). Bit 27: every bit the check reads (input path, x, both fold points, x_fin, both
    // FRI paths) is unchanged, so without this guard the first rejection is the FRI index range (streaming.rs:222).
    let s = forge_setup(&base, |m| m.indices[q] |= 1 << 27);
    assert_eq!(no_panic(|| s.verify_query(q, &qs[q])), Err("input opening rejected".into()), "S index range"); n += 1;
    // S zero denominator (streaming.rs:128): a claimed point equal to the query's LDE point. Without the guard the
    // batch inverse inverts zero and panics.
    let x = query_x(base.indices[q]);
    let s = forge_setup(&base, |m| m.claims[0].matrices[0].points[0].point = Challenge::from(x));
    assert_eq!(no_panic(|| s.verify_query(q, &qs[q])), Err("input opening rejected".into()), "S zero denominator"); n += 1;
    // S opening width (streaming.rs:141): an extra claimed value on a NON-first point. The row-width check only
    // compares the first point, and the accumulation zips, so without this guard the forged setup is ACCEPTED.
    let s = forge_setup(&base, |m| m.claims[1].matrices[0].points[1].values.push(Challenge::ZERO));
    assert_eq!(no_panic(|| s.verify_query(q, &qs[q])), Err("input opening rejected".into()), "S opening width"); n += 1;
    // S input salt length (streaming.rs:104): one extra salt element. Without the guard the input root rejects
    // (different message); the F2 boundary shift in f2_salt_length_shift passes the root and is caught later.
    let bad = mirror_query(&qs[q], |m| m.inputs[0].opening_proof.0[0][0].push(Val::ZERO));
    assert_eq!(no_panic(|| setup.verify_query(q, &bad)), Err("input salt length rejected".into()), "S input salt length"); n += 1;
    let bad = mirror_query(&qs[q], |m| { m.inputs[2].opening_proof.0[0][3].pop(); });
    assert_eq!(no_panic(|| setup.verify_query(q, &bad)), Err("input salt length rejected".into()), "S input salt length (short)"); n += 1;
    // S FRI salt length (streaming.rs:218). Without it the FRI root rejects with "FRI path rejected".
    for r in 0..2 {
        let bad = mirror_query(&qs[q], |m| { m.fri[r].opening_proof.0[0][0].pop(); });
        assert_eq!(no_panic(|| setup.verify_query(q, &bad)), Err("FRI salt length rejected".into()), "S FRI salt length (short, round {r})"); n += 1;
        let bad = mirror_query(&qs[q], |m| m.fri[r].opening_proof.0[0][0].push(Val::ZERO));
        assert_eq!(no_panic(|| setup.verify_query(q, &bad)), Err("FRI salt length rejected".into()), "S FRI salt length (long, round {r})"); n += 1;
    }
    println!("TALLY guard-pins-query total={n} agree={n} disagree=0");
}

/// V7 C1. S row width (streaming.rs:109) is safety-redundant with S opening width (streaming.rs:141): every input it
/// rejects is rejected later with the same message (see `guard_backstops`). What it adds is precedence: a wrong-width
/// row is refused at ITS batch, before that batch is hashed and before any later batch is read. This pins that.
/// Batch 0 gets one extra row element and the setup's batch-0 root is forged to the root of that wider row (as if
/// on-chain setup had committed it), so batch 0's Merkle check passes; batch 1 gets a short salt. With the guard the
/// answer is batch 0's "input opening rejected"; without it batch 0 passes and batch 1 answers "input salt length
/// rejected".
#[test]
fn guard_pins_row_width() {
    use p3_symmetric::{CryptographicHasher, MerkleCap, PseudoCompressionFunction};
    silence_panics();
    let c = case0(28);
    let (setup, qs) = pool_stmt::streaming::prepare_with_queries(&c.proof(), &c.pis, 28).unwrap();
    let base: SetupM = postcard::from_bytes(&postcard::to_allocvec(&setup).unwrap()).unwrap();
    let mut n = 0;
    for q in [0usize, 27] {
        let index = base.indices[q];
        // Root of batch 0 as streaming.rs:111-117 computes it (hash_rows, then the 22-level path).
        let root_of = |m: &QueryMirror| {
            let b = &m.inputs[0];
            let mut node = pool_stmt::FieldHash::new(pool_stmt::SolSha256).hash_iter(
                b.opened_values[0].iter().zip(&b.opening_proof.0[0]).flat_map(|(r, s)| r.iter().chain(s).copied()));
            let comp = pool_stmt::Compress::new(pool_stmt::SolSha256);
            for (level, &sib) in b.opening_proof.1.sibling_hashes.iter().enumerate() {
                node = comp.compress(if (index >> level) & 1 == 0 { [node, sib] } else { [sib, node] });
            }
            node
        };
        let honest: QueryMirror = postcard::from_bytes(&postcard::to_allocvec(&qs[q]).unwrap()).unwrap();
        assert_eq!(root_of(&honest), base.claims[0].root.as_ref()[0], "root replica matches the honest batch-0 root");
        let mut wide: QueryMirror = postcard::from_bytes(&postcard::to_allocvec(&qs[q]).unwrap()).unwrap();
        wide.inputs[0].opened_values[0][0].push(Val::ZERO);
        let forged = forge_setup(&base, |m| m.claims[0].root = MerkleCap::new(vec![root_of(&wide)]));
        // Control: the forged root accepts the wide batch 0, so with an honest batch 1 the only rejection left is
        // S opening width (same message): the forged setup is not refused for some other reason first.
        let ctl: pool_stmt::streaming::Query = postcard::from_bytes(&postcard::to_allocvec(&wide).unwrap()).unwrap();
        assert_eq!(no_panic(|| forged.verify_query(q, &ctl)), Err("input opening rejected".into()), "control q{q}");
        wide.inputs[1].opening_proof.0[0][0].pop();
        let bad: pool_stmt::streaming::Query = postcard::from_bytes(&postcard::to_allocvec(&wide).unwrap()).unwrap();
        assert_eq!(no_panic(|| forged.verify_query(q, &bad)), Err("input opening rejected".into()), "S row width q{q}");
        // The same batch-1 salt fault alone is reported by the salt check, so the message above can only come from batch 0.
        let salt_only = mirror_query(&qs[q], |m| { m.inputs[1].opening_proof.0[0][0].pop(); });
        assert_eq!(no_panic(|| setup.verify_query(q, &salt_only)), Err("input salt length rejected".into()), "salt only q{q}");
        n += 1;
    }
    println!("TALLY guard-pins-row-width total={n} agree={n} disagree=0");
}

#[test]
fn guard_pins_cached_shape() {
    // S cached shape (streaming.rs:684): the session's suite (query count, cache size) must match the setup's.
    // Without the guard, query 0 of a mismatched pair is ACCEPTED (verify_query_inner only checks the setup's own nq).
    silence_panics();
    let (c28, c42) = (case0(28), case0(42));
    let f28 = chain_setup(&input_wire(&c28.proof(), &c28.pis).unwrap(), 28, &PID).unwrap();
    let f42 = chain_setup(&input_wire(&c42.proof(), &c42.pis).unwrap(), 42, &PID).unwrap();
    let (q28, q42) = (honest_queries(&c28).unwrap(), honest_queries(&c42).unwrap());
    let want = Err("invalid cached query shape".to_string());
    // control: matching pairs accept query 0
    { let mut s = Session::new(28, f28.clone()); let w = s.wire_for(0, &q28[0]); assert_eq!(s.submit(0, &w), Ok(())); }
    { let mut s = Session::new(42, f42.clone()); let w = s.wire_for(0, &q42[0]); assert_eq!(s.submit(0, &w), Ok(())); }
    { let mut s = Session::new(28, f42.clone()); let w = s.wire_for(0, &q42[0]); assert_eq!(s.submit(0, &w), want, "T192 setup in a T128 session"); }
    { let mut s = Session::new(42, f28.clone()); let w = s.wire_for(0, &q28[0]); assert_eq!(s.submit(0, &w), want, "T128 setup in a T192 session"); }
    { let mut s = Session::new(28, f28.clone()); s.cache = vec![0; pool_stmt::streaming::CACHE_BYTES_T192];
      let w = s.wire_for(0, &q28[0]); assert_eq!(s.submit(0, &w), want, "T128 setup with a T192-sized cache"); }
    println!("TALLY guard-pins-cached-shape total=3 agree=3 disagree=0");
}

#[test]
fn guard_pins_setup() {
    silence_panics();
    use pool_stmt::{binwire, setup};
    let mut n = 0;
    let c = case0(28);
    let pis = c.pis.clone();
    let w = input_wire(&c.proof(), &pis).unwrap();
    let wire_of = |f: &dyn Fn(&mut Proof, &mut Vec<Val>)| { let (mut p, mut v) = (c.proof(), pis.clone()); f(&mut p, &mut v); input_wire(&p, &v).unwrap() };
    let stage = |st: &mut setup::Progress, w: &[u8], s: u8| no_panic(|| setup::advance_with_queries_for(st, w, s, 28, &PID).map(|o| o.is_some()));
    // S hidden count / matrices / points / width (streaming.rs:359-365, setup stage 6). One extra hidden opening at each
    // level. Without the guard, extra claims/matrices/points are dropped by `zip` and the setup is IDENTICAL to the
    // honest one (a second accepted encoding of the same proof); an extra value yields a setup that is accepted here.
    let hidden: [(&str, &dyn Fn(&mut Proof, &mut Vec<Val>)); 4] = [
        ("S hidden count", &|p, _| { let x = p.opening_proof.0[0].clone(); p.opening_proof.0.push(x); }),
        ("S hidden matrices", &|p, _| { let x = p.opening_proof.0[2][0].clone(); p.opening_proof.0[2].push(x); }),
        ("S hidden points", &|p, _| { let x = p.opening_proof.0[1][0][0].clone(); p.opening_proof.0[1][0].push(x); }),
        ("S hidden width", &|p, _| p.opening_proof.0[0][0][0].push(Challenge::ZERO)),
    ];
    for (name, f) in hidden {
        let bad = wire_of(f);
        assert!(bad.len() <= setup::MAX_INPUT_BYTES, "{name}: fixture over the size cap");
        assert_eq!(chain_setup(&bad, 28, &PID), Err("setup transcript".into()), "{name}"); n += 1;
    }
    // P transcript input shape (setup.rs:28): stage 0 must refuse a wrong degree / public count / missing random
    // commitment. Without it stage 0 passes (stage 4's own shape check rejects later, or the unwrap panics).
    let shape: [(&str, &dyn Fn(&mut Proof, &mut Vec<Val>)); 3] = [
        ("degree_bits 11", &|p, _| p.degree_bits = 11),
        ("publics short", &|_, v| { v.pop(); }),
        ("random commitment None", &|p, _| p.commitments.random = None),
    ];
    for (name, f) in shape {
        let bad = wire_of(f);
        assert_eq!(stage(&mut setup::Progress::empty(), &bad, 0), Err("invalid setup input shape".into()), "P transcript input shape: {name}"); n += 1;
    }
    // P random len only (setup.rs:70): random opening with 9 or 7 values. Without it stages 4..7 all pass.
    let random: [(&str, &dyn Fn(&mut Proof, &mut Vec<Val>)); 2] = [
        ("random +1", &|p, _| p.opened_values.random.as_mut().unwrap().push(Challenge::ZERO)),
        ("random -1", &|p, _| { p.opened_values.random.as_mut().unwrap().pop(); }),
    ];
    for (name, f) in random {
        assert_eq!(chain_setup(&wire_of(f), 28, &PID), Err("setup rejected".into()), "P random len only: {name}"); n += 1;
    }
    // P input digest (setup.rs:155): another valid proof's input at stage 1. Stage 1 itself has no other check that
    // could notice, so without the guard it returns Ok.
    let c2 = cases(28).remove(1); let w2 = input_wire(&c2.proof(), &c2.pis).unwrap();
    { let mut st = setup::Progress::empty(); assert_eq!(stage(&mut st, &w, 0), Ok(false));
      assert_eq!(stage(&mut st, &w2, 1), Err("setup input changed".into()), "P input digest (stage 1)"); n += 1;
      for s in 1..7 { stage(&mut st, &w, s).unwrap(); }
      assert_eq!(stage(&mut st, &w2, 7), Err("setup input changed".into()), "P input digest (stage 7)"); n += 1; }
    // P input size (setup.rs:157): a well-formed input over the cap (extra hidden claims) decodes and passes stage 0
    // without the guard; the hidden-count check would only reject it at stage 6.
    let big = wire_of(&|p, v| { while input_wire(p, v).unwrap().len() <= setup::MAX_INPUT_BYTES { let x = p.opening_proof.0[2].clone(); p.opening_proof.0.push(x); } });
    assert!(big.len() > setup::MAX_INPUT_BYTES && binwire::decode_input(&big).is_ok());
    assert_eq!(stage(&mut setup::Progress::empty(), &big, 0), Err("setup input too large".into()), "P input size"); n += 1;
    // P periodic shape (setup.rs:168, stages 1..3) and P periodic shape 2 (setup.rs:173, stages 4..7): the program-owned
    // Progress carries a periodic vector of the wrong length. Without either guard the stage it protects returns Ok.
    { let mut st = setup::Progress::empty(); stage(&mut st, &w, 0).unwrap(); st.periodic.pop();
      assert_eq!(stage(&mut st, &w, 1), Err("setup periodic shape".into()), "P periodic shape"); n += 1; }
    { let mut st = setup::Progress::empty(); for s in 0..4 { stage(&mut st, &w, s).unwrap(); } st.periodic.pop();
      assert_eq!(stage(&mut st, &w, 4), Err("setup periodic shape".into()), "P periodic shape 2"); n += 1; }
    // B preprocessed (binwire.rs:231): the codec has no field for preprocessed openings; encoding must refuse rather
    // than silently drop them (decode always yields None).
    { let mut p = strip(&c.proof());
      p.opened_values.preprocessed = Some(p3_uni_stark::PreprocessedOpenedValues { local: vec![], next: None });
      assert_eq!(binwire::encode_input(&setup::Input { proof: p, public: pis.clone() }).err(), Some("preprocessed unsupported"), "B preprocessed"); n += 1; }
    println!("TALLY guard-pins-setup total={n} agree={n} disagree=0");
}

/// Guards that no input can reach in isolation. Each case shows the later check that rejects the same input, so the
/// guard is redundant for safety. These tests pass with or without the guard (the sweep reports them as survivors).
#[test]
fn guard_backstops() {
    silence_panics();
    let c = case0(28);
    let (setup, qs) = pool_stmt::streaming::prepare_with_queries(&c.proof(), &c.pis, 28).unwrap();
    let base: SetupM = postcard::from_bytes(&postcard::to_allocvec(&setup).unwrap()).unwrap();
    // S row width (streaming.rs:109) is implied by S opening width (streaming.rs:141): same row, same first point,
    // same error, and nothing in between (input root, zero-denominator) has side effects or can accept.
    let s = forge_setup(&base, |m| m.claims[1].matrices[0].points[0].values.push(Challenge::ZERO));
    assert_eq!(no_panic(|| s.verify_query(0, &qs[0])), Err("input opening rejected".into()));
    let bad = mirror_query(&qs[0], |m| m.inputs[1].opened_values[0][0].push(Val::ZERO));
    assert_eq!(no_panic(|| setup.verify_query(0, &bad)), Err("input opening rejected".into()));
    // S FRI idx range (streaming.rs:222) is implied by S index range (streaming.rs:90): index < 2^22 gives
    // groups[0] = index >> 3 < 2^19 and groups[1] = index >> 5 < 2^17. Every out-of-range index stops at line 90.
    for bit in [22usize, 24, 27, 31] {
        let s = forge_setup(&base, |m| m.indices[0] |= 1 << bit);
        assert_eq!(no_panic(|| s.verify_query(0, &qs[0])), Err("input opening rejected".into()), "index bit {bit}");
    }
    // P zeta in trace domain (setup.rs:79): zeta is a transcript output, so no input can choose it. If it ever landed
    // in the 2^11 trace subgroup, stage 5 (verify_constraints -> selectors_at_point, verifier.rs:146) inverts the zero
    // vanishing polynomial and panics, which aborts the transaction. Shown for 1, g and g^-1 (the selector poles) and a
    // generic subgroup element.
    use p3_commit::PolynomialSpace;
    let d = p3_field::coset::TwoAdicMultiplicativeCoset::new(Val::ONE, 11).unwrap();
    let g = <Val as p3_field::TwoAdicField>::two_adic_generator(11);
    for z in [Val::ONE, g, g.exp_u64(2047), g.exp_u64(777)] {
        let r = catch_unwind(AssertUnwindSafe(|| { let _ = d.selectors_at_point(Challenge::from(z)); }));
        assert!(r.is_err(), "selectors_at_point did not panic for a trace-domain zeta");
    }
    println!("TALLY guard-backstops total=10 agree=10 disagree=0");
}
