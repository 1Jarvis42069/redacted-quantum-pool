#!/usr/bin/env python3
"""TEST-ONLY guard mutation sweep (deep-audit step 8). For each guard: disable its WHOLE condition
(`if false && (COND)`), or drop one observation / one sub-condition, run the difftest suite, record whether
some test failed, then restore the file with `git checkout -- <file>`. A mutant that leaves every test green
is a SURVIVOR (a guard no test pins), unless it is on the EQUIVALENT list (shown unkillable; see there).
Exit 0 only when every mutant run is KILLED, or SURVIVED and on EQUIVALENT. Exit 1 when any other mutant is not
killed, or when an EQUIVALENT mutant is KILLED (its argument no longer holds: take it off the list).
Run from pool/:
  python3 difftest/tools/guard_mutation.py --check-patterns   # verify all targets match uniquely (fast, no cargo)
  python3 difftest/tools/guard_mutation.py [filter]
Cargo runs with --test-threads=1."""
import os, re, subprocess, sys, time

POOL = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
S = "stmt/src/"
# (id, file, kind, arg).
# kind 'if': arg is an exact unique `if ... {` text span; condition is wrapped as `if false && (COND) {`.
# kind 'sub': arg is (old, new) exact text replacement that must occur exactly once.
M = [
 ("S setup shape", S+"streaming.rs", "if",
  "if self.version != 1 || !(nq == 28 || nq == 42) || query>=nq || self.betas.len()!=2 || self.commits.len()!=2 || self.final_poly.len()!=128 {"),
 ("S setup domains", S+"streaming.rs", "if",
  "if self.claims.len()!=3 || self.claims.iter().any(|c| c.matrices.iter().any(|m| m.log_height!=12)) {"),
 ("S round count", S+"streaming.rs", "if",
  "if p.inputs.len()!=3 || p.fri.len()!=2 {"),
 ("S index range", S+"streaming.rs", "if",
  "if index >= (1usize<<22) {"),
 ("S input opening shape", S+"streaming.rs", "if",
  "if claim.root.as_ref().len()!=1\n"
  "                || bo.opened_values.len()!=1 || bo.opened_values[0].len()!=mats.len()\n"
  "                || bo.opening_proof.0.len()!=1 || bo.opening_proof.0[0].len()!=mats.len()\n"
  "                || bo.opening_proof.1.sibling_hashes.len()!=22-cd {"),
 ("S input salt length", S+"streaming.rs", "if",
  "if bo.opening_proof.0[0].iter().any(|salt| salt.len()!=SALT_ELEMS) {"),
 ("S row width", S+"streaming.rs", "if",
  "if row.len() != first.values.len() {"),
 ("S input root", S+"streaming.rs", "if",
  "if node != target { return Err(\"input opening rejected\"); }"),
 ("S zero denominator", S+"streaming.rs", "if",
  "if d.is_zero() { return Err(\"input opening rejected\"); }"),
 ("S opening width", S+"streaming.rs", "if",
  "if mat_opening.len() != pt.values.len() {"),
 ("S fold sibling count", S+"streaming.rs", "if",
  "if p.fri[r].sibling_values.len() != 1 || p.fri[r].sibling_values[0].len() != arity - 1 {"),
 ("S final poly", S+"streaming.rs", "if",
  "if value != folded {"),
 ("S FRI path shape", S+"streaming.rs", "if",
  "if self.commits[r].as_ref().len()!=1\n"
  "                || step.opening_proof.0.len()!=1 || step.opening_proof.0[0].len()!=1\n"
  "                || sibs.len()!=h-cd {"),
 ("S FRI salt length", S+"streaming.rs", "if",
  "if step.opening_proof.0[0][0].len()!=SALT_ELEMS {"),
 ("S FRI idx range", S+"streaming.rs", "if",
  "if idx >= (1usize<<h) {"),
 ("S FRI root", S+"streaming.rs", "if",
  "if node != target { return Err(\"FRI path rejected\"); }"),
 ("S hidden count", S+"streaming.rs", "if",
  "if claims.len()!=3 || proof.opening_proof.0.len()!=3 {return Err(\"setup transcript\");}"),
 ("S hidden matrices", S+"streaming.rs", "if",
  "if c.matrices.len()!=hidden.len() {return Err(\"setup transcript\");}"),
 ("S hidden points", S+"streaming.rs", "if",
  "if m.points.len()!=hidden.len() {return Err(\"setup transcript\");}"),
 ("S hidden width", S+"streaming.rs", "if",
  "if hidden.len()!=EXT_DEGREE {return Err(\"setup transcript\");}"),
 ("S FRI proof shape", S+"streaming.rs", "if",
  "if fri.commit_phase_commits.len()!=2 || fri.commit_pow_witnesses.len()!=2 || fri.final_poly.len()!=128 {"),
 ("S receipt idempotence", S+"streaming.rs", "if",
  "if receipt.iter().any(|&b|b!=0) {"),
 ("S immutable put", S+"streaming.rs", "if",
  "if self.bytes[p..p+4]==key.to_le_bytes() {"),
 ("S cached shape", S+"streaming.rs", "if",
  "if q>=expected_queries || self.indices.len()!=expected_queries || cache.slots!=expected_slots || p.inputs.len()!=3 || p.fri.len()!=2 {"),
 ("S cached order", S+"streaming.rs", "if",
  "if cache.header[0] as usize!=q {"),
 ("S canonical cached path", S+"streaming.rs", "if",
  "if wire.next().is_some() {"),
 ("T observe opened values", S+"streaming.rs", "sub", ("ch.observe_slice(BasedVectorSpace::<Val>::as_basis_coefficients_slice(v));\n                }\n            }\n        }\n    }\n    let alpha", "let _ = v;\n                }\n            }\n        }\n    }\n    let alpha")),
 ("T observe FRI commit", S+"streaming.rs", "sub", ("        ch.observe(commit.clone());\n        betas", "        let _ = commit;\n        betas")),
 ("T observe final poly", S+"streaming.rs", "sub", ("    for v in &fri.final_poly {\n        ch.observe_slice", "    for v in &fri.final_poly[..0] {\n        ch.observe_slice")),
 ("T PCS seed", S+"streaming.rs", "sub", ("    observe_seed(ch, &PCS_SEED);\n", "")),
 ("T FRI seed", S+"streaming.rs", "sub", ("    observe_seed(ch, fri_seed);\n", "")),
 ("P transcript input shape", S+"setup.rs", "if",
  "if input.proof.degree_bits!=12 || input.public.len()!=Air::NUM_PUBLIC || input.proof.commitments.random.is_none() || !input.proof.opening_proof.1.input_openings.is_empty() || !input.proof.opening_proof.1.commit_phase_openings.is_empty() {"),
 ("P stage4 shape (whole)", S+"setup.rs", "if",
  "if proof.degree_bits != 12 || input.public.len() != Air::NUM_PUBLIC\n"
  "        || ov.preprocessed.is_some()\n"
  "        || ov.trace_local.len() != Air::WIDTH\n"
  "        || ov.trace_next.as_ref().is_none_or(|v| v.len() != Air::WIDTH)\n"
  "        || ov.quotient_chunks.len() != 8\n"
  "        || ov.quotient_chunks.iter().any(|qc| qc.len() != EXT_DEGREE)\n"
  "        || ov.random.as_ref().is_none_or(|r| r.len() != EXT_DEGREE)\n"
  "        || proof.commitments.random.is_none()\n"
  "        || proof.ood_pow_witness != Val::ZERO\n"
  "    {"),
 ("P ood pow only", S+"setup.rs", "sub", ("        || proof.ood_pow_witness != Val::ZERO\n", "")),
 ("P random len only", S+"setup.rs", "sub", ("        || ov.random.as_ref().is_none_or(|r| r.len() != EXT_DEGREE)\n", "")),
 ("P zeta in trace domain", S+"setup.rs", "if",
  "if init_trace_domain.vanishing_poly_at_point(zeta).is_zero() {"),
 ("P stage range", S+"setup.rs", "if",
  "if stage>7 || state.phase<stage {"),
 ("P input digest", S+"setup.rs", "if",
  "if state.phase>0 && state.digest!=digest {"),
 ("P replay no-op", S+"setup.rs", "if",
  "if stage<state.phase {"),
 ("P input size", S+"setup.rs", "if",
  "if wire.len()>MAX_INPUT_BYTES {"),
 ("P periodic shape", S+"setup.rs", "if",
  "if state.periodic.len()!=ncols {"),
 ("P periodic shape 2", S+"setup.rs", "if",
  "if state.periodic.len()!=a.num_periodic_columns() {"),
 ("P stage5 constraints", S+"setup.rs", "sub", ("z,alpha,quotient).map_err(|_|\"setup rejected\")?;", "z,alpha,quotient).ok();")),
 ("T observe trace commit", S+"setup.rs", "sub", ("    c.observe(input.proof.commitments.trace.clone());\n", "")),
 ("T observe publics", S+"setup.rs", "sub", ("    c.observe_slice(&input.public);\n", "")),
 ("T observe quotient commit", S+"setup.rs", "sub", ("    c.observe(input.proof.commitments.quotient_chunks.clone());\n", "")),
 ("T observe random commit", S+"setup.rs", "sub", ("    c.observe(input.proof.commitments.random.clone().unwrap());\n", "")),
 ("T STARK seed", S+"setup.rs", "sub", ("    streaming::observe_seed(&mut c, &STARK_SEED);\n", "")),
 ("T POOL_DOM", S+"checkpoint.rs", "sub", ("            c.observe(Val::from_u64(b as u64));\n", "            let _ = b;\n")),
 ("K packed padding", S+"packed.rs", "if",
  "if packed[FIELD_BYTES-1]>>5!=0 {"),
 ("K packed canonical", S+"packed.rs", "if",
  "if x>=Val::ORDER_U32 {"),
 ("K packed trailing", S+"packed.rs", "if",
  "if r.pos!=wire.len() {"),
 ("W frame length", S+"wire.rs", "if",
  "if frame.len() != frame_bytes || frame_bytes < 4 {"),
 ("W payload bounds", S+"wire.rs", "if",
  "if n > frame_bytes - 4 {"),
 ("W frame padding", S+"wire.rs", "if",
  "if frame[4+n..].iter().any(|&b| b != 0) {"),
 ("B binwire canonical", S+"binwire.rs", "if",
  "if x >= Val::ORDER_U32 {"),
 ("B setup magic (read kept)", S+"binwire.rs", "sub", ("if r.u8()? != MAGIC_SETUP {", "if r.u8()? != MAGIC_SETUP && false {")),
 ("B progress magic (read kept)", S+"binwire.rs", "sub", ("if r.u8()? != MAGIC_PROGRESS {", "if r.u8()? != MAGIC_PROGRESS && false {")),
 ("B preprocessed", S+"binwire.rs", "if",
  "if pr.opened_values.preprocessed.is_some() {"),
 ("B input magic (read kept)", S+"binwire.rs", "sub", ("if r.u8()? != MAGIC_INPUT {", "if r.u8()? != MAGIC_INPUT && false {")),
]

# Mutants shown to be unkillable by any test that can run (audit-loop/v7/c1-c4.md, section C1; reviewer confirmed both,
# reviewer-c-review.md; reviewer V7 sign-off). Each must SURVIVE: if a test ever KILLS one, the argument went stale and
# the sweep fails until it is removed here. Anything else that is not killed fails the sweep.
# Keyed by the WHOLE mutant (id, file, kind, exact mutated text), not the id alone (reviewer re-check 12-11 L5): a mutant
# that is renamed, moved, or whose mutated text changes no longer matches, and the sweep refuses to run until the
# entry is re-argued and updated here.
EQUIVALENT = {
 ("S FRI idx range", S+"streaming.rs", "if", "if idx >= (1usize<<h) {"):
                    "streaming.rs: index < 2^22 is checked before the fold shifts (arity 3 then 2), so idx < 2^h "
                    "(h = 19, 17) always holds: the guard cannot fire (equivalent mutant)",
 ("P zeta in trace domain", S+"setup.rs", "if", "if init_trace_domain.vanishing_poly_at_point(zeta).is_zero() {"):
                           "setup.rs: zeta is a Fiat-Shamir challenge, not an input; it lies in the 2^11 trace "
                           "subgroup with probability ~2^-237, and even then the mutant cannot accept",
}

def equivalent_ids():
    """The ids on EQUIVALENT. Every entry must equal one mutant in M exactly (id, file, kind and mutated text);
    otherwise AssertionError, so a renamed or changed mutant is never accepted as equivalent."""
    ids = [m for m, _, _, _ in M]
    assert len(ids) == len(set(ids)), "mutant ids in M are not unique"
    stale = [k[0] if isinstance(k, tuple) else k for k in EQUIVALENT if k not in set(M)]
    assert not stale, f"EQUIVALENT entries match no mutant in M by id, file, kind and exact text (re-argue them): {stale}"
    return [k[0] for k in EQUIVALENT]

def classify(res, flt=""):
    """res: [(mutant id, verdict)] from a sweep. Returns (report lines, exit code). Pure, so it is unit tested
    (difftest/tools/test_guard_mutation.py)."""
    eq = equivalent_ids()
    killed = [m for m, v in res if v.startswith("KILLED")]
    accepted = [m for m, v in res if m in eq and v == "SURVIVED"]
    eq_killed = [m for m, v in res if m in eq and v.startswith("KILLED")]
    surv = [m for m, v in res if not v.startswith("KILLED") and m not in accepted]
    # An unfiltered sweep must have run every EQUIVALENT mutant (a sweep that stopped early proves nothing).
    eq_missing = [m for m in eq if flt in m and m not in {r for r, _ in res}]
    out = [f"EQUIVALENT accepted={len(accepted)}: {accepted}"]
    if eq_killed: out.append(f"EQUIVALENT-KILLED: {eq_killed} (a test now kills it: the equivalence argument is stale; remove it from EQUIVALENT)")
    if eq_missing: out.append(f"EQUIVALENT-NOT-RUN: {eq_missing}")
    out.append(f"MUTATION total={len(res)} killed={len(killed)} equivalent={len(accepted)} not-killed={len(surv)}: {surv}")
    return out, (1 if surv or eq_killed or eq_missing else 0)

def mutate(path, kind, arg):
    src = open(path).read()
    if kind == "sub":
        old, new = arg
        assert src.count(old) == 1, f"{path}: pattern occurs {src.count(old)} times: {old!r}"
        return src.replace(old, new, 1)
    assert kind == "if", f"unknown kind: {kind}"
    old = arg
    assert src.count(old) == 1, f"{path}: if-pattern occurs {src.count(old)} times: {old!r}"
    assert old.startswith("if "), f"{path}: if-pattern must start with 'if ': {old!r}"
    brace = old.find("{")
    assert brace != -1, f"{path}: if-pattern missing '{{': {old!r}"
    cond = old[3:brace].strip()
    new = f"if false && ({cond}) " + old[brace:]
    return src.replace(old, new, 1)

def run():
    env = os.environ.copy()
    env.setdefault("RUST_LOG", "warn")
    label = env.get("HEAVY_LABEL", "f2-guard-mutation")
    cmd = ["cargo", "test", "--offline", "-p", "pool-difftest", "--release", "--test", "diff",
           "--", "--test-threads=1"]
    r = subprocess.run(cmd, cwd=POOL, env=env, capture_output=True, text=True)
    out = r.stdout + r.stderr
    if "could not compile" in out or "error[E" in out: return "BUILD-ERROR", out
    failed = re.findall(r"^test (\S+) \.\.\. FAILED", out, re.M)
    return ("KILLED " + ",".join(failed)) if failed else ("SURVIVED" if r.returncode == 0 else f"EXIT {r.returncode}"), out

def main():
    args = sys.argv[1:]
    if "--check-patterns" in args:
        for mid, f, kind, arg in M:
            p = os.path.join(POOL, f)
            new = mutate(p, kind, arg)
            assert new != open(p).read(), f"{mid}: mutation was a no-op"
        equivalent_ids()
        print(f"PATTERNS OK: {len(M)}/{len(M)} unique text targets matched; EQUIVALENT {len(EQUIVALENT)} known")
        return
    flt = args[0] if args else ""
    equivalent_ids()  # refuse before a long sweep, not after it
    assert subprocess.run(["git", "diff", "--quiet", "--", "stmt/src"], cwd=POOL).returncode == 0, "stmt/src not clean"
    res = []
    for mid, f, kind, arg in M:
        if flt not in mid: continue
        p = os.path.join(POOL, f); t0 = time.time()
        try:
            new = mutate(p, kind, arg); open(p, "w").write(new)
            verdict, out = run()
        finally:
            subprocess.run(["git", "checkout", "--", f], cwd=POOL, check=True)
        res.append((mid, verdict)); print(f"{mid:<32} {verdict}  ({time.time()-t0:.0f}s)", flush=True)
        if verdict == "BUILD-ERROR": print(out[-1500:])
    assert subprocess.run(["git", "diff", "--quiet", "--", "stmt/src"], cwd=POOL).returncode == 0, "restore failed"
    lines, code = classify(res, flt)
    for l in lines: print(l)
    sys.exit(code)

if __name__ == "__main__": main()
