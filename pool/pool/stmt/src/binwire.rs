//! Compact, zero-serde binary codecs for on-chain `Input`, `Progress`, and `Setup`.
//! Eliminates `serde`/`postcard` monomorphs (~48 KB ELF) and varint overhead on sBPF.
use alloc::{vec, vec::Vec};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField32};
use p3_fri::FriProof;
use p3_symmetric::MerkleCap;
use p3_uni_stark::{Commitments, OpenedValues, Proof as StarkProof};
use crate::{
    checkpoint::{Bytes, Saved},
    setup::{Input, Prepared, Progress},
    streaming::{Claim, Matrix, Point, Setup},
    t128s10::{Challenge, Proof, Val},
};

const MAGIC_INPUT: u8 = 0xB1;
const MAGIC_PROGRESS: u8 = 0xB2;
const MAGIC_SETUP: u8 = 0xB3;

struct W(Vec<u8>);
impl W {
    fn u8(&mut self, v: u8) { self.0.push(v); }
    fn u16(&mut self, v: u16) { self.0.extend_from_slice(&v.to_le_bytes()); }
    fn u32(&mut self, v: u32) { self.0.extend_from_slice(&v.to_le_bytes()); }
    fn bytes(&mut self, b: &[u8]) { self.0.extend_from_slice(b); }
    fn len_bytes(&mut self, b: &[u8]) { self.u16(b.len() as u16); self.bytes(b); }
    fn val(&mut self, v: Val) { self.u32(v.as_canonical_u32()); }
    fn ext(&mut self, c: Challenge) {
        for &v in BasedVectorSpace::<Val>::as_basis_coefficients_slice(&c) { self.val(v); }
    }
    fn ext_vec(&mut self, vs: &[Challenge]) {
        self.u16(vs.len() as u16);
        for &c in vs { self.ext(c); }
    }
    fn cap(&mut self, cap: &MerkleCap<Val, [u8; 32]>) {
        let s = cap.as_ref();
        self.u8(s.len() as u8);
        for h in s { self.bytes(h); }
    }
    fn claim(&mut self, c: &Claim) {
        self.cap(&c.root);
        self.u8(c.matrices.len() as u8);
        for m in &c.matrices {
            self.val(m.shift);
            self.u8(m.log_height as u8);
            self.u8(m.points.len() as u8);
            for p in &m.points {
                self.ext(p.point);
                self.ext_vec(&p.values);
            }
        }
    }
}

struct R<'a> { b: &'a [u8], p: usize }
impl<'a> R<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], &'static str> {
        let end = self.p.checked_add(n).ok_or("short binwire")?;
        let s = self.b.get(self.p..end).ok_or("short binwire")?;
        self.p = end;
        Ok(s)
    }
    fn finish(&self) -> Result<(), &'static str> {
        if self.p == self.b.len() { Ok(()) } else { Err("trailing binwire") }
    }
    fn u8(&mut self) -> Result<u8, &'static str> { Ok(self.take(1)?[0]) }
    fn u16(&mut self) -> Result<u16, &'static str> { Ok(u16::from_le_bytes(self.take(2)?.try_into().unwrap())) }
    fn u32(&mut self) -> Result<u32, &'static str> { Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap())) }
    fn arr32(&mut self) -> Result<[u8; 32], &'static str> { Ok(self.take(32)?.try_into().unwrap()) }
    fn len_bytes(&mut self) -> Result<Vec<u8>, &'static str> {
        let n = self.u16()? as usize;
        Ok(self.take(n)?.to_vec())
    }
    fn val(&mut self) -> Result<Val, &'static str> {
        let x = self.u32()?;
        if x >= Val::ORDER_U32 { return Err("noncanonical field"); }
        Ok(Val::from_u32(x))
    }
    fn ext(&mut self) -> Result<Challenge, &'static str> {
        let mut coeffs = [Val::ZERO; 8];
        for c in &mut coeffs { *c = self.val()?; }
        Ok(Challenge::from_basis_coefficients_slice(&coeffs).unwrap())
    }
    fn ext_vec(&mut self) -> Result<Vec<Challenge>, &'static str> {
        let n = self.u16()? as usize;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n { out.push(self.ext()?); }
        Ok(out)
    }
    fn cap(&mut self) -> Result<MerkleCap<Val, [u8; 32]>, &'static str> {
        let n = self.u8()? as usize;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n { v.push(self.arr32()?); }
        Ok(MerkleCap::new(v))
    }
    fn claim(&mut self) -> Result<Claim, &'static str> {
        let root = self.cap()?;
        let nm = self.u8()? as usize;
        let mut matrices = Vec::with_capacity(nm);
        for _ in 0..nm {
            let shift = self.val()?;
            let log_height = self.u8()? as usize;
            let np = self.u8()? as usize;
            let mut points = Vec::with_capacity(np);
            for _ in 0..np {
                let point = self.ext()?;
                let values = self.ext_vec()?;
                points.push(Point { point, values });
            }
            matrices.push(Matrix { shift, log_height, points });
        }
        Ok(Claim { root, matrices })
    }
}

pub fn encode_setup(s: &Setup) -> Vec<u8> {
    let mut w = W(Vec::with_capacity(12_000));
    w.u8(MAGIC_SETUP);
    w.u32(s.version);
    w.u8(s.claims.len() as u8);
    for c in &s.claims { w.claim(c); }
    w.ext(s.alpha);
    w.ext_vec(&s.betas);
    w.u16(s.indices.len() as u16);
    for &i in &s.indices { w.u32(i as u32); }
    w.u8(s.commits.len() as u8);
    for c in &s.commits { w.cap(c); }
    w.ext_vec(&s.final_poly);
    w.0
}

pub fn decode_setup(b: &[u8]) -> Result<Setup, &'static str> {
    let mut r = R { b, p: 0 };
    if r.u8()? != MAGIC_SETUP { return Err("bad setup magic"); }
    let version = r.u32()?;
    let nc = r.u8()? as usize;
    let mut claims = Vec::with_capacity(nc);
    for _ in 0..nc { claims.push(r.claim()?); }
    let alpha = r.ext()?;
    let betas = r.ext_vec()?;
    let ni = r.u16()? as usize;
    let mut indices = Vec::with_capacity(ni);
    for _ in 0..ni { indices.push(r.u32()? as usize); }
    let ncm = r.u8()? as usize;
    let mut commits = Vec::with_capacity(ncm);
    for _ in 0..ncm { commits.push(r.cap()?); }
    let final_poly = r.ext_vec()?;
    r.finish()?;
    Ok(Setup { version, claims, alpha, betas, indices, commits, final_poly })
}

pub fn encode_progress(p: &Progress) -> Vec<u8> {
    let mut w = W(Vec::with_capacity(10_000));
    w.u8(MAGIC_PROGRESS);
    w.u8(p.phase);
    w.bytes(&p.digest);
    w.bytes(&p.output_digest);
    w.ext_vec(&p.periodic);
    match &p.prepared {
        None => w.u8(0),
        Some(pr) => {
            w.u8(1);
            for &c in &pr.context { w.ext(c); }
            w.u8(pr.claims.len() as u8);
            for c in &pr.claims { w.claim(c); }
            match &pr.saved {
                None => w.u8(0),
                Some((alpha, saved)) => {
                    w.u8(1);
                    w.ext(*alpha);
                    w.len_bytes(&saved.0.input);
                    w.len_bytes(&saved.0.output);
                }
            }
        }
    }
    w.0
}

pub fn decode_progress(b: &[u8]) -> Result<Progress, &'static str> {
    let mut r = R { b, p: 0 };
    if r.u8()? != MAGIC_PROGRESS { return Err("bad progress magic"); }
    let phase = r.u8()?;
    let digest = r.arr32()?;
    let output_digest = r.arr32()?;
    let periodic = r.ext_vec()?;
    let prepared = match r.u8()? {
        0 => None,
        1 => {
            let context = [r.ext()?, r.ext()?, r.ext()?];
            let nc = r.u8()? as usize;
            let mut claims = Vec::with_capacity(nc);
            for _ in 0..nc { claims.push(r.claim()?); }
            let saved = match r.u8()? {
                0 => None,
                1 => {
                    let alpha = r.ext()?;
                    let input = r.len_bytes()?;
                    let output = r.len_bytes()?;
                    Some((alpha, Saved(Bytes { input, output })))
                }
                _ => return Err("bad saved tag"),
            };
            Some(Prepared { context, claims, saved })
        }
        _ => return Err("bad prepared tag"),
    };
    r.finish()?;
    Ok(Progress { phase, digest, output_digest, periodic, prepared })
}

pub fn encode_input(inp: &Input) -> Result<Vec<u8>, &'static str> {
    let pr = &inp.proof;
    if !pr.opening_proof.1.input_openings.is_empty() || !pr.opening_proof.1.commit_phase_openings.is_empty() {
        return Err("setup input must strip query openings");
    }
    let mut w = W(Vec::with_capacity(11_500));
    w.u8(MAGIC_INPUT);
    // Commitments
    w.cap(&pr.commitments.trace);
    w.cap(&pr.commitments.quotient_chunks);
    match &pr.commitments.random {
        None => w.u8(0),
        Some(c) => { w.u8(1); w.cap(c); }
    }
    // OpenedValues
    w.ext_vec(&pr.opened_values.trace_local);
    match &pr.opened_values.trace_next {
        None => w.u8(0),
        Some(v) => { w.u8(1); w.ext_vec(v); }
    }
    if pr.opened_values.preprocessed.is_some() { return Err("preprocessed unsupported"); }
    w.u8(pr.opened_values.quotient_chunks.len() as u8);
    for qc in &pr.opened_values.quotient_chunks { w.ext_vec(qc); }
    match &pr.opened_values.random {
        None => w.u8(0),
        Some(v) => { w.u8(1); w.ext_vec(v); }
    }
    // Hidden openings: Vec<Vec<Vec<Vec<Challenge>>>>
    w.u8(pr.opening_proof.0.len() as u8);
    for c in &pr.opening_proof.0 {
        w.u8(c.len() as u8);
        for m in c {
            w.u8(m.len() as u8);
            for pt in m { w.ext_vec(pt); }
        }
    }
    // FRI proof skeleton
    let fri = &pr.opening_proof.1;
    w.u8(fri.commit_phase_commits.len() as u8);
    for c in &fri.commit_phase_commits { w.cap(c); }
    w.u8(fri.commit_pow_witnesses.len() as u8);
    for &v in &fri.commit_pow_witnesses { w.val(v); }
    w.val(fri.batch_pow_witness);
    w.val(fri.query_pow_witness);
    w.ext_vec(&fri.final_poly);
    // Degree + OOD pow
    w.u8(pr.degree_bits as u8);
    w.val(pr.ood_pow_witness);
    // Public values
    w.u16(inp.public.len() as u16);
    for &v in &inp.public { w.val(v); }
    Ok(w.0)
}

pub fn decode_input(b: &[u8]) -> Result<Input, &'static str> {
    let mut r = R { b, p: 0 };
    if r.u8()? != MAGIC_INPUT { return Err("bad input magic"); }
    let trace = r.cap()?;
    let quotient_chunks_c = r.cap()?;
    let random_c = match r.u8()? { 0 => None, 1 => Some(r.cap()?), _ => return Err("bad opt") };
    let trace_local = r.ext_vec()?;
    let trace_next = match r.u8()? { 0 => None, 1 => Some(r.ext_vec()?), _ => return Err("bad opt") };
    let nqc = r.u8()? as usize;
    let mut quotient_chunks = Vec::with_capacity(nqc);
    for _ in 0..nqc { quotient_chunks.push(r.ext_vec()?); }
    let random_v = match r.u8()? { 0 => None, 1 => Some(r.ext_vec()?), _ => return Err("bad opt") };
    let nh0 = r.u8()? as usize;
    let mut hidden = Vec::with_capacity(nh0);
    for _ in 0..nh0 {
        let nh1 = r.u8()? as usize;
        let mut mvec = Vec::with_capacity(nh1);
        for _ in 0..nh1 {
            let nh2 = r.u8()? as usize;
            let mut pvec = Vec::with_capacity(nh2);
            for _ in 0..nh2 { pvec.push(r.ext_vec()?); }
            mvec.push(pvec);
        }
        hidden.push(mvec);
    }
    let nfc = r.u8()? as usize;
    let mut commit_phase_commits = Vec::with_capacity(nfc);
    for _ in 0..nfc { commit_phase_commits.push(r.cap()?); }
    let ncp = r.u8()? as usize;
    let mut commit_pow_witnesses = Vec::with_capacity(ncp);
    for _ in 0..ncp { commit_pow_witnesses.push(r.val()?); }
    let batch_pow_witness = r.val()?;
    let query_pow_witness = r.val()?;
    let final_poly = r.ext_vec()?;
    let degree_bits = r.u8()? as usize;
    let ood_pow_witness = r.val()?;
    let npub = r.u16()? as usize;
    let mut public = Vec::with_capacity(npub);
    for _ in 0..npub { public.push(r.val()?); }
    r.finish()?;
    let proof: Proof = StarkProof {
        commitments: Commitments { trace, quotient_chunks: quotient_chunks_c, random: random_c },
        opened_values: OpenedValues { trace_local, trace_next, preprocessed: None, quotient_chunks, random: random_v },
        opening_proof: (hidden, FriProof {
            commit_phase_commits,
            commit_phase_openings: vec![],
            input_openings: vec![],
            final_poly,
            batch_pow_witness,
            commit_pow_witnesses,
            query_pow_witness,
        }),
        degree_bits,
        ood_pow_witness,
    };
    Ok(Input { proof, public })
}
