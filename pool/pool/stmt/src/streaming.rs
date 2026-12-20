//! Streaming-verifier proposal, specialized to T128 / salt10 / FRI37.
//! Setup capture is host-only preparation of already host-verified proofs. It is NOT
//! an implemented on-chain setup protocol. Query verification uses library arithmetic.
//! No caller may authorize a withdrawal until on-chain setup and all 28 queries pass.
use alloc::{vec, vec::Vec, collections::{BTreeMap, BTreeSet}};
use core::marker::PhantomData;
use p3_commit::{CommitmentOpening, MatrixOpening, PointOpening};
use p3_field::{PrimeCharacteristicRing, BasedVectorSpace, TwoAdicField, coset::TwoAdicMultiplicativeCoset};
use p3_fri::{BatchMultiOpening, CommitPhaseMultiStep, FriShape, PcsShape, PcsVerifierTranscript, VerifierTranscript, TwoAdicFriFoldingForMmcs, TwoAdicFriFolding};
use p3_symmetric::{CryptographicHasher, PseudoCompressionFunction, MerkleCap};
use p3_uni_stark::InvalidProofShapeError;
use serde::{Serialize, Deserialize};
use crate::t128s10::*;

pub const SETUP_FRAME_BYTES: usize = 12_928;
pub const MAX_QUERIES: usize = 42;
pub const CACHE_SLOTS_T128: usize = 2048;
pub const CACHE_SLOTS_T192: usize = 3072;
pub const CACHE_BYTES_T128: usize = 8 + CACHE_SLOTS_T128 * 36;
pub const CACHE_BYTES_T192: usize = 8 + CACHE_SLOTS_T192 * 36;

type VM = ValMmcsOf<crate::VerifierRng>;
type CM = ChallengeMmcsOf<crate::VerifierRng>;
type Cap = MerkleCap<Val, [u8;32]>;
pub(crate) type Claims = Vec<CommitmentOpening<Challenge, Cap, TwoAdicMultiplicativeCoset<Val>>>;

#[derive(Clone, Serialize, Deserialize)]
pub struct Point { pub(crate) point: Challenge, pub(crate) values: Vec<Challenge> }
#[derive(Clone, Serialize, Deserialize)]
pub struct Matrix { pub(crate) shift: Val, pub(crate) log_height: usize, pub(crate) points: Vec<Point> }
#[derive(Clone, Serialize, Deserialize)]
pub struct Claim { pub(crate) root: Cap, pub(crate) matrices: Vec<Matrix> }
#[derive(Serialize, Deserialize)]
pub struct Setup {
    pub(crate) version: u32,
    pub(crate) claims: Vec<Claim>,
    pub(crate) alpha: Challenge,
    pub(crate) betas: Vec<Challenge>,
    pub(crate) indices: Vec<usize>,
    pub(crate) commits: Vec<Cap>,
    pub(crate) final_poly: Vec<Challenge>,
}
#[derive(Clone, Serialize, Deserialize)]
pub struct Query {
    pub(crate) inputs: Vec<BatchMultiOpening<Val, VM>>,
    pub(crate) fri: Vec<CommitPhaseMultiStep<Challenge, CM>>,
}

fn mmcs() -> VM {
    VM::new(crate::FieldHash::new(crate::SolSha256), crate::Compress::new(crate::SolSha256), 0, crate::VerifierRng)
}
pub(crate) fn claims_owned(cs: &Claims) -> Vec<Claim> {
    cs.iter().map(|c| Claim { root:c.commitment.clone(), matrices:c.matrices.iter().map(|m| Matrix {
        shift:m.domain.shift(), log_height:m.domain.log_size(), points:m.points.iter().map(|p| Point {point:p.point,values:p.values.clone()}).collect()
    }).collect() }).collect()
}
#[inline(always)]
pub(crate) fn claims_borrowed(claims:&[Claim])->Claims {
        claims.iter().map(|c| CommitmentOpening { commitment:c.root.clone(), matrices:c.matrices.iter().map(|m| MatrixOpening {
            domain:TwoAdicMultiplicativeCoset::new(m.shift,m.log_height).unwrap(), points:m.points.iter().map(|p| PointOpening {point:p.point,values:p.values.clone()}).collect()
        }).collect() }).collect()
}
impl Setup {
    fn claims(&self) -> Claims {
        claims_borrowed(&self.claims)
    }
    pub fn num_queries(&self) -> usize {
        self.indices.len()
    }
    pub fn verify_query(&self, query: usize, p: &Query) -> Result<(), &'static str> {
        self.verify_query_inner(query,p,0,None).map(|_|())
    }
    /// P1b: query whose five paths stop `depth` levels below each root, checked against the
    /// session's authenticated depth-`depth` nodes (`caps[tree]` = this query's ancestor in that tree, from `seal_cap`).
    pub fn verify_query_capped(&self, query: usize, p: &Query, depth: usize, caps: &[[u8;32];5]) -> Result<(), &'static str> {
        if depth != CAP_DEPTH { return Err("invalid cap depth"); }
        self.verify_query_inner(query,p,0,Some((depth,caps))).map(|_|())
    }
    fn verify_query_inner(&self,query:usize,p:&Query,own_all:u32,cap:Option<(usize,&[[u8;32];5])>)->Result<Vec<(u32,[u8;32])>, &'static str> {
        use p3_field::{Field, batch_multiplicative_inverse};
        let nq = self.indices.len();
        if self.version != 1 || !(nq == 28 || nq == 42) || query>=nq || self.betas.len()!=2 || self.commits.len()!=2 || self.final_poly.len()!=128 {
            return Err("invalid setup shape");
        }
        if self.claims.len()!=3 || self.claims.iter().any(|c| c.matrices.iter().any(|m| m.log_height!=12)) {
            return Err("invalid setup domains");
        }
        if p.inputs.len()!=3 || p.fri.len()!=2 { return Err("invalid FRI round count"); }
        let mut index = self.indices[query];
        if index >= (1usize<<22) { return Err("input opening rejected"); }
        let comp = crate::Compress::new(crate::SolSha256);
        let cd = cap.map_or(0, |c| c.0);
        let mut own_nodes = Vec::new();
        // Direct SHA-256 Merkle verification for the 3 input trees (height 22, cap height 0, single query),
        // capturing `own` frontier nodes in the same pass.
        for (batch, (bo, claim)) in p.inputs.iter().zip(&self.claims).enumerate() {
            let mats = &claim.matrices;
            if claim.root.as_ref().len()!=1
                || bo.opened_values.len()!=1 || bo.opened_values[0].len()!=mats.len()
                || bo.opening_proof.0.len()!=1 || bo.opening_proof.0[0].len()!=mats.len()
                || bo.opening_proof.1.sibling_hashes.len()!=22-cd {
                return Err("input opening rejected");
            }
            if bo.opening_proof.0[0].iter().any(|salt| salt.len()!=SALT_ELEMS) {
                return Err("input salt length rejected");
            }
            for (row, mat) in bo.opened_values[0].iter().zip(mats) {
                let first = mat.points.first().ok_or("input opening rejected")?;
                if row.len() != first.values.len() { return Err("input opening rejected"); }
            }
            let mut node = hash_rows(&bo.opened_values[0], &bo.opening_proof.0[0]);
            for (level, &sib) in bo.opening_proof.1.sibling_hashes.iter().enumerate() {
                if (own_all >> level) & 1 != 0 {
                    own_nodes.push((cache_key(batch, 22, level, index).unwrap(), node));
                }
                node = comp.compress(if (index >> level) & 1 == 0 { [node, sib] } else { [sib, node] });
            }
            let target = match cap { Some((_, c)) => c[batch], None => claim.root.as_ref()[0] };
            if node != target { return Err("input opening rejected"); }
        }
        // Single-height (log_height = 22) reduced opening accumulation without BTreeMap/alloc overhead.
        let x = Val::GENERATOR * Val::two_adic_generator(22).exp_u64(p3_util::reverse_bits_len(index, 22) as u64);
        let mut denoms = Vec::new();
        for claim in &self.claims {
            for mat in &claim.matrices {
                for pt in &mat.points {
                    let d = pt.point - x;
                    if d.is_zero() { return Err("input opening rejected"); }
                    denoms.push(d);
                }
            }
        }
        #[inline(never)]
        fn ch_mul(a: Challenge, b: Challenge) -> Challenge { a * b }
        let mut inv_denoms = batch_multiplicative_inverse(&denoms).into_iter();
        let mut alpha_pow = Challenge::ONE;
        let mut ro = Challenge::ZERO;
        for (bo, claim) in p.inputs.iter().zip(&self.claims) {
            for (mat_opening, mat) in bo.opened_values[0].iter().zip(&claim.matrices) {
                for pt in &mat.points {
                    if mat_opening.len() != pt.values.len() { return Err("input opening rejected"); }
                    let mut num = Challenge::ZERO;
                    for (&vz, &vx) in pt.values.iter().zip(mat_opening.iter()) {
                        num += ch_mul(alpha_pow, vz - vx);
                        alpha_pow = ch_mul(alpha_pow, self.alpha);
                    }
                    ro += ch_mul(num, inv_denoms.next().unwrap());
                }
            }
        }
        // Direct FRI fold for fixed schedule [3, 2] (heights 22 -> 19 -> 17), replacing generic
        // `p3_fri::verifier::fold_query` + `TwoAdicFriFolding` (~25 KB of code).
        let mut folded = ro;
        let mut log_h = 22usize;
        let mut groups = [0usize; 2];
        let mut rows = [[Challenge::ZERO; 8]; 2];
        for (r, log_arity) in [3usize, 2].into_iter().enumerate() {
            let arity = 1usize << log_arity;
            if p.fri[r].sibling_values.len() != 1 || p.fri[r].sibling_values[0].len() != arity - 1 {
                return Err("FRI fold rejected");
            }
            let pos = index & (arity - 1);
            let sibs = &p.fri[r].sibling_values[0];
            let mut si = 0usize;
            for j in 0..arity {
                if j == pos { rows[r][j] = folded; } else { rows[r][j] = sibs[si]; si += 1; }
            }
            let log_folded = log_h - log_arity;
            index >>= log_arity;
            groups[r] = index;
            // Subgroup points in bit-reversed order, then Lagrange interpolation at betas[r].
            let s0 = Val::two_adic_generator(log_h).exp_u64(p3_util::reverse_bits_len(index, log_folded) as u64);
            let g = Val::two_adic_generator(log_arity);
            let mut xs = [Val::ZERO; 8];
            let mut cur = s0;
            for j in 0..arity { xs[j] = cur; cur *= g; }
            p3_util::reverse_slice_index_bits(&mut xs[..arity]);
            let beta = self.betas[r];
            let mut exact = None;
            let mut diffs = [Challenge::ZERO; 8];
            for j in 0..arity {
                let d = beta - xs[j];
                if d.is_zero() { exact = Some(rows[r][j]); break; }
                diffs[j] = d;
            }
            folded = if let Some(v) = exact {
                v
            } else {
                let inv_diffs = batch_multiplicative_inverse(&diffs[..arity]);
                let mut prod_all = Challenge::ONE;
                for j in 0..arity { prod_all = ch_mul(prod_all, diffs[j]); }
                let mut acc = Challenge::ZERO;
                for i in 0..arity {
                    let mut wi = Val::ONE;
                    for j in 0..arity { if i != j { wi *= xs[i] - xs[j]; } }
                    acc += ch_mul(rows[r][i] * wi.inverse(), ch_mul(prod_all, inv_diffs[i]));
                }
                acc
            };
            log_h = log_folded;
        }
        let x_fin = Val::two_adic_generator(22).exp_u64(p3_util::reverse_bits_len(index,22) as u64);
        let value = self.final_poly.iter().rev().fold(Challenge::ZERO,|a,&c|a*x_fin+c);
        if value != folded { return Err("final polynomial mismatch"); }
        // Direct SHA-256 Merkle verification for the 2 FRI commit trees (cap height 0, single query),
        // capturing any `own` frontier nodes in the same pass.
        let mut h = 22usize;
        let shifts = [3usize, 5];
        for (r,a) in [3usize,2].into_iter().enumerate() {
            h -= a;
            let step = &p.fri[r];
            let sibs = &step.opening_proof.1.sibling_hashes;
            if self.commits[r].as_ref().len()!=1
                || step.opening_proof.0.len()!=1 || step.opening_proof.0[0].len()!=1
                || sibs.len()!=h-cd {
                return Err("FRI path rejected");
            }
            if step.opening_proof.0[0][0].len()!=SALT_ELEMS {
                return Err("FRI salt length rejected");
            }
            let idx = groups[r];
            if idx >= (1usize<<h) { return Err("FRI path rejected"); }
            let mut node = crate::FieldHash::new(crate::SolSha256).hash_iter(
                rows[r][..(1<<a)].iter()
                    .flat_map(|v|BasedVectorSpace::<Val>::as_basis_coefficients_slice(v).iter().copied())
                    .chain(step.opening_proof.0[0][0].iter().copied())
            );
            let own_mask = own_all >> shifts[r];
            let tree = 3 + r;
            for (level,&sib) in sibs.iter().enumerate() {
                if (own_mask >> level) & 1 != 0 {
                    own_nodes.push((cache_key(tree,h,level,idx).unwrap(), node));
                }
                node = comp.compress(if (idx>>level)&1==0 {[node,sib]} else {[sib,node]});
            }
            let target = match cap { Some((_, c)) => c[tree], None => self.commits[r].as_ref()[0] };
            if node != target { return Err("FRI path rejected"); }
        }
        Ok(own_nodes)
    }
}

/// Rebuild full binary authentication paths, including shared nodes computed from leaves.
/// This is an off-chain expansion; each expanded path is checked again by the on-chain MMCS.
fn full_paths(indices:&[usize], leaves:&[[u8;32]], siblings:&[[u8;32]], height:usize, expected:[u8;32]) -> Result<Vec<Vec<[u8;32]>>, &'static str> {
    let mut nodes = BTreeMap::new();
    for (&i,&leaf) in indices.iter().zip(leaves) {
        if let Some(old) = nodes.insert(i,leaf) { if old != leaf { return Err("duplicate leaf mismatch"); } }
    }
    let mut levels=Vec::new(); let mut cursor=0;
    let compress = crate::Compress::new(crate::SolSha256);
    for _ in 0..height {
        let parents:BTreeSet<usize> = nodes.keys().map(|i| i>>1).collect();
        for &p in &parents {
            for i in [2*p,2*p+1] {
                if !nodes.contains_key(&i) {
                    nodes.insert(i,*siblings.get(cursor).ok_or("short multiproof")?); cursor+=1;
                }
            }
        }
        let next = parents.into_iter().map(|p|(p,compress.compress([nodes[&(2*p)],nodes[&(2*p+1)]]))).collect();
        levels.push(nodes); nodes=next;
    }
    if cursor!=siblings.len() || nodes.get(&0)!=Some(&expected) { return Err("multiproof root mismatch"); }
    indices.iter().map(|&i| {
        let mut j=i; let mut path=Vec::new();
        for level in &levels { path.push(*level.get(&(j^1)).ok_or("missing restored sibling")?); j>>=1; }
        Ok(path)
    }).collect()
}
fn hash_rows(rows:&[Vec<Val>], salts:&[Vec<Val>]) -> [u8;32] {
    crate::FieldHash::new(crate::SolSha256).hash_iter(rows.iter().zip(salts).flat_map(|(r,s)|r.iter().chain(s).copied()))
}

/// Host preparation only. The caller must first accept this proof with the full library verifier.
/// The returned Setup still needs an on-chain setup protocol before it can be trusted on-chain.
pub fn periodic(air:&Air,d:TwoAdicMultiplicativeCoset<Val>,z:Challenge)->Vec<Challenge> {
    use p3_air::BaseAir;
    crate::sparse::evaluate(&air.periodic_columns(),d.size(),z)
}
/// Complete setup computation; periodic callback must read only program-owned verified state.
pub fn capture_with_queries(proof:&Proof,pis:&[Val],num_queries:usize,periodic_eval:impl Fn(&Air,TwoAdicMultiplicativeCoset<Val>,Challenge)->Vec<Challenge>)->Result<Setup,&'static str> {
    capture_with_air_queries(&air(),proof,pis,num_queries,periodic_eval)
}
pub fn capture(proof:&Proof,pis:&[Val],periodic_eval:impl Fn(&Air,TwoAdicMultiplicativeCoset<Val>,Challenge)->Vec<Challenge>)->Result<Setup,&'static str> {
    capture_with_air_queries(&air(),proof,pis,NUM_QUERIES,periodic_eval)
}
pub fn capture_with_air(air:&Air,proof:&Proof,pis:&[Val],periodic_eval:impl Fn(&Air,TwoAdicMultiplicativeCoset<Val>,Challenge)->Vec<Challenge>)->Result<Setup,&'static str> {
    capture_with_air_queries(air,proof,pis,NUM_QUERIES,periodic_eval)
}
pub fn capture_with_air_queries(air:&Air,proof:&Proof,pis:&[Val],num_queries:usize,periodic_eval:impl Fn(&Air,TwoAdicMultiplicativeCoset<Val>,Challenge)->Vec<Challenge>)->Result<Setup,&'static str> {
    capture_with_air_queries_for(air,proof,pis,num_queries,&crate::POOL_PROGRAM_ID,crate::CLUSTER_GENESIS_HASH,periodic_eval)
}
pub fn capture_with_air_queries_for(air:&Air,proof:&Proof,pis:&[Val],num_queries:usize,program_id:&[u8;32],cluster_genesis:&[u8],periodic_eval:impl Fn(&Air,TwoAdicMultiplicativeCoset<Val>,Challenge)->Vec<Challenge>)->Result<Setup,&'static str> {
    let cfg=try_verifier_config_with_domain(3,7,num_queries,program_id,cluster_genesis)?; let mut captured=None;
    let mut hook = |claims:Claims, challenger:&mut Challenger| {
        captured=Some(sample_transcript(proof,claims,challenger,num_queries)?);Ok(())
    };
    p3_uni_stark::prepare_deferred_openings(&cfg,air,proof,pis,LOG_QUOTIENT_CHUNKS,periodic_eval,&mut hook).map_err(|_|"setup rejected")?;
    captured.ok_or("no setup")
}
pub(crate) fn sample_transcript(proof:&Proof,mut claims:Claims,challenger:&mut Challenger,num_queries:usize)->Result<Setup,p3_uni_stark::VerificationError<p3_uni_stark::PcsError<VerifierConfig>>> {
    let params=fri_params_with_queries(CM::new(mmcs()),3,7,num_queries);
        let bad = || p3_uni_stark::VerificationError::from(InvalidProofShapeError::OpenedValuesDimensionMismatch);
        extend_hidden(proof,&mut claims)?;
        let fri=&proof.opening_proof.1;
        let mut pcs=PcsVerifierTranscript::<Challenger,Val,Challenge>::new(challenger,PcsShape::from_claims(&params,&claims));
        pcs.claimed_openings(&claims).map_err(|_|bad())?;
        let alpha=pcs.batch_phase(Some(fri.batch_pow_witness)).map_err(|_|bad())?;
        let sampled: Result<_,p3_uni_stark::VerificationError<p3_uni_stark::PcsError<VerifierConfig>>>=pcs.delegate(|ch| {
            let mut fs=VerifierTranscript::<Challenger,Val,Challenge>::new(ch,FriShape::new(&params,&[22],22));
            let betas=fs.commit_rounds(&fri.commit_phase_commits,&fri.commit_pow_witnesses).map_err(|_|bad())?;
            let indices=fs.query_phase(&fri.final_poly,Some(fri.query_pow_witness)).map_err(|_|bad())?;
            fs.finish(); Ok((betas,indices))
        });
        pcs.finish(); let (betas,indices)=sampled?;
        Ok(Setup {version:1,claims:claims_owned(&claims),alpha,betas,indices,commits:fri.commit_phase_commits.clone(),final_poly:fri.final_poly.clone()})
}
fn extend_hidden(proof:&Proof,claims:&mut Claims)->Result<(),p3_uni_stark::VerificationError<p3_uni_stark::PcsError<VerifierConfig>>> {
        let bad = || p3_uni_stark::VerificationError::from(InvalidProofShapeError::OpenedValuesDimensionMismatch);
        if claims.len()!=proof.opening_proof.0.len() {return Err(bad());}
        for (c,hidden) in claims.iter_mut().zip(&proof.opening_proof.0) {
            if c.matrices.len()!=hidden.len() {return Err(bad());}
            for (m,hidden) in c.matrices.iter_mut().zip(hidden) {
                if m.points.len()!=hidden.len() {return Err(bad());}
                for (p,hidden) in m.points.iter_mut().zip(hidden) {
                    if hidden.len()!=EXT_DEGREE {return Err(bad());}
                    p.values.extend(hidden);
                }
            }
        }
    Ok(())
}
pub(crate) const PCS_SEED: [u32; 91] = [
    269, 3371009, 7497261, 7351657, 29539, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    8757258, 10687978, 14210637, 6232619, 13077955, 12191509, 10897187, 12327336, 10582825,
    2849437, 14302520, 0, 168, 2048, 0, 0, 3, 2048, 0, 0, 1, 2048, 0, 0, 1, 2048, 0, 0, 1, 2048,
    0, 0, 2, 2048, 0, 0, 8, 2048, 0, 0, 1, 2048, 0, 0, 1, 2048, 0, 0, 1, 2048, 0, 0, 1, 2048, 0,
    0, 1, 2048, 0, 0, 1, 2048, 0, 0, 1, 2048, 0, 0, 32769,
];
pub(crate) const FRI_SEED_28: [u32; 51] = [
    149, 3371009, 7497261, 105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    6631942, 7476168, 15251813, 10970579, 10449430, 4376011, 1796230, 10557319, 10387821,
    8418047, 8432488, 0, 48, 2048, 0, 0, 10, 2048, 0, 0, 3, 2048, 0, 0, 3, 2048, 0, 0, 32770,
];
pub(crate) const FRI_SEED_42: [u32; 51] = [
    149, 3371009, 7497261, 105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    13520390, 3307298, 3048224, 6629591, 3675064, 6501760, 4775174, 14863349, 373322,
    15465782, 16375694, 0, 48, 2048, 0, 0, 10, 2048, 0, 0, 3, 2048, 0, 0, 3, 2048, 0, 0, 32770,
];
#[inline(never)]
pub(crate) fn observe_seed(ch: &mut crate::checkpoint::Saved, seed: &[u32]) {
    use p3_challenger::CanObserve;
    for &x in seed { ch.observe(Val::new(x)); }
}
pub(crate) fn sample_first(proof:&Proof,mut claims:Vec<Claim>,ch:&mut crate::checkpoint::Saved)->Result<(Vec<Claim>,Challenge,crate::checkpoint::Saved),&'static str> {
    use p3_challenger::{CanObserve, CanSample};
    // Extend hidden openings directly on Vec<Claim> (same checks as extend_hidden).
    if claims.len()!=3 || proof.opening_proof.0.len()!=3 {return Err("setup transcript");}
    for (c,hidden) in claims.iter_mut().zip(&proof.opening_proof.0) {
        if c.matrices.len()!=hidden.len() {return Err("setup transcript");}
        for (m,hidden) in c.matrices.iter_mut().zip(hidden) {
            if m.points.len()!=hidden.len() {return Err("setup transcript");}
            for (p,hidden) in m.points.iter_mut().zip(hidden) {
                if hidden.len()!=EXT_DEGREE {return Err("setup transcript");}
                p.values.extend(hidden);
            }
        }
    }
    observe_seed(ch, &PCS_SEED);
    for c in &claims {
        for m in &c.matrices {
            for p in &m.points {
                for v in &p.values {
                    ch.observe_slice(BasedVectorSpace::<Val>::as_basis_coefficients_slice(v));
                }
            }
        }
    }
    let alpha: Challenge = ch.sample();
    let saved = ch.clone();
    Ok((claims, alpha, saved))
}
pub(crate) fn sample_second(proof:&Proof,claims:Vec<Claim>,alpha:Challenge,ch:&mut crate::checkpoint::Saved,num_queries:usize)->Result<Setup,&'static str> {
    use p3_challenger::{CanObserve, CanSample, CanSampleBits};
    let fri_seed = match num_queries {
        28 => &FRI_SEED_28,
        42 => &FRI_SEED_42,
        _ => return Err("setup transcript"),
    };
    let fri = &proof.opening_proof.1;
    if fri.commit_phase_commits.len()!=2 || fri.commit_pow_witnesses.len()!=2 || fri.final_poly.len()!=128 {
        return Err("setup transcript");
    }
    observe_seed(ch, fri_seed);
    let mut betas = Vec::with_capacity(2);
    for commit in &fri.commit_phase_commits {
        ch.observe(commit.clone());
        betas.push(ch.sample());
    }
    for v in &fri.final_poly {
        ch.observe_slice(BasedVectorSpace::<Val>::as_basis_coefficients_slice(v));
    }
    let mut indices = Vec::with_capacity(num_queries);
    for _ in 0..num_queries {
        indices.push(ch.sample_bits(22));
    }
    Ok(Setup {version:1,claims,alpha,betas,indices,commits:fri.commit_phase_commits.clone(),final_poly:fri.final_poly.clone()})
}
/// Off-chain expansion of fully host-verified proofs into query packets.
pub fn prepare(proof:&Proof,pis:&[Val])->Result<(Setup,Vec<Query>),&'static str> {
    prepare_with_queries(proof,pis,NUM_QUERIES)
}
pub fn prepare_with_queries(proof:&Proof,pis:&[Val],num_queries:usize)->Result<(Setup,Vec<Query>),&'static str> {
    prepare_with_queries_for(proof,pis,num_queries,&crate::POOL_PROGRAM_ID,crate::CLUSTER_GENESIS_HASH)
}
pub fn prepare_with_queries_for(proof:&Proof,pis:&[Val],num_queries:usize,program_id:&[u8;32],cluster_genesis:&[u8])->Result<(Setup,Vec<Query>),&'static str> {
    let setup=capture_with_air_queries_for(&air(),proof,pis,num_queries,program_id,cluster_genesis,periodic)?;
    let params=fri_params_with_queries(CM::new(mmcs()),3,7,num_queries);
    let fri=&proof.opening_proof.1;
    let claims=setup.claims();
    let reduced=p3_fri::verifier::open_inputs(&params,22,&setup.indices,&fri.input_openings,setup.alpha,&mmcs(),&claims).map_err(|_|"input rejected")?;
    let folding:TwoAdicFriFoldingForMmcs<Val,VM>=TwoAdicFriFolding(PhantomData);
    let mut groups=vec![vec![];2]; let mut rows=vec![vec![];2];
    for q in 0..num_queries {
        let mut index=setup.indices[q];
        let _ = p3_fri::verifier::fold_query::<_,Val,Challenge,CM>(&folding,q,&mut index,&setup.betas,&[3,2],&fri.commit_phase_openings,reduced[q].clone(),22,17,&mut groups,&mut rows).map_err(|_|"fold rejected")?;
    }
    let mut input_paths=Vec::new();
    for (r,b) in fri.input_openings.iter().enumerate() {
        let leaves:Vec<_>=b.opened_values.iter().zip(&b.opening_proof.0).map(|(r,s)|hash_rows(r,s)).collect();
        input_paths.push(full_paths(&setup.indices,&leaves,&b.opening_proof.1.sibling_hashes,22,claims[r].commitment.as_ref()[0])?);
    }
    let mut cp_paths=Vec::new(); let mut h=22;
    for (r,a) in [3usize,2].into_iter().enumerate() {
        h-=a;
        let leaves:Vec<_>=rows[r].iter().zip(&fri.commit_phase_openings[r].opening_proof.0).map(|(r,s)| {
            let values:Vec<Vec<Val>>=r.iter().map(|row|row.iter().flat_map(|v|v.as_basis_coefficients_slice().iter().copied()).collect()).collect();
            hash_rows(&values,s)
        }).collect();
        cp_paths.push(full_paths(&groups[r],&leaves,&fri.commit_phase_openings[r].opening_proof.1.sibling_hashes,h,setup.commits[r].as_ref()[0])?);
    }
    let mut queries=Vec::new();
    for q in 0..num_queries {
        let inputs=fri.input_openings.iter().enumerate().map(|(r,b)| {
            let mut paths=b.opening_proof.1.clone(); paths.sibling_hashes=input_paths[r][q].clone();
            BatchMultiOpening {opened_values:vec![b.opened_values[q].clone()],opening_proof:(vec![b.opening_proof.0[q].clone()],paths)}
        }).collect();
        let cp=fri.commit_phase_openings.iter().enumerate().map(|(r,b)| {
            let mut paths=b.opening_proof.1.clone(); paths.sibling_hashes=cp_paths[r][q].clone();
            CommitPhaseMultiStep {sibling_values:vec![b.sibling_values[q].clone()],opening_proof:(vec![b.opening_proof.0[q].clone()],paths)}
        }).collect();
        let query=Query {inputs,fri:cp}; setup.verify_query(q,&query)?; queries.push(query);
    }
    Ok((setup,queries))
}

/// Idempotent receipt: failed verification cannot advance progress; conflicting resend errors.
pub fn accept_once(receipt:&mut [u8;32],payload:&[u8],verify:impl FnOnce()->Result<(),&'static str>)->Result<(),&'static str> {
    let digest=crate::SolSha256.hash_iter_slices([payload]);
    if receipt.iter().any(|&b|b!=0) {
        return if *receipt==digest {Ok(())} else {Err("conflicting resend")};
    }
    verify()?;
    *receipt=digest;
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn receipt_atomic_resend_and_conflict() {
        let mut receipt=[0;32];
        assert!(accept_once(&mut receipt,b"a",||Err("invalid proof")).is_err());
        assert_eq!(receipt,[0;32]);
        accept_once(&mut receipt,b"a",||Ok(())).unwrap();
        let old=receipt;
        accept_once(&mut receipt,b"a",||panic!("resend reverified")).unwrap();
        assert_eq!(receipt,old);
        assert!(accept_once(&mut receipt,b"b",||Ok(())).is_err());
        assert_eq!(receipt,old);
    }
    #[test]
    fn partial_setup_cannot_be_spend_authorization() {
        let state=Setup {version:0,claims:vec![],alpha:Challenge::ZERO,betas:vec![],indices:vec![],commits:vec![],final_poly:vec![]};
        let query=Query {inputs:vec![],fri:vec![]};
        assert_eq!(state.verify_query(0,&query),Err("invalid setup shape"));
    }
    /// F-1: `sort_positions` (no compiler abort) orders exactly as `sort_unstable` did, for every shape seal_cap sees.
    #[test]
    fn sort_positions_matches_sort_unstable() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed };
        let mut cases: alloc::vec::Vec<alloc::vec::Vec<usize>> = alloc::vec![alloc::vec![], alloc::vec![5], alloc::vec![2, 1], (0..42).rev().collect(), (0..42).collect(), alloc::vec![7; 42]];
        for n in [28usize, 42] {
            for m in [4u64, 64, 1 << 20] {
                for _ in 0..200 { cases.push((0..n).map(|_| (next() % m) as usize).collect()); }
            }
        }
        for c in cases {
            let (mut a, mut b) = (c.clone(), c.clone());
            sort_positions(&mut a);
            b.sort_unstable();
            assert_eq!(a, b, "{c:?}");
        }
    }
}

#[cfg(test)]
mod fixture_tests {
    extern crate std;
    use super::*;
    fn fixture()->(Setup,Query) {
        let root=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../out/round2/stream");
        {
            let bytes=std::fs::read(root.join("stream-setup.bin")).unwrap();
            let setup=postcard::from_bytes(crate::wire::decode(&bytes,SETUP_FRAME_BYTES).unwrap()).unwrap();
            (setup,postcard_fixture(&root.join("query-00.bin")))
        }
    }
    fn postcard_fixture<T:serde::de::DeserializeOwned>(path:&std::path::Path)->T {
        postcard::from_bytes(&std::fs::read(path).unwrap()).unwrap()
    }
    #[test]
    fn genuine_query_and_all_authentication_controls() {
        let (mut setup,mut query)=fixture();
        setup.verify_query(0,&query).unwrap();
        query.inputs[0].opened_values[0][0][0]+=Val::ONE;
        assert!(setup.verify_query(0,&query).is_err());
        query.inputs[0].opened_values[0][0][0]-=Val::ONE;
        query.inputs[0].opening_proof.1.sibling_hashes[0][0]^=1;
        assert!(setup.verify_query(0,&query).is_err());
        query.inputs[0].opening_proof.1.sibling_hashes[0][0]^=1;
        query.fri[0].sibling_values[0][0]+=Challenge::ONE;
        assert!(setup.verify_query(0,&query).is_err());
        query.fri[0].sibling_values[0][0]-=Challenge::ONE;
        query.fri[0].opening_proof.1.sibling_hashes[0][0]^=1;
        assert_eq!(setup.verify_query(0,&query),Err("FRI path rejected"));
        query.fri[0].opening_proof.1.sibling_hashes[0][0]^=1;
        setup.final_poly[0]+=Challenge::ONE;
        assert_eq!(setup.verify_query(0,&query),Err("final polynomial mismatch"));
        setup.final_poly[0]-=Challenge::ONE;
        query.inputs[0].opening_proof.0[0][0].push(Val::ZERO);
        assert_eq!(setup.verify_query(0,&query),Err("input salt length rejected"));
        query.inputs[0].opening_proof.0[0][0].pop();
        query.fri[0].opening_proof.0[0][0].pop();
        assert_eq!(setup.verify_query(0,&query),Err("FRI salt length rejected"));
        query.fri[0].opening_proof.0[0][0].push(Val::ZERO);
        let other=(1..28).find(|&i|setup.indices[i]!=setup.indices[0]).unwrap();
        assert!(setup.verify_query(other,&query).is_err());
    }
    #[test]
    fn maximum_setup_and_query_wire_sizes() {
        let (mut setup,query)=fixture();
        setup.indices.fill((1<<22)-1);
        let maximum=postcard::to_allocvec(&setup).unwrap();
        assert_eq!(maximum.len(),12774);
        assert!(crate::wire::encode(&maximum,SETUP_FRAME_BYTES).is_ok());
        assert_eq!(postcard::to_allocvec(&query).unwrap().len(),4893);
    }
    #[test]
    fn setup_and_round_shape_controls() {
        let (mut setup,mut query)=fixture();
        setup.version=0;
        assert_eq!(setup.verify_query(0,&query),Err("invalid setup shape"));
        setup.version=1;
        assert_eq!(setup.verify_query(28,&query),Err("invalid setup shape"));
        setup.claims[0].matrices[0].log_height=11;
        assert_eq!(setup.verify_query(0,&query),Err("invalid setup domains"));
        setup.claims[0].matrices[0].log_height=12;
        query.fri.clear();
        assert_eq!(setup.verify_query(0,&query),Err("invalid FRI round count"));
    }
    #[test]
    fn path_restoration_rejects_mismatch_and_duplicates() {
        let a=[1;32];let b=[2;32];
        let root=crate::Compress::new(crate::SolSha256).compress([a,b]);
        assert_eq!(full_paths(&[0],&[a],&[b],1,root).unwrap(),vec![vec![b]]);
        assert_eq!(full_paths(&[0],&[a],&[b],1,[0;32]),Err("multiproof root mismatch"));
        assert_eq!(full_paths(&[0,0],&[a,b],&[b],1,root),Err("duplicate leaf mismatch"));
        assert_eq!(full_paths(&[0],&[a],&[],1,root),Err("short multiproof"));
        assert_eq!(full_paths(&[0],&[a],&[b,b],1,root),Err("multiproof root mismatch"));
    }
}

#[cfg(test)]
mod hidden_shape_tests {
    extern crate std;
    use super::*;
    #[test]
    fn hidden_opening_shape_rejected_before_capture() {
        let bytes=std::fs::read(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../out/round2/stream/proof.postcard")).unwrap();
        for depth in 0..4 {
            let mut p:Proof=postcard::from_bytes(&bytes).unwrap();
            match depth {
                0=>p.opening_proof.0.clear(),
                1=>p.opening_proof.0[0].clear(),
                2=>p.opening_proof.0[0][0].clear(),
                _=>p.opening_proof.0[0][0][0].clear(),
            }
            let pv_bytes=std::fs::read(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../out/round2/stream/public.bin")).unwrap();
            let pis:Vec<Val>=pv_bytes.chunks_exact(8).map(|b|Val::from_u64(u64::from_le_bytes(b.try_into().unwrap()))).collect();
            assert!(matches!(prepare(&p,&pis),Err("setup rejected")));
        }
    }
}

// Only retain authenticated nodes that a later query will need. At each root depth,
// <=min(remaining_queries, 2*processed_queries, 2^depth) nodes can be live.
// For h=[22,22,22,19,17]: q=28 -> max 1626 (< 2048 slots); q=42 -> max 2446 (< 3072 slots).
pub const CACHE_BYTES: usize = CACHE_BYTES_T128;
pub struct Frontier<'a> { header:&'a mut [u8], bytes: &'a mut [u8], slots: usize }
impl<'a> Frontier<'a> {
    pub fn new(bytes:&'a mut [u8])->Result<Self,&'static str> {
        let slots = match bytes.len() {
            CACHE_BYTES_T128 => CACHE_SLOTS_T128,
            CACHE_BYTES_T192 => CACHE_SLOTS_T192,
            _ => return Err("invalid cache size"),
        };
        let (header,bytes)=bytes.split_at_mut(8);
        Ok(Self {header,bytes,slots})
    }
    pub fn slots(&self)->usize {self.slots}
    #[inline(always)]
    fn home(key:u32,slots:usize)->usize {
        let mut hash=key^(key>>16);
        hash=hash.wrapping_mul(0x7feb352d);hash^=hash>>15;
        hash=hash.wrapping_mul(0x846ca68b);hash^=hash>>16;
        if slots==CACHE_SLOTS_T128 {(hash as usize)&2047} else {((hash as u64 * slots as u64)>>32) as usize}
    }
    #[inline(always)]
    fn next_slot(&self,slot:usize)->usize {let n=slot+1; if n==self.slots {0} else {n}}
    #[inline(always)]
    fn dist(&self,from:usize,to:usize)->usize {if to>=from {to-from} else {to+self.slots-from}}
    fn key(&self,slot:usize)->u32 {u32::from_le_bytes(self.bytes[slot*36..slot*36+4].try_into().unwrap())}
    fn slot(&self,key:u32)->usize {
        let mut slot=Self::home(key,self.slots);
        for _ in 0..self.slots {
            let k=self.key(slot);
            if k==0 || k==key {return slot;}
            slot=self.next_slot(slot);
        }
        panic!("frontier capacity exceeded")
    }
    fn get(&self,key:u32)->Option<[u8;32]> {
        let p=self.slot(key)*36;
        (self.bytes[p..p+4]==key.to_le_bytes()).then(||self.bytes[p+4..p+36].try_into().unwrap())
    }
    fn put(&mut self,key:u32,node:[u8;32]) {
        let p=self.slot(key)*36;
        // A previously authenticated value is immutable.
        if self.bytes[p..p+4]==key.to_le_bytes() {return;}
        self.bytes[p..p+4].copy_from_slice(&key.to_le_bytes());
        self.bytes[p+4..p+36].copy_from_slice(&node);
    }
    fn remove(&mut self,key:u32) {
        let mut hole=self.slot(key);
        if self.key(hole)!=key {return;}
        let mut scan=self.next_slot(hole);
        // Back-shift deletion preserves probe chains without accumulating tombstones.
        while self.key(scan)!=0 {
            let home=Self::home(self.key(scan),self.slots);
            if self.dist(home,scan)>=self.dist(hole,scan) {
                self.bytes.copy_within(scan*36..scan*36+36,hole*36);hole=scan;
            }
            scan=self.next_slot(scan);
        }
        self.bytes[hole*36..hole*36+36].fill(0);
    }
}
fn cache_key(tree:usize,height:usize,level:usize,index:usize)->Option<u32> {
    Some(((tree as u32+1)<<24) | ((1usize<<(height-level))+(index>>level)) as u32)
}
impl Query {
    fn paths_mut(&mut self)->impl Iterator<Item=&mut Vec<[u8;32]>> {
        self.inputs.iter_mut().map(|p|&mut p.opening_proof.1.sibling_hashes)
            .chain(self.fri.iter_mut().map(|p|&mut p.opening_proof.1.sibling_hashes))
    }
}
impl Setup {
    /// Canonical wire form omits every sibling already authenticated in this session.
    pub fn prune_query(&self,q:usize,p:&Query,cache:&Frontier<'_>)->Query {
        let mut out=p.clone();
        for (tree,path) in out.paths_mut().enumerate() {
            let h=[22,22,22,19,17][tree];let index=self.indices[q]>>[0,0,0,3,5][tree];
            *path=path.iter().enumerate().filter_map(|(level,&node)| {
                let known=cache_key(tree,h,level,index^(1<<level)).and_then(|k|cache.get(k));
                if known.is_some() {None} else {Some(node)}
            }).collect();
        }
        out
    }
    pub fn verify_cached(&self,q:usize,p:Query,cache:&mut Frontier<'_>)->Result<(),&'static str> {
        self.verify_cached_for(q,self.indices.len(),p,cache)
    }
    pub fn verify_cached_for(&self,q:usize,expected_queries:usize,p:Query,cache:&mut Frontier<'_>)->Result<(),&'static str> {
        let expected_slots = match expected_queries {
            28 => CACHE_SLOTS_T128,
            42 => CACHE_SLOTS_T192,
            _ => return Err("invalid cached query shape"),
        };
        if q>=expected_queries || self.indices.len()!=expected_queries || cache.slots!=expected_slots || p.inputs.len()!=3 || p.fri.len()!=2 {return Err("invalid cached query shape");}
        if cache.header[0] as usize!=q {return Err("cached query order");}
        cache_phase("cache: restore");
        // Minimum highest-differing bit against any prior query: below this level, no prior
        // query could have inserted either our own node or our sibling into the frontier.
        let mut prev_min=22usize;
        for &prev in &self.indices[..q] {
            let diff=self.indices[q]^prev;
            if diff==0 {prev_min=0; break;}
            let k=usize::BITS as usize-1-diff.leading_zeros() as usize;
            prev_min=prev_min.min(k);
        }
        let mut full=p;
        let mut restored_mask=[0u32;5];
        for (tree,path) in full.paths_mut().enumerate() {
            let h=[22,22,22,19,17][tree];let shift=[0,0,0,3,5][tree];let index=self.indices[q]>>shift;
            let pmin=prev_min.saturating_sub(shift);
            let mut wire=path.iter();let mut restored=Vec::with_capacity(h);
            for level in 0..h {
                let hit = if level>=pmin {
                    cache_key(tree,h,level,index^(1<<level)).and_then(|k|cache.get(k))
                } else {None};
                restored.push(match hit {
                    Some(node)=>{restored_mask[tree]|=1<<level; node},
                    None=>*wire.next().ok_or("short cached path")?,
                });
            }
            if wire.next().is_some() {return Err("noncanonical cached path");}
            *path=restored;
        }
        // Highest differing bits identify the exact future uses of both children.
        let mut own=0u32;let mut sibling_from=22usize;
        for &future in &self.indices[q+1..] {
            let diff=self.indices[q]^future;
            if diff==0 {sibling_from=0;} else {
                let k=usize::BITS as usize-1-diff.leading_zeros() as usize;
                own|=1<<k;sibling_from=sibling_from.min(k+1);
            }
        }
        cache_phase("cache: verify");
        let own_nodes=self.verify_query_inner(q,&full,own,None)?;
        cache_phase("cache: store");
        // Expire consumed nodes first, so even transient occupancy respects the live bound.
        if q>0 {
            for (tree,path) in full.paths_mut().enumerate() {
                let h=[22,22,22,19,17][tree];let shift=[0,0,0,3,5][tree];let index=self.indices[q]>>shift;
                let own_mask=own>>shift;let sib_min=sibling_from.saturating_sub(shift);
                let pmin=prev_min.saturating_sub(shift);
                for level in pmin..path.len() {
                    if level<sib_min && (restored_mask[tree]>>level)&1!=0 {cache.remove(cache_key(tree,h,level,index^(1<<level)).unwrap());}
                    if own_mask>>level&1==0 {cache.remove(cache_key(tree,h,level,index).unwrap());}
                }
            }
        }
        for (k, node) in own_nodes {
            cache.put(k, node);
        }
        for (tree,path) in full.paths_mut().enumerate() {
            let h=[22,22,22,19,17][tree];let shift=[0,0,0,3,5][tree];let index=self.indices[q]>>shift;
            let sib_min=sibling_from.saturating_sub(shift);
            for (level,&sibling) in path.iter().enumerate() {
                if level>=sib_min && (restored_mask[tree]>>level)&1==0 {
                    cache.put(cache_key(tree,h,level,index^(1<<level)).unwrap(),sibling);
                }
            }
        }
        cache.header[0]=(q+1) as u8;
        cache_phase("cache: done");
        Ok(())
    }
}
fn cache_phase(label:&str) {
    #[cfg(all(target_os="solana",feature="cache-profile"))]
    unsafe {
        solana_define_syscall::definitions::sol_log_(label.as_ptr(),label.len() as u64);
        solana_define_syscall::definitions::sol_log_compute_units_();
    }
    let _=label;
}


// ---------------------------------------------------------------- Freeze 2 P1b: Merkle caps in the session (from feas-nocache 83c22e3)
/// Depth below each root at which a session stores authenticated nodes. Every query path then carries
/// `h - CAP_DEPTH` siblings (5 * 7 * 32 = 1,120 bytes fewer), so one capped query fits one 4,096-byte v1 transaction.
pub const CAP_DEPTH: usize = 7;
const CAP_HEIGHTS: [usize; 5] = [22, 22, 22, 19, 17];
const CAP_SHIFTS: [usize; 5] = [0, 0, 0, 3, 5];
/// Ascending sort of the (at most 42) cap positions, the same order `sort_unstable` gives. core's `sort_unstable`
/// links two compiler aborts (`llvm.trap` -> sBPFv3 `call -1`) that the agave >= 4.4 CLI pre-flight refuses
/// (LocalVerifier, sbpf 0.24 verifier.rs:461; SIMD-0433 report F-1). This insertion sort has no abort path.
fn sort_positions(v: &mut [usize]) {
    for i in 1..v.len() {
        let x = v[i];
        let mut j = i;
        while j > 0 && v[j - 1] > x {
            v[j] = v[j - 1];
            j -= 1;
        }
        v[j] = x;
    }
}
impl Setup {
    fn cap_root(&self, tree: usize) -> Result<[u8;32], &'static str> {
        let r = if tree < 3 { self.claims.get(tree).map(|c| c.root.as_ref()) } else { self.commits.get(tree - 3).map(|c| c.as_ref()) };
        match r { Some(r) if r.len() == 1 => Ok(r[0]), _ => Err("cap root shape") }
    }
    /// Depth-`depth` ancestor position of every query in `tree` (query order).
    fn cap_positions(&self, tree: usize, depth: usize) -> Result<Vec<usize>, &'static str> {
        let nq = self.indices.len();
        if self.version != 1 || !(nq == 28 || nq == 42) || tree >= 5 || depth != CAP_DEPTH || self.claims.len() != 3 || self.commits.len() != 2 {
            return Err("invalid cap shape");
        }
        let h = CAP_HEIGHTS[tree];
        self.indices.iter().map(|&i| if i >= (1usize << 22) { Err("cap index") } else { Ok((i >> CAP_SHIFTS[tree]) >> (h - depth)) }).collect()
    }
    /// Authenticate one tree's depth-`depth` nodes against its root. `wire` = the distinct ancestor nodes in ascending
    /// position order, then the multi-proof siblings in canonical order (level by level, ascending, only where the
    /// sibling is not itself known). Exact consumption is required. Returns the authenticated node for every query.
    pub fn seal_cap(&self, tree: usize, depth: usize, wire: &[[u8;32]]) -> Result<Vec<[u8;32]>, &'static str> {
        let pos = self.cap_positions(tree, depth)?;
        let mut distinct = pos.clone(); sort_positions(&mut distinct); distinct.dedup();
        if wire.len() < distinct.len() { return Err("short cap proof"); }
        let comp = crate::Compress::new(crate::SolSha256);
        let mut layer: Vec<(usize, [u8;32])> = distinct.iter().copied().zip(wire.iter().copied()).collect();
        let mut sib = wire[distinct.len()..].iter();
        for _ in 0..depth {
            let mut next = Vec::with_capacity(layer.len());
            let mut i = 0;
            while i < layer.len() {
                let (p, n) = layer[i];
                let pair = if p & 1 == 0 {
                    if i + 1 < layer.len() && layer[i + 1].0 == p ^ 1 { i += 1; [n, layer[i].1] } else { [n, *sib.next().ok_or("short cap proof")?] }
                } else { [*sib.next().ok_or("short cap proof")?, n] };
                next.push((p >> 1, comp.compress(pair)));
                i += 1;
            }
            layer = next;
        }
        if sib.next().is_some() { return Err("noncanonical cap proof"); }
        if layer.len() != 1 || layer[0].0 != 0 || layer[0].1 != self.cap_root(tree)? { return Err("cap root mismatch"); }
        Ok(pos.iter().map(|p| wire[distinct.binary_search(p).unwrap()]).collect())
    }
    /// Host-side: the `seal_cap` wire for `tree`, built from full (unpruned) queries.
    pub fn cap_proof(&self, tree: usize, depth: usize, full: &[Query]) -> Result<Vec<[u8;32]>, &'static str> {
        let pos = self.cap_positions(tree, depth)?;
        if full.len() != pos.len() { return Err("cap query count"); }
        let h = CAP_HEIGHTS[tree];
        let mut nodes = Vec::with_capacity(pos.len());
        for (q, p) in full.iter().enumerate() {
            let own = self.verify_query_inner(q, p, 1u32 << (22 - depth), None)?;
            let key = cache_key(tree, h, h - depth, (self.indices[q] >> CAP_SHIFTS[tree])).ok_or("cap key")?;
            nodes.push((pos[q], own.iter().find(|(k, _)| *k == key).ok_or("cap node")?.1));
        }
        let path = |q: usize| -> &Vec<[u8;32]> { if tree < 3 { &full[q].inputs[tree].opening_proof.1.sibling_hashes } else { &full[q].fri[tree - 3].opening_proof.1.sibling_hashes } };
        nodes.sort_unstable_by_key(|x| x.0); nodes.dedup_by_key(|x| x.0);
        let mut wire: Vec<[u8;32]> = nodes.iter().map(|x| x.1).collect();
        // Walk the same canonical schedule; take each needed sibling from any query below it.
        let mut layer: Vec<usize> = nodes.iter().map(|x| x.0).collect();
        for k in 0..depth {
            let level = h - depth + k;
            let mut next = Vec::new(); let mut i = 0;
            while i < layer.len() {
                let p = layer[i];
                let paired = p & 1 == 0 && i + 1 < layer.len() && layer[i + 1] == p ^ 1;
                if paired { i += 1; } else {
                    let q = pos.iter().position(|&qp| (qp >> k) == p).ok_or("cap sibling owner")?;
                    wire.push(path(q)[level]);
                }
                next.push(p >> 1); i += 1;
            }
            layer = next;
        }
        Ok(wire)
    }
    /// Host-side: a full query with each path cut to the `h - depth` siblings below the cap.
    pub fn bottom_query(&self, depth: usize, full: &Query) -> Query {
        let mut out = full.clone();
        for (tree, path) in out.paths_mut().enumerate() { path.truncate(CAP_HEIGHTS[tree] - depth); }
        out
    }
}

#[cfg(test)]
mod cache_tests {
    extern crate std;
    use super::*;
    #[test]
    fn cached_fixture_and_controls() {
        let dir=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../out/round2/stream");
        let bytes=std::fs::read(dir.join("stream-setup.bin")).unwrap();
        let setup:Setup=postcard::from_bytes(crate::wire::decode(&bytes,SETUP_FRAME_BYTES).unwrap()).unwrap();
        let mut bytes=vec![0;CACHE_BYTES];
        let mut cache=Frontier::new(&mut bytes).unwrap();let mut total=SETUP_FRAME_BYTES;
        let second:Query=postcard::from_bytes(&std::fs::read(dir.join("query-01.bin")).unwrap()).unwrap();
        assert_eq!(setup.verify_cached(1,second,&mut cache),Err("cached query order"),"cached order guard missing");
        for q in 0..NUM_QUERIES {
            let bytes=std::fs::read(dir.join(alloc::format!("query-{q:02}.bin"))).unwrap();
            let full:Query=postcard::from_bytes(&bytes).unwrap();
            let p=setup.prune_query(q,&full,&cache);
            let len=postcard::to_allocvec(&p).unwrap().len();total+=len;
            let before=cache.bytes.to_vec();let before_header=cache.header.to_vec();
            let mut bad=p.clone();bad.inputs[0].opened_values[0][0][0]+=Val::ONE;
            assert!(setup.verify_cached(q,bad,&mut cache).is_err(),"cached authentication bypass");
            assert_eq!(before,cache.bytes,"failed cached query changed frontier");
            assert_eq!(before_header,cache.header,"failed cached query advanced order");
            if q>0 {
                assert_eq!(setup.verify_cached(q,full.clone(),&mut cache),Err("noncanonical cached path"),"cached canonical guard missing");
                let mut short=p.clone();short.inputs[0].opening_proof.1.sibling_hashes.pop();
                assert_eq!(setup.verify_cached(q,short,&mut cache),Err("short cached path"));
            }
            setup.verify_cached(q,p,&mut cache).unwrap();
            std::println!("CACHE query {q} {len} bytes");
        }
        assert!(cache.bytes.iter().all(|&b|b==0),"cache retained nodes after last use");
        std::println!("CACHE streamed total {total}");
        assert!(total<=131072,"shared frontier still exceeds K1");
    }
    #[test]
    fn all_levels_shared_once() {
        let dir=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../out/round2/stream");
        let bytes=std::fs::read(dir.join("stream-setup.bin")).unwrap();
        let mut setup:Setup=postcard::from_bytes(crate::wire::decode(&bytes,SETUP_FRAME_BYTES).unwrap()).unwrap();
        let originals=[setup.indices[0],setup.indices[1]];
        let proofs:Vec<Query>=(0..2).map(|q|postcard::from_bytes(&std::fs::read(dir.join(alloc::format!("query-{q:02}.bin"))).unwrap()).unwrap()).collect();
        for alternate in [false,true] {
            // Synthetic collision schedules, using genuine authenticated leaves/paths.
            setup.indices=(0..28).map(|q|originals[if alternate {q%2} else {0}]).collect();
            let mut bytes=vec![0;CACHE_BYTES];let mut cache=Frontier::new(&mut bytes).unwrap();let mut sent=BTreeSet::new();
            for q in 0..28 {
                let mut full=proofs[if alternate {q%2} else {0}].clone();
                for (tree,path) in full.paths_mut().enumerate() {
                    let h=[22,22,22,19,17][tree];let i=setup.indices[q]>>[0,0,0,3,5][tree];
                    for level in 0..path.len() {
                        let key=cache_key(tree,h,level,i^(1<<level)).unwrap();
                        if cache.get(key).is_none() {assert!(sent.insert(key),"shared Merkle node resent");}
                    }
                }
                let wire=setup.prune_query(q,&full,&cache);setup.verify_cached(q,wire,&mut cache).unwrap();
                let live=cache.bytes.chunks_exact(36).filter(|s|s[..4]!=[0;4]).count();
                let bound:usize=[22,22,22,19,17].into_iter().map(|h|(1..=h).map(|d|(28-q-1).min(2*(q+1)).min(1<<d)).sum::<usize>()).sum();
                assert!(live<=bound,"live frontier bound exceeded");
            }
            assert!(cache.bytes.iter().all(|&b|b==0));
        }
    }
    #[test]
    fn collision_deletion_preserves_probe_chains() {
        let keys:Vec<u32>=(1..100000).filter(|&k|Frontier::home(k,CACHE_SLOTS_T128)==2047).take(8).collect();
        assert_eq!(keys.len(),8);
        let mut b=vec![0;CACHE_BYTES];let mut c=Frontier::new(&mut b).unwrap();
        for &key in &keys {c.put(key,[7;32]);}
        for pos in [0,3,7] {
            c.remove(keys[pos]);
            for (i,&key) in keys.iter().enumerate() {
                if [0,3,7][..=[0,3,7].iter().position(|&p|p==pos).unwrap()].contains(&i) {assert_eq!(c.get(key),None,"frontier deletion failed");}
                else {assert_eq!(c.get(key),Some([7;32]),"frontier deletion lost collision chain");}
            }
        }
    }
    #[test]
    fn cache_node_immutable() {
        let mut b=vec![0;CACHE_BYTES];let mut c=Frontier::new(&mut b).unwrap();
        c.put(1,[7;32]);c.put(1,[8;32]);
        assert_eq!(c.get(1),Some([7;32]),"authenticated frontier node overwritten");
    }
    #[test]
    #[should_panic(expected="frontier capacity exceeded")]
    fn cache_capacity_guard() {
        let mut b=vec![0;CACHE_BYTES];let mut c=Frontier::new(&mut b).unwrap();
        for key in 1..=2049 {c.put(key,[0;32]);}
    }
    #[test]
    fn cache_shape_guards() {
        let result=std::panic::catch_unwind(||matches!(Frontier::new(&mut []),Err("invalid cache size")));
        assert_eq!(result.ok(),Some(true),"cache size guard missing");
        let setup=Setup {version:0,claims:vec![],alpha:Challenge::ZERO,betas:vec![],indices:vec![],commits:vec![],final_poly:vec![]};
        let p=Query {inputs:vec![],fri:vec![]};let mut b=vec![0;CACHE_BYTES];
        assert_eq!(setup.verify_cached(28,p,&mut Frontier::new(&mut b).unwrap()),Err("invalid cached query shape"),"cached shape guard missing");
    }
}
