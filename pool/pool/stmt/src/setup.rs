//! Six bounded setup computations on immutable, program-owned input.
use alloc::{vec,vec::Vec,boxed::Box};
use p3_air::BaseAir;
use p3_challenger::{CanObserve, CanSample};
use p3_commit::PolynomialSpace;
use p3_field::{ExtensionField, Field, PrimeCharacteristicRing, coset::TwoAdicMultiplicativeCoset};
use serde::{Serialize,Deserialize};
use crate::{t128s10::*,streaming};
#[derive(Serialize,Deserialize)]
pub struct Input {pub proof:Proof,pub public:Vec<Val>}
pub const PROGRESS_BYTES:usize=16384;
pub const MAX_INPUT_BYTES:usize=12800;
#[derive(Serialize,Deserialize)]
pub struct Prepared {pub context:[Challenge;3],pub claims:Vec<streaming::Claim>,pub saved:Option<(Challenge,crate::checkpoint::Saved)>}
#[derive(Serialize,Deserialize)]
pub struct Progress {pub phase:u8,pub digest:[u8;32],pub output_digest:[u8;32],pub periodic:Vec<Challenge>,pub prepared:Option<Prepared>}
impl Progress {
    pub fn empty()->Self {Self {phase:0,digest:[0;32],output_digest:[0;32],periodic:vec![],prepared:None}}
}
const STARK_SEED: [u32; 67] = [
    197, 3371009, 7238957, 7548265, 7496052, 107, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    14566156, 5693572, 4112657, 1522263, 7333023, 802483, 9899699, 13820227, 9138107, 1001864,
    15182533, 0, 96, 2048, 0, 0, 12, 2048, 0, 0, 11, 2048, 0, 0, 43, 2048, 0, 0, 0, 2048, 0, 0,
    51, 2048, 0, 0, 8, 2048, 0, 0, 1, 2048, 0, 0, 32768,
];
#[inline(never)]
fn run_stark_transcript(input:&Input,num_queries:usize,program_id:&[u8;32])->Result<(Challenge,Challenge,crate::checkpoint::Saved),&'static str> {
    if input.proof.degree_bits!=12 || input.public.len()!=Air::NUM_PUBLIC || input.proof.commitments.random.is_none() || !input.proof.opening_proof.1.input_openings.is_empty() || !input.proof.opening_proof.1.commit_phase_openings.is_empty() {return Err("invalid setup input shape");}
    let suite=crate::SecuritySuite::from_queries(num_queries).ok_or("invalid suite")?;
    let mut c=crate::checkpoint::Saved::seeded_for(suite,program_id);
    streaming::observe_seed(&mut c, &STARK_SEED);
    c.observe(input.proof.commitments.trace.clone());
    c.observe_slice(&input.public);
    let alpha: Challenge = c.sample();
    c.observe(input.proof.commitments.quotient_chunks.clone());
    c.observe(input.proof.commitments.random.clone().unwrap());
    let zeta: Challenge = c.sample();
    Ok((alpha, zeta, c))
}
/// Replay the real STARK transcript to obtain zeta, never accept a client-supplied point.
#[inline(never)]
fn zeta(input:&Input,_a:&Air,num_queries:usize,program_id:&[u8;32])->Result<Challenge,&'static str> {
    Ok(run_stark_transcript(input,num_queries,program_id)?.1)
}
#[inline(never)]
fn ch_mul(a: Challenge, b: Challenge) -> Challenge { a * b }
/// Self-contained stage 4: validates proof shape, derives (alpha, zeta), builds claims, and recomposes quotient.
#[inline(never)]
/// Stock Plonky3 `check_canonical_pow_witnesses`: with zero PoW bits every witness must be zero.
/// `maximum_input_skeleton` still fills these with `max` and must not call this.
fn reject_noncanonical_pow(proof:&Proof)->Result<(),&'static str> {
    let fri=&proof.opening_proof.1;
    if fri.batch_pow_witness!=Val::ZERO {return Err("pow batch rejected");}
    if fri.query_pow_witness!=Val::ZERO {return Err("pow query rejected");}
    if fri.commit_pow_witnesses.first().is_some_and(|v|*v!=Val::ZERO) {return Err("pow commit 0 rejected");}
    if fri.commit_pow_witnesses.get(1).is_some_and(|v|*v!=Val::ZERO) {return Err("pow commit 1 rejected");}
    if fri.commit_pow_witnesses.iter().skip(2).any(|v|*v!=Val::ZERO) {return Err("pow commit rejected");}
    Ok(())
}
fn prepare_stage4(input:&Input,num_queries:usize,program_id:&[u8;32])->Result<([Challenge;3], Vec<streaming::Claim>),&'static str> {
    let proof = &input.proof;
    reject_noncanonical_pow(proof)?;
    let ov = &proof.opened_values;
    if proof.degree_bits != 12 || input.public.len() != Air::NUM_PUBLIC
        || ov.preprocessed.is_some()
        || ov.trace_local.len() != Air::WIDTH
        || ov.trace_next.as_ref().is_none_or(|v| v.len() != Air::WIDTH)
        || ov.quotient_chunks.len() != 8
        || ov.quotient_chunks.iter().any(|qc| qc.len() != EXT_DEGREE)
        || ov.random.as_ref().is_none_or(|r| r.len() != EXT_DEGREE)
        || proof.commitments.random.is_none()
        || proof.ood_pow_witness != Val::ZERO
    {
        return Err("setup rejected");
    }
    let (alpha, zeta, _) = run_stark_transcript(input,num_queries,program_id).map_err(|_|"setup rejected")?;
    let trace_domain = TwoAdicMultiplicativeCoset::new(Val::ONE, 12).unwrap();
    let init_trace_domain = TwoAdicMultiplicativeCoset::new(Val::ONE, 11).unwrap();
    if init_trace_domain.vanishing_poly_at_point(zeta).is_zero() {
        return Err("setup rejected");
    }
    let zeta_next = init_trace_domain.next_point(zeta).ok_or("setup rejected")?;
    let quotient_domain = trace_domain.try_create_disjoint_domain(1 << 14).ok_or("setup rejected")?;
    let quotient_chunks_domains = quotient_domain.split_domains(8);
    let claims = vec![
        streaming::Claim {
            root: proof.commitments.random.clone().unwrap(),
            matrices: vec![streaming::Matrix {
                shift: Val::ONE, log_height: 12,
                points: vec![streaming::Point { point: zeta, values: ov.random.clone().unwrap() }],
            }],
        },
        streaming::Claim {
            root: proof.commitments.trace.clone(),
            matrices: vec![streaming::Matrix {
                shift: Val::ONE, log_height: 12,
                points: vec![
                    streaming::Point { point: zeta, values: ov.trace_local.clone() },
                    streaming::Point { point: zeta_next, values: ov.trace_next.clone().unwrap() },
                ],
            }],
        },
        streaming::Claim {
            root: proof.commitments.quotient_chunks.clone(),
            matrices: ov.quotient_chunks.iter().map(|qc| streaming::Matrix {
                shift: Val::ONE, log_height: 12,
                points: vec![streaming::Point { point: zeta, values: qc.clone() }],
            }).collect(),
        },
    ];
    // Recompose quotient(zeta) from its 8 chunks over disjoint cosets.
    let mut quotient = Challenge::ZERO;
    for (i, ch) in ov.quotient_chunks.iter().enumerate() {
        let mut denom = Val::ONE;
        let mut zp = Challenge::ONE;
        let pt = quotient_chunks_domains[i].first_point();
        for (j, other) in quotient_chunks_domains.iter().enumerate() {
            if j != i {
                denom *= other.vanishing_poly_at_point(pt);
                zp = ch_mul(zp, other.vanishing_poly_at_point(zeta));
            }
        }
        zp *= denom.inverse();
        let val = <Challenge as ExtensionField<Val>>::from_ext_basis_coefficients(ch).ok_or("setup rejected")?;
        quotient += ch_mul(zp, val);
    }
    Ok(([zeta, alpha, quotient], claims))
}
#[inline(never)]
fn cached_key()->Box<Air> {
    let (b,p,e)=round_constants();Box::new(Air::cached_periodic_key(b,p,e,HEIGHT))
}
pub fn supports()->Vec<(usize,Vec<usize>)> {
    // Constructed in strictly ascending order so no `sort_unstable` (~8.7 KB) is linked.
    let mut long=Vec::with_capacity(270);
    long.push(0);
    long.extend(63..=192);
    long.extend(240..=337);
    long.push(64*5+63);
    for b in 6..26 {long.push(64*b); long.push(64*b+63);}
    vec![(64,(0..64).collect()),(2048,long)]
}
/// Progress and input bytes must be owned and access-controlled by the program.
/// Returns a Setup only after all periodic parts and the complete AIR/transcript checks.
pub fn advance(state:&mut Progress,wire:&[u8],stage:u8)->Result<Option<streaming::Setup>,&'static str> {
    advance_with_queries(state,wire,stage,NUM_QUERIES)
}
pub fn advance_with_queries(state:&mut Progress,wire:&[u8],stage:u8,num_queries:usize)->Result<Option<streaming::Setup>,&'static str> {
    advance_with_queries_for(state,wire,stage,num_queries,&crate::POOL_PROGRAM_ID)
}
pub fn advance_with_queries_for(state:&mut Progress,wire:&[u8],stage:u8,num_queries:usize,program_id:&[u8;32])->Result<Option<streaming::Setup>,&'static str> {
    use p3_symmetric::CryptographicHasher;
    if stage>7 || state.phase<stage {return Err("setup phase mismatch");}
    let digest=crate::SolSha256.hash_iter(wire.iter().copied());
    if state.phase>0 && state.digest!=digest {return Err("setup input changed");}
    if stage<state.phase {return Ok(None);}
    if wire.len()>MAX_INPUT_BYTES {return Err("setup input too large");}
    let input:Input=crate::binwire::decode_input(wire).map_err(|_|"bad setup input")?;
    let a=cached_key();
    if stage<4 {
        let z=zeta(&input,&a,num_queries,program_id)?;
        // 64 short + 270 long = 334 support points balanced across 4 stages (<= 89 pts/stage, 0 dense heap).
        let (start,end)=match stage {0=>(0,70),1=>(70,155),2=>(155,290),_=>(290,usize::MAX)};
        let ncols=a.num_periodic_columns();
        let part=crate::sparse::evaluate_supported_fn(ncols,|c|a.periodic_period(c),|c,r|a.periodic_val(c,r),HEIGHT,z,&supports(),start,end);
        if stage==0 {state.periodic=part;state.digest=digest;}
        else {
            if state.periodic.len()!=ncols {return Err("setup periodic shape");}
            for (v,p) in state.periodic.iter_mut().zip(part) {*v+=p;}
        }
        state.phase+=1;return Ok(None);
    }
    if state.periodic.len()!=a.num_periodic_columns() {return Err("setup periodic shape");}
    if stage==4 {
        let (context,claims)=prepare_stage4(&input,num_queries,program_id)?;
        state.prepared=Some(Prepared {context,claims,saved:None});
        state.phase=5;return Ok(None);
    }
    let prepared=state.prepared.as_ref().ok_or("missing prepared setup")?;
    if stage==5 {
        let [z,alpha,quotient]=prepared.context;
        p3_uni_stark::verify_constraints::<VerifierConfig,_,p3_uni_stark::PcsError<VerifierConfig>>(&*a,
            &input.proof.opened_values.trace_local,input.proof.opened_values.trace_next.as_ref().unwrap(),None,None,
            &state.periodic,&input.public,TwoAdicMultiplicativeCoset::new(Val::ONE,11).unwrap(),z,alpha,quotient).map_err(|_|"setup rejected")?;
        state.phase=6;return Ok(None);
    }
    if stage==7 {
        let (alpha,mut ch)=prepared.saved.clone().ok_or("missing transcript checkpoint")?;
        let prepared=state.prepared.take().unwrap();
        let setup=streaming::sample_second(&input.proof,prepared.claims,alpha,&mut ch,num_queries)?;
        state.phase=8;return Ok(Some(setup));
    }
    let (_,_,mut c)=run_stark_transcript(&input,num_queries,program_id).map_err(|_|"setup transcript")?;
    let (claims,alpha,saved)=streaming::sample_first(&input.proof,prepared.claims.clone(),&mut c)?;
    let prepared=state.prepared.as_mut().unwrap();prepared.claims=claims;prepared.saved=Some((alpha,saved));
    state.phase=7;Ok(None)
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use p3_field::PrimeCharacteristicRing;
    fn fixture()->Vec<u8> {
        let dir=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../out/t192-exit/raw");
        let mut proof:Proof=postcard::from_bytes(&std::fs::read(dir.join("proof.postcard")).unwrap()).unwrap();
        proof.opening_proof.1.input_openings.clear();proof.opening_proof.1.commit_phase_openings.clear();
        let public=std::fs::read(dir.join("public.bin")).unwrap().chunks_exact(8).map(|b|Val::from_u64(u64::from_le_bytes(b.try_into().unwrap()))).collect();
        crate::binwire::encode_input(&Input {proof,public}).unwrap()
    }
    fn rejects(state:&mut Progress,b:&[u8],phase:u8,error:&str) {
        let result=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||advance_with_queries(state,b,phase,42)));
        assert!(result.is_ok(),"{error} guard missing (panicked)");
        assert_eq!(result.unwrap().err(),Some(error),"{error} guard missing");
    }
    #[test]
    fn phases_binding_and_periodic_guards() {
        let bytes=fixture();let mut state=Progress::empty();
        rejects(&mut state,&bytes,1,"setup phase mismatch");rejects(&mut state,&bytes,8,"setup phase mismatch");
        advance_with_queries(&mut state,&bytes,0,42).unwrap();
        assert!(advance_with_queries(&mut state,&bytes,0,42).unwrap().is_none());
        let mut changed=bytes.clone();changed[0]^=1;
        rejects(&mut state,&changed,1,"setup input changed");
        for stage in 1..8 {
            let saved=state.periodic.clone();state.periodic.clear();
            rejects(&mut state,&bytes,stage,"setup periodic shape");state.periodic=saved;
            if stage>=5 {let saved=state.prepared.take();rejects(&mut state,&bytes,stage,"missing prepared setup");state.prepared=saved;}
            if stage==7 {let saved=state.prepared.as_mut().unwrap().saved.take();rejects(&mut state,&bytes,stage,"missing transcript checkpoint");state.prepared.as_mut().unwrap().saved=saved;}
            let result=advance_with_queries(&mut state,&bytes,stage,42).unwrap();
            if stage==7 {
                let actual=crate::binwire::encode_setup(&result.unwrap());
                let expected=std::fs::read(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../out/t192-exit/raw/stream-setup.bin")).unwrap();
                let exp_setup:streaming::Setup=postcard::from_bytes(crate::wire::decode(&expected,streaming::SETUP_FRAME_BYTES).unwrap()).unwrap();
                assert_eq!(actual,crate::binwire::encode_setup(&exp_setup));
            }
        }
        assert_eq!(state.phase,8);rejects(&mut state,&bytes,8,"setup phase mismatch");assert!(advance_with_queries(&mut state,&bytes,6,42).unwrap().is_none());
    }
    #[test]
    fn input_shape_and_bad_air_rejected() {
        let bytes=fixture();
        for change in 0..5 {
            let mut input:Input=crate::binwire::decode_input(&bytes).unwrap();
            match change {0=>input.proof.degree_bits=11,1=>input.public.clear(),2=>input.proof.commitments.random=None,_=>{
                let full:Proof=postcard::from_bytes(&std::fs::read(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../out/t192-exit/raw/proof.postcard")).unwrap()).unwrap();
                if change==3 {input.proof.opening_proof.1.input_openings=full.opening_proof.1.input_openings;} else {input.proof.opening_proof.1.commit_phase_openings=full.opening_proof.1.commit_phase_openings;}
            }}
            assert_eq!(zeta(&input,&air(),42,&crate::POOL_PROGRAM_ID),Err("invalid setup input shape"),"setup input shape guard missing");
        }
        rejects(&mut Progress::empty(),&vec![0;MAX_INPUT_BYTES+1],0,"setup input too large");
        for corrupt in 0..4 {
            let mut state=Progress::empty();for stage in 0..5 {advance_with_queries(&mut state,&bytes,stage,42).unwrap();}
            match corrupt {0=>state.periodic[0]+=Challenge::ONE,n=>state.prepared.as_mut().unwrap().context[n-1]+=Challenge::ONE}
            rejects(&mut state,&bytes,5,"setup rejected");assert_eq!(state.phase,5);
        }
    }
    #[test]
    fn staged_hidden_shape_rejected() {
        let bytes=fixture();
        for depth in 0..4 {
            let mut input:Input=crate::binwire::decode_input(&bytes).unwrap();
            match depth {0=>input.proof.opening_proof.0.clear(),1=>input.proof.opening_proof.0[0].clear(),2=>input.proof.opening_proof.0[0][0].clear(),_=>input.proof.opening_proof.0[0][0][0].clear()}
            let wire=crate::binwire::encode_input(&input).unwrap();let mut state=Progress::empty();
            for stage in 0..6 {advance_with_queries(&mut state,&wire,stage,42).unwrap();}
            rejects(&mut state,&wire,6,"setup transcript");
        }
    }
    #[test]
    fn maximum_input_skeleton() {
        use p3_field::{PrimeField32,BasedVectorSpace};
        let mut input:Input=crate::binwire::decode_input(&fixture()).unwrap();
        let max=Val::from_u64((Val::ORDER_U32-1) as u64);
        let ext=Challenge::from_basis_coefficients_fn(|_|max);
        input.public.fill(max);
        let o=&mut input.proof.opened_values;
        o.trace_local.fill(ext);o.trace_next.as_mut().unwrap().fill(ext);
        for c in &mut o.quotient_chunks {c.fill(ext);}o.random.as_mut().unwrap().fill(ext);
        for c in &mut input.proof.opening_proof.0 {for m in c {for point in m {point.fill(ext);}}}
        input.proof.opening_proof.1.final_poly.fill(ext);
        input.proof.opening_proof.1.batch_pow_witness=max;input.proof.opening_proof.1.commit_pow_witnesses.fill(max);input.proof.opening_proof.1.query_pow_witness=max;
        let bytes=crate::binwire::encode_input(&input).unwrap();
        std::println!("MAXIMUM SETUP INPUT {} bytes, cap {}",bytes.len(),MAX_INPUT_BYTES);
        assert!(bytes.len()<=MAX_INPUT_BYTES,"setup skeleton bound exceeded");
    }
    #[test]
    fn nonzero_pow_witnesses_rejected() {
        let honest:Input=crate::binwire::decode_input(&fixture()).unwrap();
        assert!(reject_noncanonical_pow(&honest.proof).is_ok());
        assert!(prepare_stage4(&honest,42,&crate::POOL_PROGRAM_ID).is_ok());
        let mut batch=crate::binwire::decode_input(&fixture()).unwrap();
        batch.proof.opening_proof.1.batch_pow_witness=Val::ONE;
        assert_eq!(prepare_stage4(&batch,42,&crate::POOL_PROGRAM_ID).err(),Some("pow batch rejected"));
        let mut query=crate::binwire::decode_input(&fixture()).unwrap();
        query.proof.opening_proof.1.query_pow_witness=Val::ONE;
        assert_eq!(prepare_stage4(&query,42,&crate::POOL_PROGRAM_ID).err(),Some("pow query rejected"));
        let n=honest.proof.opening_proof.1.commit_pow_witnesses.len();
        assert!(n>=2,"fixture has no commit pow witnesses to mutate");
        for i in 0..n {
            let mut commit=crate::binwire::decode_input(&fixture()).unwrap();
            commit.proof.opening_proof.1.commit_pow_witnesses[i]=Val::ONE;
            let expect=if i==0 {"pow commit 0 rejected"} else if i==1 {"pow commit 1 rejected"} else {"pow commit rejected"};
            assert_eq!(prepare_stage4(&commit,42,&crate::POOL_PROGRAM_ID).err(),Some(expect));
        }
    }
    #[test]
    fn supported_periodic_matches_dense() {
        use p3_field::BasedVectorSpace;
        let a=air();let cols=a.periodic_columns();
        for z in [Challenge::ZERO,Challenge::ONE,Challenge::from_u64(37),<Challenge as BasedVectorSpace<Val>>::ith_basis_element(1).unwrap()] {
            let reference=crate::sparse::evaluate(&cols,HEIGHT,z);
            let x=crate::sparse::evaluate_supported(&cols,HEIGHT,z,&supports(),0,112);
            let y=crate::sparse::evaluate_supported(&cols,HEIGHT,z,&supports(),112,usize::MAX);
            assert_eq!(x.into_iter().zip(y).map(|(a,b)|a+b).collect::<Vec<_>>(),reference,"supported periodic mismatch");
        }
    }
    #[test]
    fn quotient_batch_inverse_matches_pairwise() {
        use p3_commit::PolynomialSpace;
        use p3_field::{ExtensionField,BasedVectorSpace,Field};
        let d=TwoAdicMultiplicativeCoset::new(Val::ONE,12).unwrap();
        let ds=d.try_create_disjoint_domain(16384).unwrap().split_domains(8);
        let chunks:Vec<Vec<Challenge>>=(0..8).map(|i|(0..8).map(|j|Challenge::from_u64((i*8+j+1) as u64)).collect()).collect();
        for z in [Challenge::ZERO,Challenge::from_u64(37),Challenge::from_u64(19)+<Challenge as BasedVectorSpace<Val>>::ith_basis_element(1).unwrap()] {
            let expected:Challenge=ds.iter().enumerate().map(|(i,domain)| {
                let weight:Challenge=ds.iter().enumerate().filter(|(j,_)|*j!=i).map(|(_,other)|other.vanishing_poly_at_point(z)*other.vanishing_poly_at_point(domain.first_point()).inverse()).product();
                weight*<Challenge as ExtensionField<Val>>::from_ext_basis_coefficients(&chunks[i]).unwrap()
            }).sum();
            assert_eq!(p3_uni_stark::recompose_quotient_from_chunks::<VerifierConfig>(&ds,&chunks,z),expected);
        }
    }
    #[test]
    fn transcript_seeds_match_plonky3() {
        use p3_challenger::CanObserve;
        use p3_field::PrimeField32;
        use p3_fri::{FriShape, PcsShape};
        use p3_uni_stark::StarkShape;
        #[derive(Default)]
        struct Rec(Vec<u32>);
        impl CanObserve<Val> for Rec {
            fn observe(&mut self, v: Val) { self.0.push(v.as_canonical_u32()); }
        }
        let a = air();
        let mut r1 = Rec::default();
        StarkShape::new::<Val, _>(&a, 0, 12, 11, 8, true, 0).domain_separator::<Val, Challenge>().seed(&mut r1);
        assert_eq!(r1.0.as_slice(), &STARK_SEED);
        let pcs_shape = PcsShape {
            claimed_evaluation_counts: vec![
                vec![vec![16]],
                vec![vec![51, 51]],
                vec![vec![16]; 8],
            ],
            batch_pow_bits: 0,
        };
        let mut r2 = Rec::default();
        pcs_shape.domain_separator::<Val, Challenge>().seed(&mut r2);
        assert_eq!(r2.0.as_slice(), &streaming::PCS_SEED);
        for (nq, expected) in [(28usize, &streaming::FRI_SEED_28), (42, &streaming::FRI_SEED_42)] {
            let p = fri_params_with_queries((), 3, 7, nq);
            let mut r3 = Rec::default();
            FriShape::new(&p, &[22], 22).domain_separator::<Val, Challenge>().seed(&mut r3);
            assert_eq!(r3.0.as_slice(), expected);
        }
    }
}
