//! Recheck inherited T256 proof bytes. This does not claim a new proving measurement.
use pool_stmt::t256::*;
use p3_air::symbolic::AirLayout;
use p3_field::{PrimeCharacteristicRing,coset::TwoAdicMultiplicativeCoset};
use p3_uni_stark::{verify_with_log_quotient_chunks,StarkSecurityParams,OpeningShape};
fn main() {
    let args:Vec<String>=std::env::args().collect();
    let bytes=std::fs::read(&args[1]).unwrap();
    let pv=std::fs::read(&args[2]).unwrap();
    let pis:Vec<Val>=pv.chunks_exact(8).map(|b|Val::from_u64(u64::from_le_bytes(b.try_into().unwrap()))).collect();
    let proof:Proof=postcard::from_bytes(&bytes).unwrap();
    let air=air();let cfg=verifier_config(2,5);
    verify_with_log_quotient_chunks(&cfg,&air,&proof,&pis,LOG_QUOTIENT_CHUNKS).unwrap();
    let params=fri_params(ChallengeMmcsOf::<pool_stmt::VerifierRng>::new(ValMmcsOf::<pool_stmt::VerifierRng>::new(pool_stmt::FieldHash::new(pool_stmt::SolSha256),pool_stmt::Compress::new(pool_stmt::SolSha256),0,pool_stmt::VerifierRng)),2,5);
    let sec=|cap|StarkSecurityParams::from_air::<Val,Challenge,_>(params.security_regime(),&air,AirLayout::from_air::<Val>(&air),TwoAdicMultiplicativeCoset::new(Val::ONE,11).unwrap(),320,cap,2,OpeningShape::hiding(EXT_DEGREE),params.grinding_sites());
    println!("INHERITED proof, freshly reverified: {} bytes; degree_bits {}; proven IOP {} bits; hash-capped {} bits; hiding {}/{} = {:.4}x; NO prove time/RSS measured",bytes.len(),proof.degree_bits,proof.proven_security(&sec(1024)).list_decoding_bits,proof.proven_security(&sec(128)).list_decoding_bits,HEIGHT,2*(NUM_QUERIES+2*EXT_DEGREE),HEIGHT as f64/(2*(NUM_QUERIES+2*EXT_DEGREE)) as f64);
}
