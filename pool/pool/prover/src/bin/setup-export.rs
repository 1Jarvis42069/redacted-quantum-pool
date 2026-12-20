use pool_stmt::{setup::*,t128s10::*,streaming,wire};
use p3_field::PrimeCharacteristicRing;
use std::{fs,path::Path};
fn main() {
    let a:Vec<String>=std::env::args().collect();let src=Path::new(&a[1]);let dst=Path::new(&a[2]);fs::create_dir_all(dst).unwrap();
    let nq:usize=a.get(3).and_then(|s|s.parse().ok()).unwrap_or(28);
    let mut proof:Proof=postcard::from_bytes(&fs::read(src.join("proof.postcard")).unwrap()).unwrap();
    proof.opening_proof.1.input_openings.clear();proof.opening_proof.1.commit_phase_openings.clear();
    let public=fs::read(src.join("public.bin")).unwrap().chunks_exact(8).map(|b|Val::from_u64(u64::from_le_bytes(b.try_into().unwrap()))).collect();
    let input=Input {proof,public};let bytes=pool_stmt::binwire::encode_input(&input).unwrap();
    fs::write(dst.join("setup-input.bin"),&bytes).unwrap();println!("SETUP INPUT {} bytes",bytes.len());
    let mut state=Progress::empty();
    for st in 0..7u8 {assert!(advance_with_queries(&mut state,&bytes,st,nq).unwrap().is_none());}
    let setup=advance_with_queries(&mut state,&bytes,7,nq).unwrap().unwrap();let generated=pool_stmt::binwire::encode_setup(&setup);
    let old=fs::read(src.join("stream-setup.bin")).unwrap();
    let old_setup:streaming::Setup=postcard::from_bytes(wire::decode(&old,streaming::SETUP_FRAME_BYTES).unwrap()).unwrap();
    assert_eq!(generated,pool_stmt::binwire::encode_setup(&old_setup),"on-chain setup differs from complete host setup");
    println!("SETUP all 8 stages accepted (q={nq}), output identical to host setup ({} bytes)",generated.len());
}
