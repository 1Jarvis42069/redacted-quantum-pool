use pool_stmt::streaming::*;
use std::{fs,path::Path};
fn main() {
    let a:Vec<String>=std::env::args().collect();let src=Path::new(&a[1]);let dst=Path::new(&a[2]);fs::create_dir_all(dst).unwrap();
    let bytes=fs::read(src.join("stream-setup.bin")).unwrap();
    let setup:Setup=postcard::from_bytes(pool_stmt::wire::decode(&bytes,SETUP_FRAME_BYTES).unwrap()).unwrap();
    let nq=setup.num_queries();
    let cache_bytes=if nq==42 {CACHE_BYTES_T192} else {CACHE_BYTES_T128};
    fs::write(dst.join("stream-setup.bin"),&bytes).unwrap();
    let mut bytes=vec![0;cache_bytes];let mut cache=Frontier::new(&mut bytes).unwrap();let mut total=SETUP_FRAME_BYTES;let mut fragments=4;
    for q in 0..nq {
        let full:Query=postcard::from_bytes(&fs::read(src.join(format!("query-{q:02}.bin"))).unwrap()).unwrap();
        let wire=setup.prune_query(q,&full,&cache);let bytes=if a.get(3).map(|s|s.as_str())==Some("packed") {pool_stmt::packed::encode(&wire)} else {postcard::to_allocvec(&wire).unwrap()};
        setup.verify_cached_for(q,nq,wire,&mut cache).unwrap();total+=bytes.len();fragments+=bytes.len().div_ceil(3697);
        println!("query {q}: {} B",bytes.len());fs::write(dst.join(format!("query-{q:02}.bin")),bytes).unwrap();
    }
    println!("STREAM total {total} bytes; {fragments} fragments; with 3-byte fragment headers {} bytes; cache {cache_bytes} bytes (q={nq})",total+fragments*3);
}
