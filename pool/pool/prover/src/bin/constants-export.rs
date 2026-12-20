use p3_field::PrimeField64;
use std::fmt::Write;
fn main() {
    let mut out=String::from("// Fixed-seed prototype constants; byte-for-byte same draws as round 2.\n");
    macro_rules! export {($m:ident,$prefix:literal)=>{{
        let (b,p,e)=pool_stmt::$m::round_constants();
        writeln!(out,"pub const {}_BEGIN: [[u64;{}];{}] = {:?};",$prefix,b[0].len(),b.len(),b.map(|r|r.map(|v|v.as_canonical_u64()))).unwrap();
        writeln!(out,"pub const {}_PART: [u64;{}] = {:?};",$prefix,p.len(),p.map(|v|v.as_canonical_u64())).unwrap();
        writeln!(out,"pub const {}_END: [[u64;{}];{}] = {:?};",$prefix,e[0].len(),e.len(),e.map(|r|r.map(|v|v.as_canonical_u64()))).unwrap();
    }}}
    export!(t128s10,"KB");export!(t256b10,"GL");
    print!("{out}");
}
