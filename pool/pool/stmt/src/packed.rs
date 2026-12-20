//! Fixed T128 query schema with 31-bit canonical field packing. No security parameter changes.
use alloc::{vec,vec::Vec};
use p3_field::{PrimeField32,PrimeCharacteristicRing,BasedVectorSpace};
use p3_fri::{BatchMultiOpening,CommitPhaseMultiStep};
use p3_merkle_tree::PrunedMerklePaths;
use crate::{streaming::Query,t128s10::*};
const FIELDS:usize=395;
const FIELD_BYTES:usize=(FIELDS*31).div_ceil(8);
fn field_values(p:&Query)->Vec<Val> {
    let mut fields=Vec::new();
    for b in &p.inputs {
        for row in &b.opened_values[0] {fields.extend(row);}
        for salt in &b.opening_proof.0[0] {fields.extend(salt);}
    }
    for b in &p.fri {
        for x in &b.sibling_values[0] {fields.extend(x.as_basis_coefficients_slice());}
        for salt in &b.opening_proof.0[0] {fields.extend(salt);}
    }
    fields
}
pub fn encode(p:&Query)->Vec<u8> {
    let mut out=Vec::new();let mut acc=0u64;let mut bits=0;
    for x in field_values(p) {
        acc|=(x.as_canonical_u32() as u64)<<bits;bits+=31;
        while bits>=8 {out.push(acc as u8);acc>>=8;bits-=8;}
    }
    if bits>0 {out.push(acc as u8);}
    for path in p.inputs.iter().map(|p|&p.opening_proof.1.sibling_hashes).chain(p.fri.iter().map(|p|&p.opening_proof.1.sibling_hashes)) {
        out.push(path.len() as u8);for hash in path {out.extend(hash);}
    }
    out
}
struct Reader<'a> {wire:&'a [u8],pos:usize}
impl<'a> Reader<'a> {
    fn read(&mut self,len:usize)->Result<&'a [u8],&'static str> {
        let out=self.wire.get(self.pos..self.pos+len).ok_or("short packed query")?;self.pos+=len;Ok(out)
    }
    fn path(&mut self)->Result<PrunedMerklePaths<u8,32>,&'static str> {
        let n=self.read(1)?[0] as usize;
        let bytes=self.read(n*32)?;
        Ok(PrunedMerklePaths {sibling_hashes:bytes.chunks_exact(32).map(|h|h.try_into().unwrap()).collect()})
    }
}
pub fn decode(wire:&[u8])->Result<Query,&'static str> {
    let mut r=Reader {wire,pos:0};let packed=r.read(FIELD_BYTES)?;
    if packed[FIELD_BYTES-1]>>5!=0 {return Err("noncanonical packed padding");}
    let mut fields=Vec::with_capacity(FIELDS);
    for i in 0..FIELDS {
        let bit=i*31;let offset=bit/8;
        let c:&[u8;5]=packed[offset..offset+5].try_into().unwrap();
        let word=u64::from_le_bytes([c[0],c[1],c[2],c[3],c[4],0,0,0]);
        let x=((word>>(bit%8))&0x7fffffff) as u32;
        if x>=Val::ORDER_U32 {return Err("noncanonical packed field");}
        fields.push(Val::from_u32(x));
    }
    let mut values=fields.into_iter();
    let mut take=|n|values.by_ref().take(n).collect::<Vec<Val>>();
    let mut inputs=Vec::new();
    for widths in [vec![16],vec![51],vec![16;8]] {
        let rows=widths.iter().map(|&n|take(n)).collect();
        let salts=widths.iter().map(|_|take(10)).collect();
        inputs.push(BatchMultiOpening {opened_values:vec![rows],opening_proof:(vec![salts],r.path()?)});
    }
    let mut fri=Vec::new();
    for n in [7,3] {
        let siblings=(0..n).map(|_|<Challenge as BasedVectorSpace<Val>>::from_basis_coefficients_slice(&take(8)).unwrap()).collect();
        let salts=vec![take(10)];
        fri.push(CommitPhaseMultiStep {sibling_values:vec![siblings],opening_proof:(vec![salts],r.path()?)});
    }
    if r.pos!=wire.len() {return Err("trailing packed bytes");}
    Ok(Query {inputs,fri})
}
#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    fn fixture()->Query {
        postcard::from_bytes(&std::fs::read(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../out/round2/stream/query-00.bin")).unwrap()).unwrap()
    }
    #[test]
    fn packed_roundtrip_and_guards() {
        let p=fixture();assert_eq!(field_values(&p).len(),FIELDS,"packed schema field count");
        let b=encode(&p);std::println!("PACKED full query {} bytes",b.len());
        assert_eq!(postcard::to_allocvec(&decode(&b).unwrap()).unwrap(),postcard::to_allocvec(&p).unwrap());
        let mut bad=b.clone();bad[..4].copy_from_slice(&Val::ORDER_U32.to_le_bytes());
        assert!(matches!(decode(&bad),Err("noncanonical packed field")),"packed field guard missing");
        let mut bad=b.clone();bad[FIELD_BYTES-1]|=0x80;
        assert!(matches!(decode(&bad),Err("noncanonical packed padding")),"packed padding guard missing");
        let mut bad=b.clone();bad.push(0);
        assert!(matches!(decode(&bad),Err("trailing packed bytes")),"packed trailing guard missing");
        assert!(matches!(decode(&b[..b.len()-1]),Err("short packed query")),"packed length guard missing");
    }
}

/// Online upper bound: each previously unseen parent needs at most one sent sibling;
/// its other child is computed by the authenticated query. At depth d, <=min(q,2^d) parents.
pub fn cached_path_bound(height:usize,queries:usize,levels:usize)->usize {
    let top=levels.min(height);
    queries*(height-top)+(0..top).map(|d|queries.min(1usize<<d)).sum::<usize>()
}
/// A live hash is known from a processed query and needed by an unprocessed query.
/// At root depth d this gives min(2*processed, remaining, 2^d) possible entries.
pub fn live_cache_bound_for(queries:usize)->usize {
    (0..=queries).map(|processed|[22,22,22,19,17].into_iter().map(|h| {
        (1..=h).map(|d|(2*processed).min(queries-processed).min(1usize<<d)).sum::<usize>()
    }).sum::<usize>()).max().unwrap()
}
pub fn live_cache_bound()->usize { live_cache_bound_for(42) }
pub fn stream_bound_for(queries:usize)->usize {
    crate::streaming::SETUP_FRAME_BYTES+queries*(FIELD_BYTES+5)+32*[22,22,22,19,17].into_iter().map(|h|cached_path_bound(h,queries,10)).sum::<usize>()
}
pub fn stream_bound()->usize { stream_bound_for(42) }
#[cfg(test)]
mod bound_tests {
    use super::*;
    use alloc::collections::BTreeSet;
    #[test]
    fn online_bound_exhaustive_and_k1() {
        for h in 1..=4 {
            for mask in 0u32..(1u32<<(1<<h)) {
                let indices:Vec<_>=(0..(1<<h)).filter(|i|mask>>i&1!=0).collect();
                for levels in 0..=h {
                    let mut seen=BTreeSet::new();let mut sent=0;
                    for &i in &indices {
                        for level in 0..h {
                            let node=(1usize<<(h-level))+(i>>level);
                            if !seen.contains(&(node^1)) {sent+=1;}
                            if level>=h-levels {seen.extend([node,node^1]);}
                        }
                    }
                    assert!(sent<=cached_path_bound(h,indices.len(),levels),"online frontier bound undercounts");
                }
            }
        }
        assert_eq!(live_cache_bound_for(28),1626);
        assert!(live_cache_bound_for(28)<2048);
        assert_eq!(live_cache_bound_for(42),2446);
        assert!(live_cache_bound_for(42)<3072);
        assert!(stream_bound_for(28)+60*3<=131072,"T128 packed cached stream exceeds 128 KiB");
        assert!(stream_bound_for(42)+90*3<=185*1024,"T192 packed cached stream exceeds re-signed 185 KiB K1");
    }
}
