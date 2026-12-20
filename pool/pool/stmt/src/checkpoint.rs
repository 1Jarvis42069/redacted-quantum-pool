//! Serializable SHA byte stream, with the library's unchanged field serialization.
use alloc::vec::Vec;
use serde::{Serialize,Deserialize};
use p3_challenger::{CanObserve,CanSample,CanSampleBits,CanSampleUniformBits,GrindingChallenger,FieldChallenger,SerializingChallenger32,ResamplingError};
use p3_field::PrimeCharacteristicRing;
use p3_symmetric::CryptographicHasher;
use crate::t128s10::Val;
#[derive(Clone,Default,Serialize,Deserialize)]
pub struct Bytes {pub(crate) input:Vec<u8>,pub(crate) output:Vec<u8>}
impl CanObserve<u8> for Bytes {
    fn observe(&mut self,v:u8) {self.output.clear();self.input.push(v);}
    fn observe_slice(&mut self,v:&[u8]) {if !v.is_empty() {self.output.clear();self.input.extend_from_slice(v);}}
}
impl CanSample<u8> for Bytes {
    fn sample(&mut self)->u8 {
        if self.output.is_empty() {
            let h=crate::SolSha256.hash_iter(self.input.iter().copied());
            self.input.clear();self.input.extend_from_slice(&h);self.output.extend_from_slice(&h);
        }
        self.output.pop().unwrap()
    }
}
#[derive(Clone,Default,Serialize,Deserialize)]
pub struct Saved(pub Bytes);
impl<T> CanObserve<T> for Saved where for<'a> SerializingChallenger32<Val,&'a mut Bytes>:CanObserve<T> {
    fn observe(&mut self,v:T) {SerializingChallenger32::<Val,_>::new(&mut self.0).observe(v);}
    fn observe_slice(&mut self,v:&[T]) where T:Clone {SerializingChallenger32::<Val,_>::new(&mut self.0).observe_slice(v);}
}
impl<T> CanSample<T> for Saved where for<'a> SerializingChallenger32<Val,&'a mut Bytes>:CanSample<T> {
    fn sample(&mut self)->T {SerializingChallenger32::<Val,_>::new(&mut self.0).sample()}
}
impl CanSampleBits<usize> for Saved {
    fn sample_bits(&mut self,n:usize)->usize {SerializingChallenger32::<Val,_>::new(&mut self.0).sample_bits(n)}
}
impl CanSampleUniformBits<Val> for Saved {
    fn sample_uniform_bits<const R:bool>(&mut self,n:usize)->Result<usize,ResamplingError> {SerializingChallenger32::<Val,_>::new(&mut self.0).sample_uniform_bits::<R>(n)}
}
impl FieldChallenger<Val> for Saved {}
impl GrindingChallenger for Saved {
    type Witness=Val;
    fn grind(&mut self,_:usize)->Val {panic!("checkpoint verifier cannot prove")}
    fn check_witness(&mut self,bits:usize,w:Val)->bool {
        if bits==0 {return true;}
        let _=self.0.sample();self.observe(w);self.sample_bits(bits)==0
    }
}
impl Saved {
    pub fn seeded_for(suite: crate::SecuritySuite, program_id: &[u8; 32]) -> Self {
        let mut c = Self::default();
        for b in crate::pool_dom_for(suite, program_id, crate::CLUSTER_GENESIS_HASH) {
            c.observe(Val::from_u64(b as u64));
        }
        c
    }
    pub fn seeded(suite: crate::SecuritySuite) -> Self {
        Self::seeded_for(suite, &crate::POOL_PROGRAM_ID)
    }
}
#[cfg(test)] mod tests {
    use super::*;
    use crate::t128s10::{Challenge,Challenger};
    #[test] fn checkpoint_matches_library() {
        for suite in [crate::SecuritySuite::T128, crate::SecuritySuite::T192] {
            let mut a=Saved::seeded(suite);let mut b=Challenger::from_hasher(Vec::new(),crate::SolSha256);
            for v in crate::pool_dom(suite) {b.observe(Val::from_u64(v as u64));}
            for i in 0..300 {
                let v=Val::from_u64(i);a.observe(v);b.observe(v);
                let x:Challenge=a.sample();let y:Challenge=b.sample();assert_eq!(x,y,"checkpoint sample mismatch");
                a=postcard::from_bytes(&postcard::to_allocvec(&a).unwrap()).unwrap();
                assert_eq!(a.sample_bits(22),b.sample_bits(22),"checkpoint bits mismatch");
                assert_eq!(a.check_witness(0,v),b.check_witness(0,v),"checkpoint grind mismatch");
                assert_eq!(a.check_witness(3,v),b.check_witness(3,v),"checkpoint grind mismatch");
            }
        }
    }
}
