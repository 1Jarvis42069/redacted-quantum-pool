//! M0 feasibility prototype: statement AIR + STARK configurations for T128 and T256.
//! Shared by the host prover and the sBPF verifier program.
#![no_std]
extern crate alloc;

mod constants;
pub mod air;
pub mod narrow;
pub mod wire;
pub mod sparse;
pub mod streaming;
pub mod setup;
pub mod checkpoint;
pub mod packed;
pub mod binwire;
pub mod notetree;

use alloc::vec::Vec;
use p3_challenger::{HashChallenger, SerializingChallenger32};
#[cfg(any(feature = "t256", feature = "t256b10"))]
use p3_challenger::SerializingChallenger64;
use p3_commit::ExtensionMmcs;
use p3_field::extension::BinomialExtensionField;
use p3_fri::{FriParameters, HidingFriPcs};
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_symmetric::{CryptographicHasher, SerializingHasher, PseudoCompressionFunction, CompressionFunction};
use p3_uni_stark::StarkConfig;
use rand::{SeedableRng, TryCryptoRng, TryRng};
#[cfg(not(target_os = "solana"))]
use rand::rngs::StdRng;

/// SHA-256 with padding. On sBPF this is the `sol_sha256` syscall; on the host it is `sha2`.
/// Both sides use this exact type, so transcripts and Merkle roots agree byte for byte.
#[derive(Copy, Clone, Debug, Default)]
pub struct SolSha256;

#[cfg(not(target_os = "solana"))]
fn hashv(v: &[&[u8]]) -> [u8; 32] {
    solana_nostd_sha256::hashv(v)
}
#[cfg(target_os = "solana")]
fn hashv(v: &[&[u8]]) -> [u8; 32] {
    let mut out = [0u8; 32];
    // The syscall reads `v` as an array of (ptr, len) pairs, which is the layout of `&[u8]` on sBPF.
    unsafe { solana_define_syscall::definitions::sol_sha256(v.as_ptr() as *const u8, v.len() as u64, out.as_mut_ptr()) };
    out
}

impl CryptographicHasher<u8, [u8; 32]> for SolSha256 {
    fn hash_iter<I: IntoIterator<Item = u8>>(&self, input: I) -> [u8; 32] {
        let v: Vec<u8> = input.into_iter().collect();
        hashv(&[&v])
    }
    fn hash_iter_slices<'a, I: IntoIterator<Item = &'a [u8]>>(&self, input: I) -> [u8; 32] {
        let v: Vec<&[u8]> = input.into_iter().collect();
        hashv(&v)
    }
}

pub type FieldHash = SerializingHasher<SolSha256>;
/// Same SHA-256(left || right) as the library adapter, without a heap allocation.
#[derive(Clone, Copy, Debug)]
pub struct Compress;
impl Compress { pub const fn new(_:SolSha256)->Self {Self} }
impl PseudoCompressionFunction<[u8;32],2> for Compress {
    fn compress(&self,input:[[u8;32];2])->[u8;32] {hashv(&[&input[0],&input[1]])}
}
impl CompressionFunction<[u8;32],2> for Compress {}
pub type Dft<F> = p3_dft::Radix2DitParallel<F>;

#[cfg(not(any(
    feature = "cluster-localnet",
    feature = "cluster-devnet",
    feature = "cluster-mainnet-beta",
)))]
compile_error!("Enable exactly one cluster-* feature (cluster-localnet, cluster-devnet, or cluster-mainnet-beta). There is no default cluster.");

#[cfg(any(
    all(feature = "cluster-localnet", feature = "cluster-devnet"),
    all(feature = "cluster-localnet", feature = "cluster-mainnet-beta"),
    all(feature = "cluster-devnet", feature = "cluster-mainnet-beta"),
))]
compile_error!("Enable at most one cluster-* feature (cluster-localnet, cluster-devnet, cluster-mainnet-beta)");

/// Protocol and version prefix.
pub const PROTOCOL_VERSION: &[u8] = b"QPOOL/v1";
/// Asset tag.
pub const ASSET_TAG: &[u8] = b"SOL";
/// Zero-fee policy tag.
pub const FEE_TAG: &[u8] = b"fee0";

/// Build-time cluster genesis hashes (Solana base58).
pub const CLUSTER_GENESIS_LOCALNET: &[u8] = b"11111111111111111111111111111111";
pub const CLUSTER_GENESIS_DEVNET: &[u8] = b"EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
pub const CLUSTER_GENESIS_MAINNET_BETA: &[u8] = b"5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";

#[cfg(all(feature = "cluster-mainnet-beta", not(feature = "cluster-localnet"), not(feature = "cluster-devnet")))]
pub const CLUSTER_NAME: &str = "mainnet-beta";
#[cfg(all(feature = "cluster-mainnet-beta", not(feature = "cluster-localnet"), not(feature = "cluster-devnet")))]
pub const CLUSTER_GENESIS_HASH: &[u8] = CLUSTER_GENESIS_MAINNET_BETA;

#[cfg(all(feature = "cluster-devnet", not(feature = "cluster-localnet"), not(feature = "cluster-mainnet-beta")))]
pub const CLUSTER_NAME: &str = "devnet";
#[cfg(all(feature = "cluster-devnet", not(feature = "cluster-localnet"), not(feature = "cluster-mainnet-beta")))]
pub const CLUSTER_GENESIS_HASH: &[u8] = CLUSTER_GENESIS_DEVNET;

#[cfg(all(feature = "cluster-localnet", not(feature = "cluster-devnet"), not(feature = "cluster-mainnet-beta")))]
pub const CLUSTER_NAME: &str = "localnet";
#[cfg(all(feature = "cluster-localnet", not(feature = "cluster-devnet"), not(feature = "cluster-mainnet-beta")))]
pub const CLUSTER_GENESIS_HASH: &[u8] = CLUSTER_GENESIS_LOCALNET;

/// Default pool program ID (matches Mollusk harness `[0x9e; 32]`; the on-chain
/// verifier binds its actual runtime `pid` in `setup::advance_with_queries_for`).
pub const POOL_PROGRAM_ID: [u8; 32] = [0x9e; 32];

/// Security suite id bound into the Fiat-Shamir transcript and prover RNG seed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecuritySuite {
    T128 = 1,
    T192 = 2,
}
impl SecuritySuite {
    pub const fn tag(self) -> &'static [u8] {
        match self {
            Self::T128 => b"T128",
            Self::T192 => b"T192",
        }
    }
    pub const fn from_queries(num_queries: usize) -> Option<Self> {
        match num_queries {
            28 => Some(Self::T128),
            42 => Some(Self::T192),
            _ => None,
        }
    }
}

/// Lowercase ASCII hex encoding of a 32-byte program ID.
pub const fn hex32(id: &[u8; 32]) -> [u8; 64] {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = [0u8; 64];
    let mut i = 0;
    while i < 32 {
        out[2 * i] = HEX[(id[i] >> 4) as usize];
        out[2 * i + 1] = HEX[(id[i] & 0x0f) as usize];
        i += 1;
    }
    out
}

/// Production pool domain separator absorbed into the challenger before anything else:
///   `QPOOL/v1|<T128|T192>|SOL|fee0|pid=<64-hex>|gen=<cluster-genesis-base58>`
/// Binds protocol/version, security suite id, asset, fee0, pool program id, and cluster genesis hash.
pub fn pool_dom_for(suite: SecuritySuite, program_id: &[u8; 32], cluster_genesis: &[u8]) -> Vec<u8> {
    let hex = hex32(program_id);
    let mut out = Vec::with_capacity(
        PROTOCOL_VERSION.len() + 1 + suite.tag().len() + 1 + ASSET_TAG.len() + 1
        + FEE_TAG.len() + 5 + hex.len() + 5 + cluster_genesis.len()
    );
    out.extend_from_slice(PROTOCOL_VERSION);
    out.push(b'|');
    out.extend_from_slice(suite.tag());
    out.push(b'|');
    out.extend_from_slice(ASSET_TAG);
    out.push(b'|');
    out.extend_from_slice(FEE_TAG);
    out.extend_from_slice(b"|pid=");
    out.extend_from_slice(&hex);
    out.extend_from_slice(b"|gen=");
    out.extend_from_slice(cluster_genesis);
    out
}

/// Production pool domain separator for the active build-time cluster and `POOL_PROGRAM_ID`.
pub fn pool_dom(suite: SecuritySuite) -> Vec<u8> {
    pool_dom_for(suite, &POOL_PROGRAM_ID, CLUSTER_GENESIS_HASH)
}

/// P3: the verifier's RNG type. It carries no state and panics on any draw, so a config built with it
/// can verify but can never produce salts or masks (a prover built on it aborts at the first draw).
#[derive(Clone, Copy, Debug, Default)]
pub struct VerifierRng;
impl TryRng for VerifierRng {
    type Error = core::convert::Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        panic!("VerifierRng: the verifier must never draw randomness")
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        panic!("VerifierRng: the verifier must never draw randomness")
    }
    fn try_fill_bytes(&mut self, _: &mut [u8]) -> Result<(), Self::Error> {
        panic!("VerifierRng: the verifier must never draw randomness")
    }
}
impl TryCryptoRng for VerifierRng {}
impl SeedableRng for VerifierRng {
    type Seed = [u8; 0];
    fn from_seed(_: [u8; 0]) -> Self {
        VerifierRng
    }
}

/// P2: prover seed = SHA-256("QPOOL/v1/PRV" | POOL_DOM | os_rand | statement_digest | witness_blinding).
/// statement_digest = SHA-256 of the public values (root, N, recipient limbs, mode) as u64 LE.
/// witness_blinding = SHA-256("QPOOL/v1/WIT" | sk | nk | r | v_in | index | siblings), limbs as canonical u64 LE. A zero os_rand
/// does not make the salt public: the note secret is in the seed. See P2-SEED.md.
/// Salt and mask RNGs are keyed by SHA-256(prove_seed | "SALT") and SHA-256(prove_seed | "MASK").
pub fn statement_digest(pis_u64: &[u64]) -> [u8; 32] {
    let b: Vec<u8> = pis_u64.iter().flat_map(|x| x.to_le_bytes()).collect();
    SolSha256.hash_iter_slices([b"QPOOL/v1/STMT".as_slice(), b.as_slice()])
}
/// Canonical little-endian note binding. Each field limb is its canonical u64.
/// KoalaBear fits in 31 bits; Goldilocks needs the full u64. Fixed-length, so the tag is unambiguous.
#[cfg(not(target_os = "solana"))]
pub fn witness_blinding<F: p3_field::PrimeField64, const D: usize>(
    sk: &[F; D], nk: &[F; D], r: &[F; D], v_in: u64, index: u32, siblings: &[[F; D]],
) -> [u8; 32] {
    let mut raw = Vec::with_capacity((3 + siblings.len()) * D * 8 + 12);
    for limb in sk.iter().chain(nk.iter()).chain(r.iter()) {
        raw.extend_from_slice(&limb.as_canonical_u64().to_le_bytes());
    }
    raw.extend_from_slice(&v_in.to_le_bytes());
    raw.extend_from_slice(&index.to_le_bytes());
    for row in siblings {
        for limb in row.iter() {
            raw.extend_from_slice(&limb.as_canonical_u64().to_le_bytes());
        }
    }
    SolSha256.hash_iter_slices([b"QPOOL/v1/WIT".as_slice(), raw.as_slice()])
}
#[cfg(not(target_os = "solana"))]
pub fn prover_rngs_with_domain(
    suite: SecuritySuite,
    program_id: &[u8; 32],
    cluster_genesis: &[u8],
    os_rand: &[u8; 32],
    statement_digest: &[u8; 32],
    witness_blinding: &[u8; 32],
) -> (StdRng, StdRng) {
    let dom = pool_dom_for(suite, program_id, cluster_genesis);
    let seed = SolSha256.hash_iter_slices([
        b"QPOOL/v1/PRV".as_slice(), dom.as_slice(), os_rand.as_slice(), statement_digest.as_slice(), witness_blinding.as_slice(),
    ]);
    let salt = SolSha256.hash_iter_slices([seed.as_slice(), b"SALT".as_slice()]);
    let mask = SolSha256.hash_iter_slices([seed.as_slice(), b"MASK".as_slice()]);
    (StdRng::from_seed(salt), StdRng::from_seed(mask))
}
#[cfg(not(target_os = "solana"))]
pub fn prover_rngs_for(suite: SecuritySuite, os_rand: &[u8; 32], statement_digest: &[u8; 32], witness_blinding: &[u8; 32]) -> (StdRng, StdRng) {
    prover_rngs_with_domain(suite, &POOL_PROGRAM_ID, CLUSTER_GENESIS_HASH, os_rand, statement_digest, witness_blinding)
}
#[cfg(not(target_os = "solana"))]
pub fn prover_rngs(os_rand: &[u8; 32], statement_digest: &[u8; 32], witness_blinding: &[u8; 32]) -> (StdRng, StdRng) {
    prover_rngs_for(SecuritySuite::T192, os_rand, statement_digest, witness_blinding)
}

macro_rules! target_cfg {
    ($m:ident, $val:ty, $deg:literal, $salt:literal, $chal:ident, $ll:ty, $w:literal, $sd:literal, $hf:literal, $pr:literal, $d:literal,
     $log_blowup:literal, $queries:literal, $arity:literal, $final:literal, $height:literal, $lqc:literal) => {
        pub mod $m {
            use super::*;
            pub type Val = $val;
            pub type Challenge = BinomialExtensionField<Val, $deg>;
            pub type ValMmcsOf<R> = MerkleTreeHidingMmcs<Val, u8, FieldHash, Compress, R, 2, 32, $salt>;
            pub type ChallengeMmcsOf<R> = ExtensionMmcs<Val, Challenge, ValMmcsOf<R>>;
            pub type Challenger = $chal<Val, HashChallenger<u8, SolSha256, 32>>;
            pub type PcsOf<R> = HidingFriPcs<Val, Dft<Val>, ValMmcsOf<R>, ChallengeMmcsOf<R>, R>;
            pub type ConfigOf<R> = StarkConfig<PcsOf<R>, Challenge, Challenger>;
            /// Prover side: RNGs only from `prover_rngs` (OS entropy, the statement, and the note binding).
            #[cfg(not(target_os = "solana"))]
            pub type ProverConfig = ConfigOf<StdRng>;
            /// Verifier side: no RNG at all (P3).
            pub type VerifierConfig = ConfigOf<VerifierRng>;
            pub type LL = $ll;
            pub type Air = crate::narrow::NarrowAir<Val, $ll, $w, $sd, $hf, $pr, $d>;
            #[cfg(not(target_os = "solana"))]
            pub type ProverProof = p3_uni_stark::Proof<ProverConfig>;
            pub type Proof = p3_uni_stark::Proof<VerifierConfig>;
            pub const WIDTH: usize = $w;
            pub const DIGEST: usize = $d;
            pub const HALF_FULL: usize = $hf;
            pub const PARTIAL: usize = $pr;
            pub const SBOX_DEGREE: u64 = $sd;
            pub const LOG_BLOWUP: usize = $log_blowup;
            pub const NUM_QUERIES: usize = $queries;
            pub const LOG_ARITY: usize = $arity;
            pub const LOG_FINAL: usize = $final;
            pub const HEIGHT: usize = $height;
            pub const EXT_DEGREE: usize = $deg;
            pub const SALT_ELEMS: usize = $salt;
            /// Verifier-key constant: log2 of the quotient chunk count before the ZK doubling (checked by the prover
            /// against Plonky3's symbolic analysis on every run).
            pub const LOG_QUOTIENT_CHUNKS: usize = $lqc;

            pub fn fri_params_with_queries<M>(mmcs: M, log_arity: usize, log_final: usize, num_queries: usize) -> FriParameters<M> {
                FriParameters {
                    log_blowup: LOG_BLOWUP,
                    log_final_poly_len: log_final,
                    max_log_arity: log_arity,
                    num_queries,
                    batch_proof_of_work_bits: 0,
                    commit_proof_of_work_bits: 0,
                    query_proof_of_work_bits: 0,
                    mmcs,
                }
            }

            pub fn fri_params<M>(mmcs: M, log_arity: usize, log_final: usize) -> FriParameters<M> {
                fri_params_with_queries(mmcs, log_arity, log_final, NUM_QUERIES)
            }

            /// `fri_salt_rng` = None forks the input-tree salt RNG (prover, as Plonky3 does); the verifier passes its own
            /// RNG-free instance because forking draws from the RNG.
            fn try_config_with_domain<R>(
                salt_rng: R,
                fri_salt_rng: Option<R>,
                mask_rng: R,
                log_arity: usize,
                log_final: usize,
                num_queries: usize,
                program_id: &[u8; 32],
                cluster_genesis: &[u8],
            ) -> Result<ConfigOf<R>, &'static str>
            where
                R: rand::CryptoRng + SeedableRng + Send + Sync,
            {
                let suite = SecuritySuite::from_queries(num_queries).ok_or("unknown query count")?;
                let val_mmcs = ValMmcsOf::<R>::new(FieldHash::new(SolSha256), Compress::new(SolSha256), 0, salt_rng);
                let challenge_mmcs = ChallengeMmcsOf::<R>::new(match fri_salt_rng {
                    None => val_mmcs.clone(),
                    Some(r) => ValMmcsOf::<R>::new(FieldHash::new(SolSha256), Compress::new(SolSha256), 0, r),
                });
                let pcs = PcsOf::<R>::new(Dft::<Val>::default(), val_mmcs, fri_params_with_queries(challenge_mmcs, log_arity, log_final, num_queries), $deg, mask_rng);
                let mut challenger = Challenger::from_hasher(Vec::new(), SolSha256);
                use p3_challenger::CanObserve;
                for b in pool_dom_for(suite, program_id, cluster_genesis) {
                    challenger.observe(Val::new(b as _));
                }
                Ok(ConfigOf::<R>::new(pcs, challenger))
            }

            /// The only prover constructor: OS randomness, the statement digest, and the note binding (P2),
            /// with an explicit deployment domain `(program_id, cluster_genesis)` (A-D1).
            #[cfg(not(target_os = "solana"))]
            pub fn try_prover_config_with_domain(
                os_rand: &[u8; 32],
                statement_digest: &[u8; 32],
                witness_blinding: &[u8; 32],
                log_arity: usize,
                log_final: usize,
                num_queries: usize,
                program_id: &[u8; 32],
                cluster_genesis: &[u8],
            ) -> Result<ProverConfig, &'static str> {
                let suite = SecuritySuite::from_queries(num_queries).ok_or("unknown query count")?;
                let (salt, mask) = prover_rngs_with_domain(suite, program_id, cluster_genesis, os_rand, statement_digest, witness_blinding);
                try_config_with_domain(salt, None, mask, log_arity, log_final, num_queries, program_id, cluster_genesis)
            }

            #[cfg(not(target_os = "solana"))]
            pub fn try_prover_config_with_queries(os_rand: &[u8; 32], statement_digest: &[u8; 32], witness_blinding: &[u8; 32], log_arity: usize, log_final: usize, num_queries: usize) -> Result<ProverConfig, &'static str> {
                try_prover_config_with_domain(os_rand, statement_digest, witness_blinding, log_arity, log_final, num_queries, &POOL_PROGRAM_ID, CLUSTER_GENESIS_HASH)
            }

            #[cfg(not(target_os = "solana"))]
            pub fn prover_config_with_queries(os_rand: &[u8; 32], statement_digest: &[u8; 32], witness_blinding: &[u8; 32], log_arity: usize, log_final: usize, num_queries: usize) -> ProverConfig {
                try_prover_config_with_queries(os_rand, statement_digest, witness_blinding, log_arity, log_final, num_queries)
                    .expect("unknown query count")
            }

            #[cfg(not(target_os = "solana"))]
            pub fn prover_config(os_rand: &[u8; 32], statement_digest: &[u8; 32], witness_blinding: &[u8; 32], log_arity: usize, log_final: usize) -> ProverConfig {
                prover_config_with_queries(os_rand, statement_digest, witness_blinding, log_arity, log_final, NUM_QUERIES)
            }

            /// Verifier constructor with explicit deployment domain (P3, A-D1).
            pub fn try_verifier_config_with_domain(
                log_arity: usize,
                log_final: usize,
                num_queries: usize,
                program_id: &[u8; 32],
                cluster_genesis: &[u8],
            ) -> Result<VerifierConfig, &'static str> {
                try_config_with_domain(VerifierRng, Some(VerifierRng), VerifierRng, log_arity, log_final, num_queries, program_id, cluster_genesis)
            }

            /// Verifier constructor: takes no randomness (P3).
            pub fn try_verifier_config_with_queries(log_arity: usize, log_final: usize, num_queries: usize) -> Result<VerifierConfig, &'static str> {
                try_verifier_config_with_domain(log_arity, log_final, num_queries, &POOL_PROGRAM_ID, CLUSTER_GENESIS_HASH)
            }

            pub fn verifier_config_with_queries(log_arity: usize, log_final: usize, num_queries: usize) -> VerifierConfig {
                try_verifier_config_with_queries(log_arity, log_final, num_queries).expect("unknown query count")
            }

            pub fn verifier_config(log_arity: usize, log_final: usize) -> VerifierConfig {
                verifier_config_with_queries(log_arity, log_final, NUM_QUERIES)
            }

            /// Production Grain-LFSR round constants for KoalaBear (t=24, alpha=3, R_F=12, R_P=46);
            /// Goldilocks exploration constants for width 8.
            pub fn round_constants() -> ([[Val; $w]; $hf], [Val; $pr], [[Val; $w]; $hf]) {
                use p3_field::PrimeCharacteristicRing;
                let b=core::array::from_fn(|r|core::array::from_fn(|c|Val::from_u64(if $w==24 {crate::constants::KB_BEGIN[r][c]} else {crate::constants::GL_BEGIN[r][c]})));
                let p=core::array::from_fn(|r|Val::from_u64(if $w==24 {crate::constants::KB_PART[r]} else {crate::constants::GL_PART[r]}));
                let e=core::array::from_fn(|r|core::array::from_fn(|c|Val::from_u64(if $w==24 {crate::constants::KB_END[r][c]} else {crate::constants::GL_END[r][c]})));
                (b, p, e)
            }

            pub fn air() -> Air {
                let (b, p, e) = round_constants();
                Air::new(b, p, e, HEIGHT)
            }
        }
    };
}

// T128-proven (sheet section 2.1): KoalaBear^8, blowup 2^10, 28 queries, arity 4, final poly 32,
// Poseidon2 width 24, x^3, conservative rounds R_F = 12, R_P = 46; digest 9 elements; salts 9 elements (279 bit).
#[cfg(feature = "t128")]
target_cfg!(t128, p3_koala_bear::KoalaBear, 8, 9, SerializingChallenger32,
    p3_koala_bear::GenericPoseidon2LinearLayersKoalaBear, 24, 3, 6, 46, 9, 10, 28, 2, 5, 2048, 2);

// T256 vault-equivalent (sheet section 3.4): Goldilocks^5, blowup 2^12, 45 queries, arity 4, final poly 32,
// Poseidon2 width 8, x^7, R_F = 12, R_P = 44; digest 4 elements (256 bit); salts 4 elements (256 bit).
#[cfg(feature = "t256")]
target_cfg!(t256, p3_goldilocks::Goldilocks, 5, 4, SerializingChallenger64,
    p3_goldilocks::GenericPoseidon2LinearLayersGoldilocks, 8, 7, 6, 44, 4, 12, 45, 2, 5, 4096, 2);

// Round-two experiments; these are proposals, not production parameter sets.
#[cfg(feature = "t128s8")]
target_cfg!(t128s8, p3_koala_bear::KoalaBear, 8, 8, SerializingChallenger32,
    p3_koala_bear::GenericPoseidon2LinearLayersKoalaBear, 24, 3, 6, 46, 9, 10, 28, 3, 7, 2048, 2);
#[cfg(feature = "t128d8")]
target_cfg!(t128d8, p3_koala_bear::KoalaBear, 8, 9, SerializingChallenger32,
    p3_koala_bear::GenericPoseidon2LinearLayersKoalaBear, 24, 3, 6, 46, 8, 10, 28, 3, 7, 2048, 2);
#[cfg(feature = "t128b8")]
target_cfg!(t128b8, p3_koala_bear::KoalaBear, 8, 9, SerializingChallenger32,
    p3_koala_bear::GenericPoseidon2LinearLayersKoalaBear, 24, 3, 6, 46, 9, 8, 36, 3, 7, 2048, 2);
#[cfg(feature = "t128b9")]
target_cfg!(t128b9, p3_koala_bear::KoalaBear, 8, 9, SerializingChallenger32,
    p3_koala_bear::GenericPoseidon2LinearLayersKoalaBear, 24, 3, 6, 46, 9, 9, 32, 3, 7, 2048, 2);

#[cfg(test)]
mod seed_tests {
    use super::*;
    use rand::Rng;
    #[test]
    fn p2_statement_digest_vector_and_rng_binding() {
        let d = statement_digest(&[0, 1, u64::MAX]);
        assert_eq!(d, [209, 23, 26, 19, 124, 159, 11, 75, 37, 231, 21, 155, 250, 36, 17, 177, 187, 215, 75, 186, 172, 164, 48, 60, 81, 185, 140, 242, 52, 139, 161, 147]);
        let os = [42; 32];
        let wit = [9u8; 32];
        let streams = |digest: &[u8;32]| {
            let (mut salt, mut mask) = prover_rngs(&os, digest, &wit);
            let mut s = [0;32]; let mut m = [0;32];
            salt.fill_bytes(&mut s); mask.fill_bytes(&mut m); (s,m)
        };
        let first = streams(&d);
        assert_eq!(first, streams(&d));
        assert_ne!(first.0, first.1);
        for i in 0..3 {
            let mut p = [0,1,u64::MAX]; p[i] ^= 1;
            let changed = streams(&statement_digest(&p));
            assert_ne!(first.0, changed.0, "salt RNG ignores statement field");
            assert_ne!(first.1, changed.1, "mask RNG ignores statement field");
        }
    }

    /// A zero os_rand must not make the blinding public. Dropping the witness term makes this fail.
    #[test]
    fn zero_os_rand_still_binds_the_note() {
        use p3_field::PrimeCharacteristicRing;
        use p3_koala_bear::KoalaBear;
        let os = [0u8; 32];
        let d = statement_digest(&[0, 1, u64::MAX]);
        let z = [KoalaBear::ZERO; 9];
        let sibs = [[KoalaBear::ZERO; 9]; 20];
        let mut sk = z;
        sk[0] = KoalaBear::ONE;
        let note_a = witness_blinding(&z, &z, &z, 0, 0, &sibs);
        let note_b = witness_blinding(&sk, &z, &z, 0, 0, &sibs);
        let note_amt = witness_blinding(&z, &z, &z, 1, 0, &sibs);
        let mut sibs_b = sibs;
        sibs_b[0][0] = KoalaBear::ONE;
        let note_path = witness_blinding(&z, &z, &z, 0, 0, &sibs_b);
        assert_ne!(note_a, note_b);
        assert_ne!(note_a, note_amt);
        assert_ne!(note_a, note_path);
        let streams = |b: &[u8; 32]| {
            let (mut salt, mut mask) = prover_rngs(&os, &d, b);
            let mut s = [0u8; 32];
            let mut m = [0u8; 32];
            salt.fill_bytes(&mut s);
            mask.fill_bytes(&mut m);
            (s, m)
        };
        let a = streams(&note_a);
        let b = streams(&note_b);
        assert_ne!(a.0, b.0, "salt ignores the note when os_rand is zero");
        assert_ne!(a.1, b.1, "mask ignores the note when os_rand is zero");
        assert_ne!(a.0, streams(&note_amt).0, "salt ignores the note amount");
        assert_ne!(a.0, streams(&note_path).0, "salt ignores the note path");
        assert_eq!(a, streams(&note_a), "same note and os_rand must repeat");
    }
}

// Extra salt restores the salt-only multi-target privacy margin on the tall trace.
#[cfg(feature = "t128s10")]
target_cfg!(t128s10, p3_koala_bear::KoalaBear, 8, 10, SerializingChallenger32,
    p3_koala_bear::GenericPoseidon2LinearLayersKoalaBear, 24, 3, 6, 46, 9, 10, 28, 3, 7, 2048, 2);
#[cfg(feature = "t128s10")]
const _: () = assert!(2 * t128s10::HALF_FULL == 12 && t128s10::PARTIAL == 46);
#[cfg(feature = "t128")]
const _: () = assert!(2 * t128::HALF_FULL == 12 && t128::PARTIAL == 46);
// Secure two-permutation T256: taller trace; memory must be remeasured.
#[cfg(feature = "t256b10")]
target_cfg!(t256b10, p3_goldilocks::Goldilocks, 5, 5, SerializingChallenger64,
    p3_goldilocks::GenericPoseidon2LinearLayersGoldilocks, 8, 7, 6, 44, 4, 10, 54, 3, 7, 4096, 2);

#[cfg(test)]
mod compression_tests {
    use super::*;
    #[test]
    fn sha_compression_matches_library_adapter() {
        let old=p3_symmetric::CompressionFunctionFromHasher::<SolSha256,2,32>::new(SolSha256);
        for i in 0..256u16 {
            let input=core::array::from_fn(|r|core::array::from_fn(|c|(i as u8).wrapping_mul(37).wrapping_add((r*32+c) as u8)));
            assert_eq!(Compress.compress(input),old.compress(input));
        }
    }
}

#[cfg(test)]
mod constant_tests {
    use super::*;
    use p3_field::{PrimeCharacteristicRing, PrimeField32};
    use rand::RngExt;

    struct GrainLfsr([u8; 80]);
    impl GrainLfsr {
        fn new(n: u32, t: u32, r_f: u32, r_p: u32) -> Self {
            let mut s = [0u8; 80];
            let mut put = |off: usize, val: u32, width: usize| {
                for i in 0..width {
                    s[off + i] = ((val >> (width - 1 - i)) & 1) as u8;
                }
            };
            put(0, 1, 2);   // field_type = 1 (GF(p))
            put(2, 0, 4);   // sbox = 0 (x^alpha)
            put(6, n, 12);
            put(18, t, 12);
            put(30, r_f, 10);
            put(40, r_p, 10);
            for b in &mut s[50..80] { *b = 1; }
            let mut g = Self(s);
            for _ in 0..160 { g.clock(); }
            g
        }
        fn clock(&mut self) -> u8 {
            let b = self.0[0] ^ self.0[13] ^ self.0[23] ^ self.0[38] ^ self.0[51] ^ self.0[62];
            self.0.copy_within(1..80, 0);
            self.0[79] = b;
            b
        }
        fn next_bit(&mut self) -> u8 {
            loop {
                let a = self.clock();
                let b = self.clock();
                if a == 1 { return b; }
            }
        }
        fn next_field_u32(&mut self, n: usize, p: u32) -> u32 {
            loop {
                let mut v = 0u32;
                for _ in 0..n { v = (v << 1) | (self.next_bit() as u32); }
                if v < p { return v; }
            }
        }
    }

    #[test]
    fn koalabear_constants_match_grain_lfsr_and_reject_prototype_rng() {
        use crate::t128s10::*;
        let p = Val::ORDER_U32;
        assert_eq!(p, (1u32 << 31) - (1u32 << 24) + 1);
        let mut g = GrainLfsr::new(31, WIDTH as u32, (2 * HALF_FULL) as u32, PARTIAL as u32);
        let exp_b: [[Val; WIDTH]; HALF_FULL] = core::array::from_fn(|_| core::array::from_fn(|_| Val::from_u32(g.next_field_u32(31, p))));
        let exp_p: [Val; PARTIAL] = core::array::from_fn(|_| Val::from_u32(g.next_field_u32(31, p)));
        let exp_e: [[Val; WIDTH]; HALF_FULL] = core::array::from_fn(|_| core::array::from_fn(|_| Val::from_u32(g.next_field_u32(31, p))));
        let got = round_constants();
        assert_eq!(got, (exp_b, exp_p, exp_e), "KoalaBear round constants do not match Grain-LFSR");

        // Ensure old StdRng prototype constants are no longer used.
        let mut rng = StdRng::seed_from_u64(0x5150_0001);
        let proto_b: [[Val; WIDTH]; HALF_FULL] = core::array::from_fn(|_| rng.random());
        assert_ne!(got.0, proto_b, "prototype StdRng constants still active");
    }

    #[test]
    fn t256_exploration_constants_unchanged() {
        use crate::t256b10::*;
        let mut rng = StdRng::seed_from_u64(0x5150_0001);
        let b: [[Val; WIDTH]; HALF_FULL] = core::array::from_fn(|_| rng.random());
        let p: [Val; PARTIAL] = core::array::from_fn(|_| rng.random());
        let e: [[Val; WIDTH]; HALF_FULL] = core::array::from_fn(|_| rng.random());
        assert_eq!(round_constants(), (b, p, e));
    }
}

#[cfg(test)]
mod domain_separation_tests {
    extern crate std;
    use super::*;
    use alloc::collections::BTreeSet;
    use p3_challenger::{CanObserve, CanSample};
    use p3_field::{PrimeCharacteristicRing, PrimeField32};
    use rand::Rng;

    #[test]
    fn production_pool_dom_binding_and_pairwise_disjointness() {
        let pid_a = POOL_PROGRAM_ID;
        let mut pid_b = POOL_PROGRAM_ID;
        pid_b[31] ^= 1;
        let clusters = [
            CLUSTER_GENESIS_LOCALNET,
            CLUSTER_GENESIS_DEVNET,
            CLUSTER_GENESIS_MAINNET_BETA,
        ];
        let suites = [SecuritySuite::T128, SecuritySuite::T192];

        // 1. All (suite, program_id, cluster) domain separators are pairwise disjoint and well-formed.
        let mut doms: BTreeSet<Vec<u8>> = BTreeSet::new();
        for &suite in &suites {
            for &pid in &[pid_a, pid_b] {
                for &genesis in &clusters {
                    let dom = pool_dom_for(suite, &pid, genesis);
                    let s = core::str::from_utf8(&dom).expect("ASCII domain separator");
                    assert!(s.starts_with("QPOOL/v1|"), "missing protocol/version");
                    assert!(s.contains("|fee0|"), "missing fee0 tag");
                    assert!(!s.contains("prototype"), "stale prototype tag present");
                    assert!(!s.contains("500000000"), "stale fixed amount present");
                    assert!(s.contains(core::str::from_utf8(suite.tag()).unwrap()), "missing suite tag");
                    assert!(s.contains(core::str::from_utf8(genesis).unwrap()), "missing cluster genesis");
                    assert!(doms.insert(dom), "duplicate pool_dom across (suite, pid, cluster)");
                }
            }
        }
        assert_eq!(doms.len(), suites.len() * 2 * clusters.len());

        // 2. All transcript / prover-RNG / statement / nullifier byte domain tags are pairwise disjoint.
        let byte_domains: Vec<Vec<u8>> = alloc::vec![
            pool_dom(SecuritySuite::T128),
            pool_dom(SecuritySuite::T192),
            b"QPOOL/v1/STMT".to_vec(),
            b"QPOOL/v1/PRV".to_vec(),
            b"QPOOL/v1/WIT".to_vec(),
            b"SALT".to_vec(),
            b"MASK".to_vec(),
            b"nullifier".to_vec(),
        ];
        let mut byte_set: BTreeSet<Vec<u8>> = BTreeSet::new();
        for d in &byte_domains {
            assert!(byte_set.insert(d.clone()), "colliding byte domain tag");
        }
        assert_eq!(byte_set.len(), byte_domains.len());

        // 3. Prover RNGs differ between T128 and T192 for identical (os_rand, statement_digest).
        let os = [7u8; 32];
        let sd = statement_digest(&[1, 2, 3]);
        let wit = [1u8; 32];
        let (mut s128, mut m128) = prover_rngs_for(SecuritySuite::T128, &os, &sd, &wit);
        let (mut s192, mut m192) = prover_rngs_for(SecuritySuite::T192, &os, &sd, &wit);
        let (mut b1, mut b2, mut b3, mut b4) = ([0u8; 32], [0u8; 32], [0u8; 32], [0u8; 32]);
        s128.fill_bytes(&mut b1);
        m128.fill_bytes(&mut b2);
        s192.fill_bytes(&mut b3);
        m192.fill_bytes(&mut b4);
        assert_eq!(BTreeSet::from([b1, b2, b3, b4]).len(), 4, "prover RNG streams collided across suites");

        // 4. Fiat-Shamir challenger outputs differ across suite, program_id, and cluster genesis.
        let sample_for = |suite: SecuritySuite, pid: &[u8; 32], genesis: &[u8]| -> crate::t128s10::Challenge {
            let mut ch = crate::checkpoint::Saved::default();
            for b in pool_dom_for(suite, pid, genesis) {
                ch.observe(crate::t128s10::Val::from_u64(b as u64));
            }
            ch.sample()
        };
        let mut ch_set = BTreeSet::new();
        for &suite in &suites {
            for &pid in &[pid_a, pid_b] {
                for &genesis in &clusters {
                    let c = sample_for(suite, &pid, genesis);
                    let coeffs: [u32; 8] = core::array::from_fn(|i| {
                        p3_field::BasedVectorSpace::<crate::t128s10::Val>::as_basis_coefficients_slice(&c)[i].as_canonical_u32()
                    });
                    assert!(ch_set.insert(coeffs), "Fiat-Shamir challenge collided across domain parameters");
                }
            }
        }
        assert_eq!(ch_set.len(), suites.len() * 2 * clusters.len());

        // 5. All five Poseidon2 capacity tags (1..=5) and all 20 Merkle level tags (16..=35) are pairwise disjoint.
        type KbAir = crate::t128s10::Air;
        let t_ak = KbAir::tag(0).as_canonical_u32();
        let t_nf = KbAir::tag(1).as_canonical_u32();
        let t_t = KbAir::tag(2).as_canonical_u32();
        let t_pre = KbAir::tag(3).as_canonical_u32();
        let t_cout = KbAir::tag(4).as_canonical_u32();
        let t_cin = KbAir::tag(5).as_canonical_u32();
        assert_eq!(t_cout, t_cin, "C_out and C_in must share note commitment tag 5");
        assert_eq!(t_cout, 5);
        let mut cap_tags: BTreeSet<u32> = BTreeSet::from([t_ak, t_nf, t_t, t_pre, t_cout]);
        assert_eq!(cap_tags.len(), 5, "the 5 note/key/nullifier capacity tags must be pairwise disjoint");
        for lvl in 0..crate::air::DEPTH {
            let mt = KbAir::tag(6 + lvl).as_canonical_u32();
            assert_ne!(mt, 0, "Merkle tag must be non-zero");
            assert!(cap_tags.insert(mt), "Merkle level {lvl} tag collided with another capacity tag");
        }
        assert_eq!(cap_tags.len(), 5 + crate::air::DEPTH);
        assert!(!cap_tags.contains(&0), "capacity tag 0 is reserved for padding");
    }

    #[test]
    fn unknown_query_count_rejected() {
        let z = [0u8; 32];
        for bad in [0usize, 1, 27, 29, 41, 43, 64] {
            assert_eq!(crate::t128s10::try_prover_config_with_queries(&z, &z, &z, 3, 7, bad).err(), Some("unknown query count"));
            assert_eq!(crate::t128s10::try_verifier_config_with_queries(3, 7, bad).err(), Some("unknown query count"));
        }
        assert!(crate::t128s10::try_prover_config_with_queries(&z, &z, &z, 3, 7, 28).is_ok());
        assert!(crate::t128s10::try_prover_config_with_queries(&z, &z, &z, 3, 7, 42).is_ok());
        assert!(crate::t128s10::try_verifier_config_with_queries(3, 7, 28).is_ok());
        assert!(crate::t128s10::try_verifier_config_with_queries(3, 7, 42).is_ok());
    }

    #[test]
    fn explicit_domain_separates_prover_rngs() {
        let os = [3u8; 32];
        let sd = statement_digest(&[7, 8, 9]);
        let wit = [4u8; 32];
        let pid_a = [0x11u8; 32];
        let pid_b = [0x22u8; 32];
        let (mut sa, mut ma) = prover_rngs_with_domain(SecuritySuite::T192, &pid_a, CLUSTER_GENESIS_LOCALNET, &os, &sd, &wit);
        let (mut sb, mut mb) = prover_rngs_with_domain(SecuritySuite::T192, &pid_b, CLUSTER_GENESIS_LOCALNET, &os, &sd, &wit);
        let (mut sc, mut mc) = prover_rngs_with_domain(SecuritySuite::T192, &pid_a, CLUSTER_GENESIS_DEVNET, &os, &sd, &wit);
        let (mut a1, mut b1, mut c1, mut a2, mut b2, mut c2) = ([0u8; 32], [0u8; 32], [0u8; 32], [0u8; 32], [0u8; 32], [0u8; 32]);
        sa.fill_bytes(&mut a1); sb.fill_bytes(&mut b1); sc.fill_bytes(&mut c1);
        ma.fill_bytes(&mut a2); mb.fill_bytes(&mut b2); mc.fill_bytes(&mut c2);
        assert_ne!(a1, b1, "different program id must change salt rng");
        assert_ne!(a2, b2, "different program id must change mask rng");
        assert_ne!(a1, c1, "different cluster genesis must change salt rng");
        assert_ne!(a2, c2, "different cluster genesis must change mask rng");
    }
}

/// Reduced copy of reviewer-verifier `security_k`: library `k` and the T192 BCHKS25 term.
/// It does not recount k from a proof, call `proven_security_report`, or search the composite margin.
#[cfg(test)]
mod security_k {
    use p3_air::symbolic::AirLayout;
    use p3_field::coset::TwoAdicMultiplicativeCoset;
    use p3_field::{PrimeCharacteristicRing, PrimeField64};
    use p3_security::fri::FriRegime;
    use p3_uni_stark::{GrindingSites, OpeningShape, StarkSecurityParams};
    use crate::t128s10::*;

    fn modulus_bits() -> usize {
        (8.0 * (Val::ORDER_U64 as f64).log2()).floor() as usize
    }

    #[test]
    fn batched_openings_k_and_t192_term() {
        let air = air();
        for nq in [28usize, 42] {
            let fri = FriRegime {
                log_blowup: LOG_BLOWUP,
                num_queries: nq,
                log_final_poly_len: LOG_FINAL,
                max_log_arity: LOG_ARITY,
                commit_pow_bits: 0,
                query_pow_bits: 0,
            };
            let pl = StarkSecurityParams::from_air::<Val, Challenge, _>(
                fri, &air, AirLayout::from_air::<Val>(&air),
                TwoAdicMultiplicativeCoset::new(Val::ONE, 11).unwrap(),
                modulus_bits(), 256, 2, OpeningShape::hiding(EXT_DEGREE), GrindingSites::NONE,
            );
            assert_eq!(pl.num_batched_functions, 246, "k changed");
        }
        let kc = 246usize;
        let exact_const = 8.0 * (Val::ORDER_U64 as f64).log2()
            - (2.0 * 3.5f64.powi(5) * 2f64.powi(22) * 2f64.powi(15) / 3.0).log2();
        let bits = exact_const - ((kc - 1) as f64).log2();
        let kmax = 2f64.powf(exact_const - 192.0).floor() as usize;
        assert_eq!(kmax, 1406, "T192 BCHKS25 margin moved");
        assert!(bits >= 194.5, "T192 batching term {bits}");
    }
}
