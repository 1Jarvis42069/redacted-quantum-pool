//! Memory-reduced streaming HidingFriPcs for T192 (and general two-adic STARKs).
//!
//! Eliminates the ~3.2 GiB of materialized 2^22-row LDEs, salts, and full Merkle trees by:
//! 1. Storing only the degree-n (4096-row) coset-shifted polynomial coefficients (~3 MiB total).
//! 2. Evaluating the 2^22-row bit-reversed LDE in 1024 independent 4096-row coset-DFT chunks
//!    (~1-2 MiB working set), hashing leaves into a 4096-leaf subtree root, and dropping each chunk.
//! 3. Retaining only the top 1024-leaf Merkle tree (64 KiB) + one saved StdRng state per chunk (140 KiB).
//! 4. Computing FRI's `reduced_openings` chunk-by-chunk (without materializing full LDEs or inv_denoms).
//! 5. Recomputing only the <=42 queried chunks during the FRI query phase and emitting the exact
//!    wire-compatible `PrunedMerklePaths` multiproof accepted by stock `HidingFriPcs::verify` and
//!    the on-chain sBPF prod ELF.

use std::collections::BTreeMap;
use std::marker::PhantomData;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use itertools::Itertools;
use p3_challenger::CanObserve;
use p3_commit::{
    BatchOpening, BatchOpeningRef, CommitmentOpening, Mmcs, OpenedValues, OpeningRequest, Pcs,
    PeriodicLdeTable, PolynomialSpace, UnivariateStarkPcs,
};
use p3_dft::TwoAdicSubgroupDft;
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{
    BasedVectorSpace, ExtensionField, Field, PackedFieldExtension, PackedValue,
    PrimeCharacteristicRing, TwoAdicField, batch_multiplicative_inverse, dot_product,
};
use p3_fri::{
    BatchMultiOpening, FriParameters, FriProof, FriProverError, HidingFriProverError,
    PcsProverTranscript, PcsShape, build_periodic_lde_table_two_adic, prover as fri_prover,
};
#[cfg(not(all(target_arch = "wasm32", target_feature = "atomics")))]
use p3_fri::TwoAdicFriFolding;
use p3_matrix::Matrix;
use p3_matrix::bitrev::BitReversibleMatrix;
use p3_matrix::dense::{DenseMatrix, RowMajorMatrix};
use p3_matrix::horizontally_truncated::HorizontallyTruncated;
use p3_matrix::interpolation::{Interpolate, compute_adjusted_weights};
use p3_maybe_rayon::prelude::*;
use p3_merkle_tree::{MerkleAuthPath, MerkleCap, MerkleTreeError, PrunedMerklePaths};
use p3_symmetric::{CryptographicHasher, PseudoCompressionFunction};
use p3_uni_stark::StarkConfig;
use p3_util::linear_map::LinearMap;
use p3_util::{log2_strict_usize, reverse_bits_len};
use pool_stmt::t128s10::{
    Challenge, ChallengeMmcsOf, Challenger, EXT_DEGREE, LOG_BLOWUP, SALT_ELEMS, Val, ValMmcsOf,
    fri_params_with_queries,
};
use pool_stmt::{Compress, Dft, FieldHash, SecuritySuite, SolSha256, pool_dom_for, prover_rngs_with_domain};
use rand::rngs::StdRng;
use rand::{Rng, RngExt, SeedableRng};
use spin::Mutex;

const CHALLENGE_DIM: usize = <Challenge as BasedVectorSpace<Val>>::DIMENSION;
const _: () = assert!(CHALLENGE_DIM == EXT_DEGREE);

/// Compact prover data for one committed batch of equal-height polynomials.
/// Stores only 4096-row coefficients + 1024-leaf top Merkle tree + 1024 chunk RNG checkpoints.
#[derive(Clone)]
pub struct StreamingCommitmentData {
    /// Coset-shifted coefficients for each matrix in the batch (height = chunk_height = 4096).
    /// Evaluating `dft_batch(zero_pad(coeffs[m], lde_height)).bit_reverse_rows()` reproduces
    /// the exact bit-reversed LDE over `Val::GENERATOR * K`.
    pub coeffs: Vec<RowMajorMatrix<Val>>,
    pub chunk_height: usize,
    pub log_chunk_height: usize,
    pub log_blowup: usize,
    pub lde_height: usize,
    pub num_chunks: usize,
    /// Top Merkle layers over the `num_chunks` subtree roots:
    /// `top_layers[0].len() == num_chunks`, ..., `top_layers.last().unwrap().len() == 1`.
    pub top_layers: Vec<Vec<[u8; 32]>>,
    /// Saved 32-byte salt seed per chunk `c in 0..num_chunks` (32 KiB total).
    pub chunk_seeds: Vec<[u8; 32]>,
    /// Pinned hiding configuration from commitment time; checked on every prover-data entry point.
    num_random_codewords: usize,
    pinned_log_blowup: usize,
    /// Private masks can be opened only once, including across clones.
    opened: Arc<AtomicBool>,
}

impl StreamingCommitmentData {
    pub fn root(&self) -> MerkleCap<Val, [u8; 32]> {
        MerkleCap::new(vec![self.top_layers.last().unwrap()[0]])
    }

    pub fn eval_chunk(&self, dft: &Dft<Val>, mat_idx: usize, chunk_idx: usize) -> RowMajorMatrix<Val> {
        let log_n = self.log_chunk_height + self.log_blowup;
        let omega_n = Val::two_adic_generator(log_n);
        let shift_c = omega_n.exp_u64(reverse_bits_len(chunk_idx, self.log_blowup) as u64);
        dft.coset_dft_batch(self.coeffs[mat_idx].clone(), shift_c)
            .bit_reverse_rows()
            .to_row_major_matrix()
    }
}

/// Evaluates all matrices in a batch for chunk `c`, draws their salts deterministically from
/// `rng`, hashes each leaf row `(mat_0[r] || salt_0[r] || mat_1[r] || salt_1[r] || ...)`,
/// and folds the `chunk_height` leaf digests into a subtree root.
/// If `keep_layers` is true, returns all subtree layers + chunk matrices + salts for opening.
fn build_chunk_subtree(
    dft: &Dft<Val>,
    coeffs: &[RowMajorMatrix<Val>],
    log_chunk_height: usize,
    log_blowup: usize,
    chunk_idx: usize,
    rng: &mut StdRng,
    keep_for_open: bool,
) -> (
    [u8; 32],
    Option<(
        Vec<RowMajorMatrix<Val>>,
        Vec<Vec<[Val; SALT_ELEMS]>>,
        Vec<Vec<[u8; 32]>>,
    )>,
) {
    let chunk_height = 1 << log_chunk_height;
    let log_n = log_chunk_height + log_blowup;
    let omega_n = Val::two_adic_generator(log_n);
    let shift_c = omega_n.exp_u64(reverse_bits_len(chunk_idx, log_blowup) as u64);

    let mats: Vec<RowMajorMatrix<Val>> = coeffs
        .iter()
        .map(|c| {
            dft.coset_dft_batch(c.clone(), shift_c)
                .bit_reverse_rows()
                .to_row_major_matrix()
        })
        .collect();

    let num_mats = mats.len();
    let mut salts: Vec<Vec<[Val; SALT_ELEMS]>> = (0..num_mats)
        .map(|_| {
            (0..chunk_height)
                .map(|_| core::array::from_fn(|_| rng.random::<Val>()))
                .collect()
        })
        .collect();

    let hasher = FieldHash::new(SolSha256);
    let total_width: usize = mats.iter().map(|m| m.width() + SALT_ELEMS).sum();
    let mut row_buf: Vec<Val> = Vec::with_capacity(total_width);
    let mut leaf_layer: Vec<[u8; 32]> = Vec::with_capacity(chunk_height);

    for r in 0..chunk_height {
        row_buf.clear();
        for m in 0..num_mats {
            let w = mats[m].width();
            row_buf.extend_from_slice(&mats[m].values[r * w..(r + 1) * w]);
            row_buf.extend_from_slice(&salts[m][r]);
        }
        leaf_layer.push(hasher.hash_slice(&row_buf));
    }

    let comp = Compress::new(SolSha256);
    if !keep_for_open {
        // Fold in place without retaining intermediate layers.
        let mut cur = leaf_layer;
        while cur.len() > 1 {
            let next_len = cur.len() / 2;
            let mut next = Vec::with_capacity(next_len);
            for i in 0..next_len {
                next.push(comp.compress([cur[2 * i], cur[2 * i + 1]]));
            }
            cur = next;
        }
        salts.clear();
        (cur[0], None)
    } else {
        let mut layers = Vec::with_capacity(log_chunk_height + 1);
        layers.push(leaf_layer);
        while layers.last().unwrap().len() > 1 {
            let prev = layers.last().unwrap();
            let next_len = prev.len() / 2;
            let mut next = Vec::with_capacity(next_len);
            for i in 0..next_len {
                next.push(comp.compress([prev[2 * i], prev[2 * i + 1]]));
            }
            layers.push(next);
        }
        let root = layers.last().unwrap()[0];
        (root, Some((mats, salts, layers)))
    }
}

fn build_top_tree(mut leaves: Vec<[u8; 32]>) -> Vec<Vec<[u8; 32]>> {
    let comp = Compress::new(SolSha256);
    let mut layers = Vec::new();
    layers.push(leaves);
    while layers.last().unwrap().len() > 1 {
        let prev = layers.last().unwrap();
        let next_len = prev.len() / 2;
        let mut next = Vec::with_capacity(next_len);
        for i in 0..next_len {
            next.push(comp.compress([prev[2 * i], prev[2 * i + 1]]));
        }
        layers.push(next);
    }
    leaves = Vec::new();
    let _ = leaves;
    layers
}

/// Exact binary frontier pruning matching `p3_merkle_tree::pruning::prune_paths`.
fn prune_binary_paths(depth: usize, paths: &[MerkleAuthPath<u8, 32>]) -> PrunedMerklePaths<u8, 32> {
    let mut order: Vec<u32> = (0..paths.len() as u32).collect();
    order.sort_unstable_by_key(|&i| paths[i as usize].leaf_index);
    order.dedup_by_key(|&mut i| paths[i as usize].leaf_index);

    #[derive(Clone, Copy)]
    struct Node {
        index: usize,
        lead: usize,
    }

    let mut nodes: Vec<Node> = order
        .iter()
        .enumerate()
        .map(|(slot, &i)| Node {
            index: paths[i as usize].leaf_index,
            lead: slot,
        })
        .collect();
    let mut parents: Vec<Node> = Vec::with_capacity(nodes.len());
    let mut sibling_hashes: Vec<[u8; 32]> = Vec::new();

    for level in 0..depth {
        parents.clear();
        let mut i = 0;
        while i < nodes.len() {
            let group = nodes[i].index >> 1;
            let group_start = group << 1;
            let lead = nodes[i].lead;
            let mut member = i;
            for k in 0..2 {
                if member < nodes.len() && nodes[member].index == group_start + k {
                    member += 1;
                } else {
                    // For binary arity, each level has exactly 1 sibling at offset `level`.
                    sibling_hashes.push(paths[order[lead] as usize].siblings[level]);
                }
            }
            parents.push(Node { index: group, lead });
            i = member;
        }
        core::mem::swap(&mut nodes, &mut parents);
    }

    PrunedMerklePaths { sibling_hashes }
}

/// Adapter MMCS passed to `p3_fri::prover::prove_fri` so FRI's query phase recomputes only
/// the <=42 queried chunks and emits the exact `MultiProof` type as `ValMmcsOf<StdRng>`.
#[derive(Clone)]
pub struct StreamingInputMmcs {
    dft: Dft<Val>,
}

impl Mmcs<Val> for StreamingInputMmcs {
    type ProverData<M> = StreamingCommitmentData;
    type Commitment = MerkleCap<Val, [u8; 32]>;
    type Proof = (Vec<Vec<Val>>, Vec<[u8; 32]>);
    type MultiProof = (Vec<Vec<Vec<Val>>>, PrunedMerklePaths<u8, 32>);
    type Error = MerkleTreeError;

    fn commit<M: Matrix<Val>>(&self, _inputs: Vec<M>) -> (Self::Commitment, Self::ProverData<M>) {
        unreachable!("StreamingInputMmcs::commit is unused; StreamingHidingFriPcs commits via coeffs")
    }

    fn open_batch<M: Matrix<Val>>(
        &self,
        index: usize,
        prover_data: &Self::ProverData<M>,
    ) -> BatchOpening<Val, Self> {
        let (mut vals, (mut salts, pruned)) = self.open_multi_batch::<M>(&[index], prover_data);
        BatchOpening::new(vals.pop().unwrap(), (salts.pop().unwrap(), pruned.sibling_hashes))
    }

    fn get_matrices<'a, M: Matrix<Val>>(
        &self,
        _prover_data: &'a Self::ProverData<M>,
    ) -> Vec<&'a M> {
        unreachable!("StreamingInputMmcs::get_matrices is unused by prove_fri")
    }

    fn get_matrix_heights<M: Matrix<Val>>(&self, prover_data: &Self::ProverData<M>) -> Vec<usize> {
        vec![prover_data.lde_height; prover_data.coeffs.len()]
    }

    fn verify_batch(
        &self,
        _commit: &Self::Commitment,
        _dimensions: &[p3_matrix::Dimensions],
        _index: usize,
        _batch_opening: BatchOpeningRef<'_, Val, Self>,
    ) -> Result<(), Self::Error> {
        unreachable!("verify uses stock VerifierConfig")
    }

    fn verify_multi_batch<R: AsRef<[Val]> + PartialEq>(
        &self,
        _commit: &Self::Commitment,
        _dimensions: &[p3_matrix::Dimensions],
        _indices: &[usize],
        _opened_values: &[Vec<R>],
        _proof: &Self::MultiProof,
    ) -> Result<(), Self::Error> {
        unreachable!("verify uses stock VerifierConfig")
    }

    fn open_multi_batch<M: Matrix<Val>>(
        &self,
        indices: &[usize],
        prover_data: &Self::ProverData<M>,
    ) -> (Vec<Vec<Vec<Val>>>, Self::MultiProof) {
        let num_queries = indices.len();
        let log_c = prover_data.log_chunk_height;
        let log_b = prover_data.log_blowup;
        let depth = log_c + log_b;
        let mask = (1 << log_c) - 1;

        // Group query slots by chunk index so each touched chunk is recomputed at most once.
        let mut by_chunk: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
        for (q, &idx) in indices.iter().enumerate() {
            by_chunk.entry(idx >> log_c).or_default().push((q, idx & mask));
        }

        let mut all_vals: Vec<Vec<Vec<Val>>> = vec![Vec::new(); num_queries];
        let mut all_salts: Vec<Vec<Vec<Val>>> = vec![Vec::new(); num_queries];
        let mut auth_paths: Vec<MerkleAuthPath<u8, 32>> = (0..num_queries)
            .map(|q| MerkleAuthPath {
                leaf_index: indices[q],
                siblings: Vec::with_capacity(depth),
            })
            .collect();

        // Sorted by chunk so the serial path matches the old BTreeMap walk.
        // Each query index belongs to one chunk, so the writes do not alias.
        let chunks: Vec<(usize, Vec<(usize, usize)>)> = by_chunk.into_iter().collect();
        let vals_ptr = all_vals.as_mut_ptr() as usize;
        let salts_ptr = all_salts.as_mut_ptr() as usize;
        let paths_ptr = auth_paths.as_mut_ptr() as usize;
        let dft_ptr = &self.dft as *const Dft<Val> as usize;
        let coeffs_ptr = prover_data.coeffs.as_ptr() as usize;
        let coeffs_len = prover_data.coeffs.len();
        let seeds_ptr = prover_data.chunk_seeds.as_ptr() as usize;
        let top_ptr = prover_data.top_layers.as_ptr() as usize;
        let top_len = prover_data.top_layers.len();
        let chunks_ptr = chunks.as_ptr() as usize;

        let open_one = move |i: usize| {
            // `chunks_ptr` is the first element, not the Vec header.
            let pair = unsafe {
                &*((chunks_ptr as *const (usize, Vec<(usize, usize)>)).add(i))
            };
            let chunk_idx = pair.0;
            let queries_in_chunk = &pair.1;
            let seed = unsafe { *(seeds_ptr as *const [u8; 32]).add(chunk_idx) };
            let mut rng = StdRng::from_seed(seed);
            let dft = unsafe { &*(dft_ptr as *const Dft<Val>) };
            let coeffs = unsafe {
                core::slice::from_raw_parts(coeffs_ptr as *const RowMajorMatrix<Val>, coeffs_len)
            };
            let (sub_root, payload) =
                build_chunk_subtree(dft, coeffs, log_c, log_b, chunk_idx, &mut rng, true);
            let top = unsafe {
                core::slice::from_raw_parts(top_ptr as *const Vec<[u8; 32]>, top_len)
            };
            debug_assert_eq!(sub_root, top[0][chunk_idx]);
            let (mats, salts, sub_layers) = payload.unwrap();

            for &(q, local_idx) in queries_in_chunk {
                let vals = mats
                    .iter()
                    .map(|m| {
                        let w = m.width();
                        m.values[local_idx * w..(local_idx + 1) * w].to_vec()
                    })
                    .collect();
                let salt_rows = salts.iter().map(|s| s[local_idx].to_vec()).collect();
                let mut sibs = Vec::with_capacity(depth);
                for l in 0..log_c {
                    sibs.push(sub_layers[l][(local_idx >> l) ^ 1]);
                }
                for l in 0..log_b {
                    sibs.push(top[l][(chunk_idx >> l) ^ 1]);
                }
                unsafe {
                    *(vals_ptr as *mut Vec<Vec<Val>>).add(q) = vals;
                    *(salts_ptr as *mut Vec<Vec<Val>>).add(q) = salt_rows;
                    (*(paths_ptr as *mut MerkleAuthPath<u8, 32>).add(q)).siblings = sibs;
                }
            }
        };

        #[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
        crate::wasm_pool::parallel_for(chunks.len(), open_one);

        #[cfg(not(all(target_arch = "wasm32", target_feature = "atomics")))]
        for i in 0..chunks.len() {
            open_one(i);
        }

        let pruned = prune_binary_paths(depth, &auth_paths);
        (all_vals, (all_salts, pruned))
    }
}

/// Streaming HidingFriPcs: drop-in replacement for `pool_stmt::t128s10::PcsOf<StdRng>`
/// on the prover side, producing wire-identical proofs at ~10x lower peak memory.
pub struct StreamingHidingFriPcs {
    dft: Dft<Val>,
    fri: FriParameters<ChallengeMmcsOf<StdRng>>,
    num_random_codewords: usize,
    salt_rng: Mutex<StdRng>,
    mask_rng: Mutex<StdRng>,
}

impl Clone for StreamingHidingFriPcs {
    fn clone(&self) -> Self {
        Self {
            dft: self.dft.clone(),
            fri: self.fri.clone(),
            num_random_codewords: self.num_random_codewords,
            salt_rng: Mutex::new(StdRng::from_rng(&mut *self.salt_rng.lock())),
            mask_rng: Mutex::new(StdRng::from_rng(&mut *self.mask_rng.lock())),
        }
    }
}

impl StreamingHidingFriPcs {
    pub fn new(
        os_rand: &[u8; 32],
        statement_digest: &[u8; 32],
        witness_blinding: &[u8; 32],
        log_arity: usize,
        log_final: usize,
        num_queries: usize,
    ) -> Result<Self, &'static str> {
        Self::new_for(
            os_rand,
            statement_digest,
            witness_blinding,
            log_arity,
            log_final,
            num_queries,
            &crate::BUILD_PROGRAM_ID,
            crate::BUILD_GENESIS,
        )
    }

    pub fn new_for(
        os_rand: &[u8; 32],
        statement_digest: &[u8; 32],
        witness_blinding: &[u8; 32],
        log_arity: usize,
        log_final: usize,
        num_queries: usize,
        program_id: &[u8; 32],
        cluster_genesis: &[u8],
    ) -> Result<Self, &'static str> {
        let suite = SecuritySuite::from_queries(num_queries).ok_or("unknown query count")?;
        let (mut salt_rng, mask_rng) = prover_rngs_with_domain(suite, program_id, cluster_genesis, os_rand, statement_digest, witness_blinding);
        // Fork a dedicated salt RNG for the FRI commit-phase MMCS (matches stock HidingFriPcs).
        let fri_salt_rng = StdRng::from_rng(&mut salt_rng);
        let fri_val_mmcs = ValMmcsOf::<StdRng>::new(
            FieldHash::new(SolSha256),
            Compress::new(SolSha256),
            0,
            fri_salt_rng,
        );
        let fri_mmcs = ChallengeMmcsOf::<StdRng>::new(fri_val_mmcs);
        let fri = fri_params_with_queries(fri_mmcs, log_arity, log_final, num_queries);
        Ok(Self {
            dft: Dft::<Val>::default(),
            fri,
            num_random_codewords: EXT_DEGREE,
            salt_rng: Mutex::new(salt_rng),
            mask_rng: Mutex::new(mask_rng),
        })
    }

    fn hiding_budget(&self, extension_degree: usize, num_points: usize) -> Option<usize> {
        extension_degree
            .checked_mul(num_points.max(1))?
            .checked_add(self.fri.num_queries)?
            .checked_mul(2)
    }

    fn check_hiding_budget(
        &self,
        mask_height: usize,
        extension_degree: usize,
        num_points: usize,
    ) -> Result<(), HidingFriProverError> {
        if self.num_random_codewords < extension_degree {
            return Err(HidingFriProverError::InsufficientRandomCodewords {
                required: extension_degree,
                got: self.num_random_codewords,
            });
        }
        let required = self
            .hiding_budget(extension_degree, num_points)
            .ok_or(HidingFriProverError::BudgetOverflow)?;
        if required > mask_height {
            return Err(HidingFriProverError::HidingBudgetExceeded {
                mask_height,
                num_queries: self.fri.num_queries,
                num_opening_points: num_points,
                extension_degree,
            });
        }
        Ok(())
    }

    fn lde_mask_height(&self, height: usize) -> usize {
        height
            .checked_shr(u32::try_from(self.fri.log_blowup).unwrap_or(u32::MAX))
            .unwrap_or(0)
            / 2
    }

    fn validate_input_height(&self, log_input_height: usize) -> Result<(), FriProverError> {
        if self.fri.log_final_poly_len == 0 {
            return Ok(());
        }
        let log_final_height = self
            .fri
            .log_final_poly_len
            .checked_add(self.fri.log_blowup)
            .ok_or(FriProverError::FinalHeightOverflow)?;
        if log_input_height <= log_final_height {
            return Err(FriProverError::InputHeightTooSmall {
                log_input_height,
                log_final_height,
            });
        }
        Ok(())
    }

    fn assert_prover_data_config(&self, prover_data: &StreamingCommitmentData) {
        assert_eq!(
            prover_data.num_random_codewords, self.num_random_codewords,
            "hiding prover data random-codeword count does not match PCS configuration"
        );
        assert_eq!(
            prover_data.pinned_log_blowup, self.fri.log_blowup,
            "hiding prover data blowup does not match PCS configuration"
        );
        assert_eq!(
            prover_data.log_blowup, self.fri.log_blowup,
            "hiding prover data blowup does not match PCS configuration"
        );
    }

    fn commit_coeffs(
        &self,
        coeffs: Vec<RowMajorMatrix<Val>>,
    ) -> (MerkleCap<Val, [u8; 32]>, StreamingCommitmentData) {
        let chunk_height = coeffs[0].height();
        let log_chunk_height = log2_strict_usize(chunk_height);
        let log_blowup = self.fri.log_blowup;
        let num_chunks = 1 << log_blowup;
        let lde_height = chunk_height << log_blowup;

        // Pre-derive one deterministic 32-byte seed per chunk so chunks can also run in parallel.
        let chunk_seeds: Vec<[u8; 32]> = {
            let mut rng = self.salt_rng.lock();
            (0..num_chunks)
                .map(|_| {
                    let mut s = [0u8; 32];
                    rng.fill_bytes(&mut s);
                    s
                })
                .collect()
        };

        #[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
        let top_leaves: Vec<[u8; 32]> = {
            let mut leaves = vec![[0u8; 32]; num_chunks];
            let leaves_ptr = leaves.as_mut_ptr() as usize;
            crate::wasm_pool::parallel_for(num_chunks, |c| {
                let mut rng = StdRng::from_seed(chunk_seeds[c]);
                let root = build_chunk_subtree(
                    &self.dft,
                    &coeffs,
                    log_chunk_height,
                    log_blowup,
                    c,
                    &mut rng,
                    false,
                )
                .0;
                unsafe {
                    *(leaves_ptr as *mut [u8; 32]).add(c) = root;
                }
            });
            leaves
        };

        #[cfg(not(all(target_arch = "wasm32", target_feature = "atomics")))]
        let top_leaves: Vec<[u8; 32]> = (0..num_chunks)
            .into_par_iter()
            .map(|c| {
                let mut rng = StdRng::from_seed(chunk_seeds[c]);
                build_chunk_subtree(
                    &self.dft,
                    &coeffs,
                    log_chunk_height,
                    log_blowup,
                    c,
                    &mut rng,
                    false,
                )
                .0
            })
            .collect();

        let top_layers = build_top_tree(top_leaves);
        let data = StreamingCommitmentData {
            coeffs,
            chunk_height,
            log_chunk_height,
            log_blowup,
            lde_height,
            num_chunks,
            top_layers,
            chunk_seeds,
            num_random_codewords: self.num_random_codewords,
            pinned_log_blowup: self.fri.log_blowup,
            opened: Arc::new(AtomicBool::new(false)),
        };
        let root = data.root();
        (root, data)
    }
}

pub type StreamingProof = (
    OpenedValues<Challenge>,
    FriProof<
        Challenge,
        ChallengeMmcsOf<StdRng>,
        Val,
        Vec<BatchMultiOpening<Val, StreamingInputMmcs>>,
    >,
);

impl Pcs<Challenge, Challenger> for StreamingHidingFriPcs {
    type Domain = TwoAdicMultiplicativeCoset<Val>;
    type Commitment = MerkleCap<Val, [u8; 32]>;
    type ProverData = StreamingCommitmentData;
    type Proof = StreamingProof;
    type Error = p3_fri::verifier::FriError<MerkleTreeError, MerkleTreeError>;
    type ProverError = HidingFriProverError;

    fn natural_domain_for_degree(&self, degree: usize) -> Self::Domain {
        TwoAdicMultiplicativeCoset::new(Val::ONE, log2_strict_usize(degree)).unwrap()
    }

    fn commit(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
    ) -> Result<(Self::Commitment, Self::ProverData), Self::ProverError> {
        let evaluations: Vec<_> = evaluations.into_iter().collect();
        for (_, mat) in &evaluations {
            self.check_hiding_budget(mat.height(), CHALLENGE_DIM, 1)?;
        }
        let mut mask_rng = self.mask_rng.lock();
        let coeffs: Vec<RowMajorMatrix<Val>> = evaluations
            .into_iter()
            .map(|(domain, mat)| {
                let mat_width = mat.width();
                let mut random_eval =
                    mat.with_random_cols(mat_width + 2 * self.num_random_codewords, &mut *mask_rng);
                random_eval.width = mat_width + self.num_random_codewords;
                assert_eq!(domain.size(), random_eval.height());
                let shift = Val::GENERATOR / domain.shift();
                self.dft.coset_idft_batch(random_eval, shift.inverse())
            })
            .collect();
        drop(mask_rng);
        Ok(self.commit_coeffs(coeffs))
    }

    fn open(
        &self,
        rounds: Vec<OpeningRequest<'_, Self::ProverData, Challenge>>,
        challenger: &mut Challenger,
    ) -> Result<(OpenedValues<Challenge>, Self::Proof), Self::ProverError> {
        self.open_with_preprocessing(rounds, challenger, None)
    }

    fn verify(
        &self,
        _rounds: Vec<CommitmentOpening<Challenge, Self::Commitment, Self::Domain>>,
        _proof: &Self::Proof,
        _challenger: &mut Challenger,
    ) -> Result<(), Self::Error> {
        unreachable!("verify uses stock VerifierConfig")
    }
}

fn get_zp_cis<D: PolynomialSpace>(qc_domains: &[D]) -> Vec<p3_commit::Val<D>> {
    batch_multiplicative_inverse(
        &qc_domains
            .iter()
            .enumerate()
            .map(|(i, domain)| {
                qc_domains
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, other_domain)| {
                        other_domain.vanishing_poly_at_point(domain.first_point())
                    })
                    .product()
            })
            .collect::<Vec<_>>(),
    )
}

impl UnivariateStarkPcs<Challenge, Challenger> for StreamingHidingFriPcs {
    type EvaluationsOnDomain<'a> = HorizontallyTruncated<Val, RowMajorMatrix<Val>>;

    const ZK: bool = true;

    fn verify_with_preprocessing(
        &self,
        _rounds: Vec<CommitmentOpening<Challenge, Self::Commitment, Self::Domain>>,
        _proof: &Self::Proof,
        _challenger: &mut Challenger,
        _preprocessed_commitment: Option<usize>,
    ) -> Result<(), Self::Error> {
        unreachable!("verify uses stock VerifierConfig")
    }

    fn log_max_trace_height(&self) -> usize {
        Val::TWO_ADICITY
    }

    fn log_min_trace_height(&self) -> usize {
        0
    }

    fn commit_preprocessing(
        &self,
        _evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
    ) -> Result<(Self::Commitment, Self::ProverData), Self::ProverError> {
        unreachable!("NarrowAir has no preprocessed columns")
    }

    fn get_quotient_ldes(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
        num_chunks: usize,
    ) -> Result<Vec<RowMajorMatrix<Val>>, Self::ProverError> {
        assert!(
            num_chunks > 1,
            "num_chunks must be > 1 to preserve hiding (got {num_chunks})"
        );
        let (domains, evaluations): (Vec<_>, Vec<_>) = evaluations.into_iter().unzip();
        for mat in &evaluations {
            self.check_hiding_budget(mat.height(), CHALLENGE_DIM, 1)?;
        }
        let cis = get_zp_cis(&domains);
        let last_chunk = num_chunks - 1;
        let last_chunk_ci_inv = cis[last_chunk].inverse();
        let mul_coeffs = (0..last_chunk).map(|i| cis[i] * last_chunk_ci_inv).collect_vec();

        let mut rng = self.mask_rng.lock();
        let randomized_evaluations: Vec<RowMajorMatrix<Val>> = evaluations
            .into_iter()
            .map(|mat| mat.with_random_cols(self.num_random_codewords, &mut *rng))
            .collect();

        let h = randomized_evaluations[0].height();
        let w = randomized_evaluations[0].width();
        let mut all_random_values = (0..(randomized_evaluations.len() - 1) * h * w)
            .map(|_| rng.random::<Val>())
            .chain(core::iter::repeat_n(Val::ZERO, h * w))
            .collect::<Vec<_>>();
        drop(rng);

        for j in 0..last_chunk {
            let mul_coeff = mul_coeffs[j];
            for k in 0..h * w {
                let t = all_random_values[j * h * w + k] * mul_coeff;
                all_random_values[last_chunk * h * w + k] -= t;
            }
        }

        // Return ONLY the 2h-row coset-shifted coefficients (2.0 MiB total instead of 2.15 GiB!).
        Ok(domains
            .into_iter()
            .zip(randomized_evaluations)
            .enumerate()
            .map(|(i, (domain, evals))| {
                assert_eq!(domain.size(), evals.height());
                let shift = Val::GENERATOR / domain.shift();
                let random_values = &all_random_values[i * h * w..(i + 1) * h * w];

                let mut lde_coeffs = self.dft.coset_idft_batch(evals, shift.inverse()).values;
                // Only resize to 2*h (degree bound), NOT 2*h << log_blowup!
                lde_coeffs.resize(2 * h * w, Val::ZERO);

                let p = shift.exp_u64(h as u64);
                Val::GENERATOR.powers().take(h).enumerate().for_each(|(row_i, p_i)| {
                    for j in 0..w {
                        let mul_coeff = p_i * random_values[row_i * w + j];
                        lde_coeffs[row_i * w + j] -= mul_coeff;
                        lde_coeffs[(h + row_i) * w + j] += p * mul_coeff;
                    }
                });

                DenseMatrix::new(lde_coeffs, w)
            })
            .collect())
    }

    fn commit_ldes(
        &self,
        ldes: Vec<RowMajorMatrix<Val>>,
    ) -> Result<(Self::Commitment, Self::ProverData), Self::ProverError> {
        // `ldes` here are the 2h-row coefficient matrices produced by our `get_quotient_ldes`.
        for lde in &ldes {
            self.check_hiding_budget(lde.height() / 2, CHALLENGE_DIM, 1)?;
        }
        Ok(self.commit_coeffs(ldes))
    }

    fn get_evaluations_on_domain<'a>(
        &self,
        prover_data: &'a Self::ProverData,
        idx: usize,
        domain: Self::Domain,
    ) -> Self::EvaluationsOnDomain<'a> {
        self.assert_prover_data_config(prover_data);
        assert_eq!(domain.shift(), Val::GENERATOR, "quotient domain shift must be Val::GENERATOR");
        let coeffs = &prover_data.coeffs[idx];
        let width = coeffs.width();
        assert!(domain.size() >= coeffs.height());
        let mut padded = Vec::with_capacity(domain.size() * width);
        padded.extend_from_slice(&coeffs.values);
        padded.resize(domain.size() * width, Val::ZERO);
        let evals = self.dft.dft_batch(RowMajorMatrix::new(padded, width)).to_row_major_matrix();
        HorizontallyTruncated::new(evals, width - self.num_random_codewords).unwrap()
    }

    fn get_evaluations_on_domain_no_random<'a>(
        &self,
        _prover_data: &'a Self::ProverData,
        _idx: usize,
        _domain: Self::Domain,
    ) -> Self::EvaluationsOnDomain<'a> {
        unreachable!("NarrowAir has no preprocessed columns")
    }

    fn open_with_preprocessing(
        &self,
        rounds: Vec<OpeningRequest<'_, Self::ProverData, Challenge>>,
        challenger: &mut Challenger,
        preprocessed_commitment: Option<usize>,
    ) -> Result<(OpenedValues<Challenge>, Self::Proof), Self::ProverError> {
        assert!(preprocessed_commitment.is_none());

        for round in &rounds {
            self.assert_prover_data_config(round.prover_data);
            assert_eq!(round.prover_data.coeffs.len(), round.points.len());
            for points in &round.points {
                self.validate_input_height(log2_strict_usize(round.prover_data.lde_height))?;
                self.check_hiding_budget(
                    self.lde_mask_height(round.prover_data.lde_height),
                    CHALLENGE_DIM,
                    points.len(),
                )?;
            }
        }
        // Consume before producing any openings. Repeated requests and concurrent calls must
        // not turn a per-proof budget into multiple disclosures of the same mask.
        for round in &rounds {
            assert!(
                !round.prover_data.opened.swap(true, Ordering::Relaxed),
                "private hiding commitment was already opened; recommit with fresh masks"
            );
        }

        let global_max_height = rounds[0].prover_data.lde_height;
        let log_global_max_height = log2_strict_usize(global_max_height);
        let chunk_height = rounds[0].prover_data.chunk_height;
        let log_chunk_height = rounds[0].prover_data.log_chunk_height;
        let _num_chunks = rounds[0].prover_data.num_chunks;
        let global_max_width = rounds
            .iter()
            .flat_map(|r| r.prover_data.coeffs.iter().map(|c| c.width()))
            .max()
            .unwrap();

        // Verify all matrices share the same LDE height (true for NarrowAir T192).
        for r in &rounds {
            assert_eq!(r.prover_data.lde_height, global_max_height);
            assert_eq!(r.prover_data.chunk_height, chunk_height);
        }

        // 1. Compute OOD opened values using ONLY chunk 0 (4096 rows, < 2 MiB!).
        let low_coset_points: Vec<Val> = {
            let coset = TwoAdicMultiplicativeCoset::new(Val::GENERATOR, log_chunk_height).unwrap();
            let mut pts: Vec<Val> = coset.iter().collect();
            p3_util::reverse_slice_index_bits(&mut pts);
            pts
        };

        let mut unique_points: Vec<Challenge> = Vec::new();
        for r in &rounds {
            for pts in &r.points {
                for &z in pts {
                    if !unique_points.contains(&z) {
                        unique_points.push(z);
                    }
                }
            }
        }

        let adjusted_weights: LinearMap<Challenge, Vec<Challenge>> = unique_points
            .iter()
            .map(|&z| {
                let denoms: Vec<Challenge> = low_coset_points.iter().map(|&x| z - x).collect();
                let inv = batch_multiplicative_inverse(&denoms);
                (z, compute_adjusted_weights(z, &inv))
            })
            .collect();

        let mut all_opened_values: OpenedValues<Challenge> = rounds
            .iter()
            .map(|r| {
                (0..r.prover_data.coeffs.len())
                    .zip(r.points.iter())
                    .map(|(m, pts)| {
                        let low_coset = r.prover_data.eval_chunk(&self.dft, m, 0);
                        pts.iter()
                            .map(|&z| {
                                let adj = adjusted_weights.get(&z).unwrap();
                                low_coset.interpolate_coset_with_precomputation(
                                    Val::GENERATOR,
                                    z,
                                    adj,
                                )
                            })
                            .collect_vec()
                    })
                    .collect_vec()
            })
            .collect_vec();

        // 2. Transcript: bind opened values, sample batching challenge `alpha`.
        let mut transcript = PcsProverTranscript::<Challenger, Val, Challenge>::new(
            challenger,
            PcsShape::from_opened_values(&self.fri, &all_opened_values),
        );
        transcript.claimed_openings(&all_opened_values);
        let (alpha, batch_pow_witness) = transcript.batch_phase();
        let batch_pow_witness = batch_pow_witness.unwrap_or(Val::ZERO);

        // Precompute per-(round, mat, point) alpha offsets and weighted openings (matching TwoAdicFriPcs).
        let packed_alpha_powers =
            <Challenge as ExtensionField<Val>>::ExtensionPacking::packed_ext_powers_capped(
                alpha,
                global_max_width,
            )
            .collect_vec();

        struct MatOpeningPlan {
            round_idx: usize,
            mat_idx: usize,
            offset_alpha_powers: Vec<<Challenge as ExtensionField<Val>>::ExtensionPacking>,
            point_plans: Vec<(usize, Challenge, Challenge)>, // (unique_point_idx, weighted_openings, rescale)
        }

        let mut plans: Vec<MatOpeningPlan> = Vec::new();
        let mut num_reduced: usize = 0;
        for (round_idx, (r, openings_for_round)) in
            rounds.iter().zip(all_opened_values.iter()).enumerate()
        {
            for (mat_idx, (pts, openings_for_mat)) in
                r.points.iter().zip(openings_for_round.iter()).enumerate()
            {
                let width = r.prover_data.coeffs[mat_idx].width();
                let first_alpha_pow_offset = alpha.exp_u64(num_reduced as u64);
                let offset_alpha_powers = packed_alpha_powers
                    [..width.div_ceil(<Val as Field>::Packing::WIDTH)]
                    .iter()
                    .map(|&power| power * first_alpha_pow_offset)
                    .collect_vec();
                let mut point_plans = Vec::with_capacity(pts.len());
                for (point_index, (&z, openings)) in pts.iter().zip(openings_for_mat).enumerate() {
                    let alpha_pow_offset = alpha.exp_u64(num_reduced as u64);
                    let reduced_open: Challenge =
                        dot_product(alpha.powers(), openings.iter().copied());
                    let weighted_openings = alpha_pow_offset * reduced_open;
                    let rescale = if point_index == 0 {
                        Challenge::ONE
                    } else {
                        alpha.exp_u64((point_index * width) as u64)
                    };
                    let u_idx = unique_points.iter().position(|&p| p == z).unwrap();
                    point_plans.push((u_idx, weighted_openings, rescale));
                    num_reduced += width;
                }
                plans.push(MatOpeningPlan {
                    round_idx,
                    mat_idx,
                    offset_alpha_powers,
                    point_plans,
                });
            }
        }

        // 3. Stream `reduced_openings` (128 MiB) chunk by chunk (4096 rows per chunk).
        let mut reduced_openings = Challenge::zero_vec(global_max_height);
        let omega_n = Val::two_adic_generator(log_global_max_height);

        let compute_reduced_chunk = |c: usize, out_chunk: &mut [Challenge]| {
            let shift_c = omega_n.exp_u64(reverse_bits_len(c, LOG_BLOWUP) as u64);
            let inv_denoms_c: Vec<Vec<Challenge>> = unique_points
                .iter()
                .map(|&z| {
                    let denoms: Vec<Challenge> = low_coset_points
                        .iter()
                        .map(|&x0| z - (x0 * shift_c))
                        .collect();
                    batch_multiplicative_inverse(&denoms)
                })
                .collect();

            for plan in &plans {
                let mat_c =
                    rounds[plan.round_idx].prover_data.eval_chunk(&self.dft, plan.mat_idx, c);
                let compressed: Vec<Challenge> = mat_c
                    .as_view()
                    .rowwise_packed_dot_product::<Challenge>(&plan.offset_alpha_powers)
                    .collect();
                for (pt_i, &(u_idx, weighted_openings, rescale)) in
                    plan.point_plans.iter().enumerate()
                {
                    let inv_d = &inv_denoms_c[u_idx];
                    if pt_i == 0 {
                        for ((&red, ro), &inv) in
                            compressed.iter().zip(out_chunk.iter_mut()).zip(inv_d.iter())
                        {
                            *ro += (weighted_openings - red) * inv;
                        }
                    } else {
                        for ((&red, ro), &inv) in
                            compressed.iter().zip(out_chunk.iter_mut()).zip(inv_d.iter())
                        {
                            *ro += (weighted_openings - rescale * red) * inv;
                        }
                    }
                }
            }
        };

        #[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
        {
            let base_ptr = reduced_openings.as_mut_ptr() as usize;
            crate::wasm_pool::parallel_for(_num_chunks, |c| {
                let slice = unsafe {
                    core::slice::from_raw_parts_mut(
                        (base_ptr as *mut Challenge).add(c * chunk_height),
                        chunk_height,
                    )
                };
                compute_reduced_chunk(c, slice);
            });
        }

        #[cfg(not(all(target_arch = "wasm32", target_feature = "atomics")))]
        reduced_openings
            .par_chunks_exact_mut(chunk_height)
            .enumerate()
            .for_each(|(c, out_chunk)| compute_reduced_chunk(c, out_chunk));

        // 4. Run stock `prove_fri` with our `StreamingInputMmcs`!
        let input_mmcs = StreamingInputMmcs {
            dft: Dft::<Val>::default(),
        };
        #[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
        let folding = crate::fri_fold::ParallelTwoAdicFolding::<
            Vec<BatchMultiOpening<Val, StreamingInputMmcs>>,
            MerkleTreeError,
        >(PhantomData);
        #[cfg(not(all(target_arch = "wasm32", target_feature = "atomics")))]
        let folding = TwoAdicFriFolding::<
            Vec<BatchMultiOpening<Val, StreamingInputMmcs>>,
            MerkleTreeError,
        >(PhantomData);

        let fri_proof = transcript
            .delegate(|challenger| {
                fri_prover::prove_fri(
                    &folding,
                    &self.fri,
                    vec![reduced_openings],
                    challenger,
                    log_global_max_height,
                    &rounds,
                    &input_mmcs,
                    batch_pow_witness,
                )
            })
            .map_err(|e: FriProverError| {
                transcript.abort();
                HidingFriProverError::Fri(e)
            })?;
        transcript.finish();

        // 5. Split off the hidden random codeword openings (identical to HidingFriPcs).
        let opened_values_rand = all_opened_values
            .iter_mut()
            .map(|round| {
                round
                    .iter_mut()
                    .map(|mat| {
                        mat.iter_mut()
                            .map(|pt| {
                                let split = pt.len() - self.num_random_codewords;
                                pt.drain(split..).collect()
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();

        Ok((all_opened_values, (opened_values_rand, fri_proof)))
    }

    fn get_opt_randomization_poly_commitment(
        &self,
        ext_trace_domains: impl IntoIterator<Item = Self::Domain>,
    ) -> Result<Option<(Self::Commitment, Self::ProverData)>, Self::ProverError> {
        let ext_trace_domains: Vec<_> = ext_trace_domains.into_iter().collect();
        for domain in &ext_trace_domains {
            self.check_hiding_budget(domain.size() / 2, CHALLENGE_DIM, 1)?;
        }
        let mut rng = self.mask_rng.lock();
        let coeffs: Vec<RowMajorMatrix<Val>> = ext_trace_domains
            .into_iter()
            .map(|domain| {
                let m = DenseMatrix::rand(
                    &mut *rng,
                    domain.size(),
                    self.num_random_codewords + EXT_DEGREE,
                );
                let shift = Val::GENERATOR / domain.shift();
                self.dft.coset_idft_batch(m, shift.inverse())
            })
            .collect();
        drop(rng);
        Ok(Some(self.commit_coeffs(coeffs)))
    }

    fn build_periodic_lde_table(
        &self,
        periodic_cols: &[Vec<Val>],
        trace_domain: Self::Domain,
        quotient_domain: Self::Domain,
    ) -> PeriodicLdeTable<Val> {
        build_periodic_lde_table_two_adic(&self.dft, periodic_cols, &trace_domain, &quotient_domain)
    }
}

pub type StreamingProverConfig = StarkConfig<StreamingHidingFriPcs, Challenge, Challenger>;

pub fn streaming_prover_config_for(
    os_rand: &[u8; 32],
    statement_digest: &[u8; 32],
    witness_blinding: &[u8; 32],
    log_arity: usize,
    log_final: usize,
    num_queries: usize,
    program_id: &[u8; 32],
    cluster_genesis: &[u8],
) -> Result<StreamingProverConfig, &'static str> {
    let suite = SecuritySuite::from_queries(num_queries).ok_or("unknown query count")?;
    let pcs = StreamingHidingFriPcs::new_for(
        os_rand,
        statement_digest,
        witness_blinding,
        log_arity,
        log_final,
        num_queries,
        program_id,
        cluster_genesis,
    )?;
    let mut challenger = Challenger::from_hasher(Vec::new(), SolSha256);
    for b in pool_dom_for(suite, program_id, cluster_genesis) {
        challenger.observe(Val::new(b as _));
    }
    Ok(StarkConfig::new(pcs, challenger))
}

pub fn streaming_prover_config(
    os_rand: &[u8; 32],
    statement_digest: &[u8; 32],
    witness_blinding: &[u8; 32],
    log_arity: usize,
    log_final: usize,
    num_queries: usize,
) -> Result<StreamingProverConfig, &'static str> {
    streaming_prover_config_for(
        os_rand,
        statement_digest,
        witness_blinding,
        log_arity,
        log_final,
        num_queries,
        &crate::BUILD_PROGRAM_ID,
        crate::BUILD_GENESIS,
    )
}

#[cfg(test)]
mod query_count_tests {
    use super::*;
    use p3_challenger::FieldChallenger;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    fn make_t192_pcs(seed: u8) -> (StreamingHidingFriPcs, Challenger) {
        let os_rand = [seed; 32];
        let digest = [seed.wrapping_add(1); 32];
        let bind = [seed.wrapping_add(2); 32];
        let pcs = StreamingHidingFriPcs::new(&os_rand, &digest, &bind, 3, 7, 42).unwrap();
        let challenger = Challenger::from_hasher(Vec::new(), SolSha256);
        (pcs, challenger)
    }

    fn commit_small_valid(pcs: &StreamingHidingFriPcs) -> StreamingCommitmentData {
        // mask_height = 128 >= 2 * (42 + 8 * 1) = 100; chunk_height = 256; lde_height = 2^18.
        let domain = TwoAdicMultiplicativeCoset::new(Val::ONE, 8).unwrap();
        let mat = RowMajorMatrix::new(Val::zero_vec(128), 1);
        <StreamingHidingFriPcs as Pcs<Challenge, Challenger>>::commit(pcs, [(domain, mat)])
            .unwrap()
            .1
    }

    #[test]
    fn unknown_query_count_rejected() {
        let z = [0u8; 32];
        for bad in [0usize, 1, 27, 29, 41, 43, 64] {
            assert_eq!(StreamingHidingFriPcs::new(&z, &z, &z, 3, 7, bad).err(), Some("unknown query count"));
            assert_eq!(streaming_prover_config(&z, &z, &z, 3, 7, bad).err(), Some("unknown query count"));
        }
        assert!(streaming_prover_config(&z, &z, &z, 3, 7, 28).is_ok());
        assert!(streaming_prover_config(&z, &z, &z, 3, 7, 42).is_ok());
    }

    #[test]
    fn t192_budget_bounds_match_expected() {
        let (pcs, _) = make_t192_pcs(0x10);
        assert_eq!(pcs.hiding_budget(CHALLENGE_DIM, 1), Some(100));
        assert_eq!(pcs.hiding_budget(CHALLENGE_DIM, 2), Some(116));
        assert!(pcs.check_hiding_budget(2048, CHALLENGE_DIM, 1).is_ok());
        assert!(pcs.check_hiding_budget(2048, CHALLENGE_DIM, 2).is_ok());
        assert_eq!(
            pcs.hiding_budget(CHALLENGE_DIM, usize::MAX),
            None
        );
        assert_eq!(
            pcs.check_hiding_budget(2048, CHALLENGE_DIM, usize::MAX),
            Err(HidingFriProverError::BudgetOverflow)
        );
    }

    #[test]
    fn insufficient_random_codewords_rejected() {
        let (mut pcs, mut challenger) = make_t192_pcs(0x11);
        let data = commit_small_valid(&pcs);
        pcs.num_random_codewords = CHALLENGE_DIM - 1;

        let domain = TwoAdicMultiplicativeCoset::new(Val::ONE, 8).unwrap();
        assert_eq!(
            <StreamingHidingFriPcs as Pcs<Challenge, Challenger>>::commit(
                &pcs,
                [(domain, RowMajorMatrix::new(Val::zero_vec(128), 1))],
            )
            .err(),
            Some(HidingFriProverError::InsufficientRandomCodewords {
                required: CHALLENGE_DIM,
                got: CHALLENGE_DIM - 1,
            })
        );

        let q_domains = TwoAdicMultiplicativeCoset::new(Val::GENERATOR, 8)
            .unwrap()
            .split_domains(2);
        assert_eq!(
            pcs.get_quotient_ldes(
                q_domains
                    .into_iter()
                    .map(|d| (d, RowMajorMatrix::new(Val::zero_vec(128), 1))),
                2,
            )
            .err(),
            Some(HidingFriProverError::InsufficientRandomCodewords {
                required: CHALLENGE_DIM,
                got: CHALLENGE_DIM - 1,
            })
        );

        assert_eq!(
            pcs.commit_ldes(vec![RowMajorMatrix::new(Val::zero_vec(256), 1)])
                .err(),
            Some(HidingFriProverError::InsufficientRandomCodewords {
                required: CHALLENGE_DIM,
                got: CHALLENGE_DIM - 1,
            })
        );

        assert_eq!(
            pcs.get_opt_randomization_poly_commitment([domain]).err(),
            Some(HidingFriProverError::InsufficientRandomCodewords {
                required: CHALLENGE_DIM,
                got: CHALLENGE_DIM - 1,
            })
        );

        // Also check open_with_preprocessing when data matches the lowered codeword count.
        let mut low_data = data;
        low_data.num_random_codewords = CHALLENGE_DIM - 1;
        let zeta: Challenge = challenger.sample_algebra_element();
        assert_eq!(
            pcs.open(
                vec![OpeningRequest {
                    prover_data: &low_data,
                    points: vec![vec![zeta]],
                }],
                &mut challenger,
            )
            .err(),
            Some(HidingFriProverError::InsufficientRandomCodewords {
                required: CHALLENGE_DIM,
                got: CHALLENGE_DIM - 1,
            })
        );
        assert!(!low_data.opened.load(Ordering::Relaxed));
    }

    #[test]
    fn commit_rejects_insufficient_hiding_budget_without_consuming_rng() {
        let (pcs, _) = make_t192_pcs(0x12);
        let (control, _) = make_t192_pcs(0x12);
        let expected_next: u64 = control.mask_rng.lock().random();

        // mask_height = 64 < 100 (for 42 queries, 1 point, ext degree 8)
        let ok_domain = TwoAdicMultiplicativeCoset::new(Val::ONE, 8).unwrap();
        let small_domain = TwoAdicMultiplicativeCoset::new(Val::ONE, 7).unwrap();
        let res = <StreamingHidingFriPcs as Pcs<Challenge, Challenger>>::commit(
            &pcs,
            [
                (ok_domain, RowMajorMatrix::new(Val::zero_vec(128), 1)),
                (small_domain, RowMajorMatrix::new(Val::zero_vec(64), 1)),
            ],
        );
        assert_eq!(
            res.err(),
            Some(HidingFriProverError::HidingBudgetExceeded {
                mask_height: 64,
                num_queries: 42,
                num_opening_points: 1,
                extension_degree: CHALLENGE_DIM,
            })
        );
        assert_eq!(pcs.mask_rng.lock().random::<u64>(), expected_next);
    }

    #[test]
    fn quotient_ldes_reject_insufficient_hiding_budget() {
        let (pcs, _) = make_t192_pcs(0x13);
        let (control, _) = make_t192_pcs(0x13);
        let expected_next: u64 = control.mask_rng.lock().random();

        let domains = TwoAdicMultiplicativeCoset::new(Val::GENERATOR, 7)
            .unwrap()
            .split_domains(2);
        let res = pcs.get_quotient_ldes(
            domains
                .into_iter()
                .map(|d| (d, RowMajorMatrix::new(Val::zero_vec(64), 1))),
            2,
        );
        assert_eq!(
            res.err(),
            Some(HidingFriProverError::HidingBudgetExceeded {
                mask_height: 64,
                num_queries: 42,
                num_opening_points: 1,
                extension_degree: CHALLENGE_DIM,
            })
        );
        assert_eq!(pcs.mask_rng.lock().random::<u64>(), expected_next);
    }

    #[test]
    fn commit_ldes_rejects_insufficient_hiding_budget() {
        let (pcs, _) = make_t192_pcs(0x14);
        // 2h = 128 -> mask_height = 64 < 100
        let res = pcs.commit_ldes(vec![RowMajorMatrix::new(Val::zero_vec(128), 1)]);
        assert_eq!(
            res.err(),
            Some(HidingFriProverError::HidingBudgetExceeded {
                mask_height: 64,
                num_queries: 42,
                num_opening_points: 1,
                extension_degree: CHALLENGE_DIM,
            })
        );
    }

    #[test]
    fn randomization_commitment_rejects_insufficient_hiding_budget() {
        let (pcs, _) = make_t192_pcs(0x15);
        let (control, _) = make_t192_pcs(0x15);
        let expected_next: u64 = control.mask_rng.lock().random();

        // ext_trace_domain size = 128 -> mask_height = 64 < 100
        let small_domain = TwoAdicMultiplicativeCoset::new(Val::ONE, 7).unwrap();
        let res = pcs.get_opt_randomization_poly_commitment([small_domain]);
        assert_eq!(
            res.err(),
            Some(HidingFriProverError::HidingBudgetExceeded {
                mask_height: 64,
                num_queries: 42,
                num_opening_points: 1,
                extension_degree: CHALLENGE_DIM,
            })
        );
        assert_eq!(pcs.mask_rng.lock().random::<u64>(), expected_next);
    }

    #[test]
    fn open_rejects_excess_opening_points_and_preserves_single_use_flag() {
        let (pcs, mut challenger) = make_t192_pcs(0x16);
        let data = commit_small_valid(&pcs);
        // mask_height = 128; 3 points needs 2 * (42 + 8 * 3) = 132 > 128.
        let points: Vec<Challenge> = (0..3)
            .map(|_| challenger.sample_algebra_element())
            .collect();
        let before: Challenge = challenger.clone().sample_algebra_element();

        let res = pcs.open(
            vec![OpeningRequest {
                prover_data: &data,
                points: vec![points],
            }],
            &mut challenger,
        );
        assert_eq!(
            res.err(),
            Some(HidingFriProverError::HidingBudgetExceeded {
                mask_height: 128,
                num_queries: 42,
                num_opening_points: 3,
                extension_degree: CHALLENGE_DIM,
            })
        );
        assert_eq!(challenger.clone().sample_algebra_element::<Challenge>(), before);
        assert!(!data.opened.load(Ordering::Relaxed));

        // Rejection did not claim the single-use flag: a valid 1-point opening still succeeds.
        let z: Challenge = challenger.sample_algebra_element();
        pcs.open(
            vec![OpeningRequest {
                prover_data: &data,
                points: vec![vec![z]],
            }],
            &mut challenger,
        )
        .unwrap();
        assert!(data.opened.load(Ordering::Relaxed));
    }

    #[test]
    fn open_rejects_too_small_input_height_without_consuming() {
        let (mut pcs, mut challenger) = make_t192_pcs(0x17);
        let data = commit_small_valid(&pcs);
        // lde_height = 2^18; log_blowup = 10 -> log_final_poly_len = 8 yields log_final_height = 18.
        pcs.fri.log_final_poly_len = 8;
        let z: Challenge = challenger.sample_algebra_element();
        let before: Challenge = challenger.clone().sample_algebra_element();

        let res = pcs.open(
            vec![OpeningRequest {
                prover_data: &data,
                points: vec![vec![z]],
            }],
            &mut challenger,
        );
        assert_eq!(
            res.err(),
            Some(HidingFriProverError::Fri(
                FriProverError::InputHeightTooSmall {
                    log_input_height: 18,
                    log_final_height: 18,
                }
            ))
        );
        assert_eq!(challenger.clone().sample_algebra_element::<Challenge>(), before);
        assert!(!data.opened.load(Ordering::Relaxed));
    }

    #[test]
    #[should_panic(expected = "already opened")]
    fn private_commitment_cannot_be_opened_twice_directly() {
        let (pcs, mut challenger) = make_t192_pcs(0x18);
        let data = commit_small_valid(&pcs);
        for _ in 0..2 {
            let z: Challenge = challenger.sample_algebra_element();
            pcs.open(
                vec![OpeningRequest {
                    prover_data: &data,
                    points: vec![vec![z]],
                }],
                &mut challenger,
            )
            .unwrap();
        }
    }

    #[test]
    #[should_panic(expected = "already opened")]
    fn private_commitment_cannot_be_opened_twice_via_clone() {
        let (pcs, mut challenger) = make_t192_pcs(0x19);
        let data = commit_small_valid(&pcs);
        let cloned = data.clone();
        for d in [&data, &cloned] {
            let z: Challenge = challenger.sample_algebra_element();
            pcs.open(
                vec![OpeningRequest {
                    prover_data: d,
                    points: vec![vec![z]],
                }],
                &mut challenger,
            )
            .unwrap();
        }
    }

    #[test]
    #[should_panic(expected = "already opened")]
    fn duplicate_private_requests_in_single_open_refused() {
        let (pcs, mut challenger) = make_t192_pcs(0x1a);
        let data = commit_small_valid(&pcs);
        let cloned = data.clone();
        let z: Challenge = challenger.sample_algebra_element();
        pcs.open(
            vec![
                OpeningRequest {
                    prover_data: &data,
                    points: vec![vec![z]],
                },
                OpeningRequest {
                    prover_data: &cloned,
                    points: vec![vec![z]],
                },
            ],
            &mut challenger,
        )
        .unwrap();
    }

    fn assert_mismatched_prover_data_rejected(change_config: impl FnOnce(&mut StreamingHidingFriPcs)) {
        let (mut pcs, mut challenger) = make_t192_pcs(0x1b);
        let original = commit_small_valid(&pcs);
        let data = original.clone();
        change_config(&mut pcs);

        let domain = TwoAdicMultiplicativeCoset::new(Val::GENERATOR, 8).unwrap();
        let eval_res = catch_unwind(AssertUnwindSafe(|| {
            pcs.get_evaluations_on_domain(&data, 0, domain);
        }));
        let z: Challenge = challenger.sample_algebra_element();
        let before: Challenge = challenger.clone().sample_algebra_element();
        let open_res = catch_unwind(AssertUnwindSafe(|| {
            let _ = pcs.open(
                vec![OpeningRequest {
                    prover_data: &data,
                    points: vec![vec![z]],
                }],
                &mut challenger,
            );
        }));
        assert!(eval_res.is_err(), "get_evaluations_on_domain must reject mismatched config");
        assert!(open_res.is_err(), "open must reject mismatched config");
        assert!(!data.opened.load(Ordering::Relaxed));
        assert!(!original.opened.load(Ordering::Relaxed));
        assert_eq!(challenger.sample_algebra_element::<Challenge>(), before);
    }

    #[test]
    fn prover_data_rejects_changed_random_codeword_count() {
        assert_mismatched_prover_data_rejected(|pcs| pcs.num_random_codewords += 1);
    }

    #[test]
    fn prover_data_rejects_changed_blowup() {
        assert_mismatched_prover_data_rejected(|pcs| pcs.fri.log_blowup -= 1);
    }

    #[test]
    fn prover_data_rejects_tampered_public_log_blowup() {
        let (pcs, mut challenger) = make_t192_pcs(0x1c);
        let mut data = commit_small_valid(&pcs);
        data.log_blowup -= 1;
        let z: Challenge = challenger.sample_algebra_element();
        let open_res = catch_unwind(AssertUnwindSafe(|| {
            let _ = pcs.open(
                vec![OpeningRequest {
                    prover_data: &data,
                    points: vec![vec![z]],
                }],
                &mut challenger,
            );
        }));
        assert!(open_res.is_err(), "open must reject tampered public log_blowup");
        assert!(!data.opened.load(Ordering::Relaxed));
    }

    #[test]
    fn prover_data_rejects_forged_public_log_blowup_matching_pcs() {
        let (mut pcs, mut challenger) = make_t192_pcs(0x1d);
        let mut data = commit_small_valid(&pcs);
        pcs.fri.log_blowup -= 1;
        data.log_blowup = pcs.fri.log_blowup;
        let z: Challenge = challenger.sample_algebra_element();
        let open_res = catch_unwind(AssertUnwindSafe(|| {
            let _ = pcs.open(
                vec![OpeningRequest {
                    prover_data: &data,
                    points: vec![vec![z]],
                }],
                &mut challenger,
            );
        }));
        assert!(open_res.is_err(), "open must reject forged public log_blowup");
        assert!(!data.opened.load(Ordering::Relaxed));
    }
}

#[cfg(test)]
#[path = "hiding_tests.rs"]
mod hiding_tests;
