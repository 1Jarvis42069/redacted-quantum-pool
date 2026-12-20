//! r8 M1 (reviewer-A): the masks that make proofs hiding must really be there. A non-hiding proof is still a valid
//! proof, so soundness tests and the verifier cannot see a zeroed mask. These tests compare each mask family of the
//! streaming PCS with stock Plonky3 v0.8.0 HidingFriPcs, seeded the same way (same `prover_rngs_with_domain`
//! streams, same draw order: trace commit, then quotient LDEs, then the FRI randomization polynomial). Zeroing
//! one family while keeping its RNG draws fails exactly the test named after it. Ported from reviewer's r7 scratch test
//! `a7_stock_mask_polynomials_match` (/tmp/a7-work/prover/src/a7_tests.rs); the probe-based real-proof test there
//! is not ported: it needs instrumentation inside product code and only sees buffers before the probe point.
use super::*;
use p3_field::PrimeField64;
use p3_uni_stark::StarkGenericConfig;
use p3_util::reverse_bits_len;
use pool_stmt::t128s10::try_prover_config_with_domain;

const OS: [u8; 32] = [1; 32];
const DIGEST: [u8; 32] = [2; 32];
const BLIND: [u8; 32] = [3; 32];

fn stock_pcs_config() -> pool_stmt::t128s10::ProverConfig {
    try_prover_config_with_domain(&OS, &DIGEST, &BLIND, 3, 7, 42, &crate::BUILD_PROGRAM_ID, crate::BUILD_GENESIS).unwrap()
}

fn streaming(os: &[u8; 32], blind: &[u8; 32]) -> StreamingHidingFriPcs {
    StreamingHidingFriPcs::new(os, &DIGEST, blind, 3, 7, 42).unwrap()
}

fn trace_domain() -> TwoAdicMultiplicativeCoset<Val> {
    TwoAdicMultiplicativeCoset::new(Val::ONE, 8).unwrap()
}

/// 128 rows x 2 columns; commit doubles the height with random rows and adds 8 random codeword columns.
fn trace_input() -> RowMajorMatrix<Val> {
    RowMajorMatrix::new((0..256).map(|i| Val::from_usize(i + 1)).collect(), 2)
}

fn quotient_inputs() -> Vec<(TwoAdicMultiplicativeCoset<Val>, RowMajorMatrix<Val>)> {
    let quotient_domain = trace_domain().create_disjoint_domain(128 * 8);
    quotient_domain
        .split_domains(8)
        .into_iter()
        .enumerate()
        .map(|(i, d)| (d, RowMajorMatrix::new((0..128 * 8).map(|j| Val::from_usize(i * 1024 + j)).collect(), 8)))
        .collect()
}

/// Streaming trace commitment evaluated back on the small coset (all columns, codewords included).
fn streaming_trace_evals(pcs: &StreamingHidingFriPcs) -> RowMajorMatrix<Val> {
    let (_, data) = Pcs::<Challenge, Challenger>::commit(pcs, [(trace_domain(), trace_input())]).unwrap();
    pcs.dft.dft_batch(data.coeffs[0].clone()).to_row_major_matrix()
}

fn small_coset() -> TwoAdicMultiplicativeCoset<Val> {
    TwoAdicMultiplicativeCoset::new(Val::GENERATOR, 8).unwrap()
}

#[test]
fn hiding_trace_masks_match_stock() {
    let stock_config = stock_pcs_config();
    let stock = stock_config.pcs();
    let stream = streaming(&OS, &BLIND);
    let (_, sd) = Pcs::<Challenge, Challenger>::commit(stock, [(trace_domain(), trace_input())]).unwrap();
    let expected = UnivariateStarkPcs::<Challenge, Challenger>::get_evaluations_on_domain_no_random(stock, &sd, 0, small_coset())
        .to_row_major_matrix();
    let actual = streaming_trace_evals(&stream);
    assert_eq!(expected.width(), 10, "2 trace columns + 8 random codewords");
    assert!(expected.values.chunks_exact(10).any(|r| r[2..].iter().any(|v| *v != Val::ZERO)), "stock reference has codewords");
    assert!(expected.values == actual.values, "trace masks: streaming trace random rows/codewords differ from stock HidingFriPcs");
}

#[test]
fn hiding_quotient_masks_match_stock() {
    let stock_config = stock_pcs_config();
    let stock = stock_config.pcs();
    let stream = streaming(&OS, &BLIND);
    // Same draw order as a proof: the trace commit consumes mask RNG first.
    drop(Pcs::<Challenge, Challenger>::commit(stock, [(trace_domain(), trace_input())]).unwrap());
    drop(Pcs::<Challenge, Challenger>::commit(&stream, [(trace_domain(), trace_input())]).unwrap());
    let expected = UnivariateStarkPcs::<Challenge, Challenger>::get_quotient_ldes(stock, quotient_inputs(), 8).unwrap();
    let actual = stream.get_quotient_ldes(quotient_inputs(), 8).unwrap();
    assert_eq!(expected.len(), 8);
    for (i, (lde, coeff)) in expected.iter().zip(&actual).enumerate() {
        for c in [0usize, 1, 17, 1023] {
            let shift = Val::two_adic_generator(18).exp_u64(reverse_bits_len(c, 10) as u64);
            let chunk = stream.dft.coset_dft_batch(coeff.clone(), shift).bit_reverse_rows().to_row_major_matrix();
            let start = c * 256 * 16;
            assert!(
                lde.values[start..start + 256 * 16] == chunk.values[..],
                "quotient masks: streaming quotient {i} chunk {c} differs from stock HidingFriPcs (codewords or independent masks)"
            );
        }
    }
}

#[test]
fn hiding_fri_randomization_matches_stock() {
    let stock_config = stock_pcs_config();
    let stock = stock_config.pcs();
    let stream = streaming(&OS, &BLIND);
    drop(Pcs::<Challenge, Challenger>::commit(stock, [(trace_domain(), trace_input())]).unwrap());
    drop(Pcs::<Challenge, Challenger>::commit(&stream, [(trace_domain(), trace_input())]).unwrap());
    drop(UnivariateStarkPcs::<Challenge, Challenger>::get_quotient_ldes(stock, quotient_inputs(), 8).unwrap());
    drop(stream.get_quotient_ldes(quotient_inputs(), 8).unwrap());
    let (_, sd) = UnivariateStarkPcs::<Challenge, Challenger>::get_opt_randomization_poly_commitment(stock, [trace_domain()]).unwrap().unwrap();
    let (_, td) = stream.get_opt_randomization_poly_commitment([trace_domain()]).unwrap().unwrap();
    let expected = UnivariateStarkPcs::<Challenge, Challenger>::get_evaluations_on_domain_no_random(stock, &sd, 0, small_coset())
        .to_row_major_matrix();
    let actual = stream.dft.dft_batch(td.coeffs[0].clone()).to_row_major_matrix();
    assert_eq!(expected.width(), 16);
    assert!(expected.values.iter().any(|v| *v != Val::ZERO), "stock reference randomization is nonzero");
    assert!(expected.values == actual.values, "FRI randomization: streaming randomization polynomial differs from stock HidingFriPcs");
}

/// Masks are a deterministic function of (domain, os_rand, statement, witness blinding) and change with each secret
/// input: a mask stream that ignored os_rand or the witness blinding would repeat across proofs of one statement.
#[test]
fn hiding_masks_are_seeded_by_os_rand_and_witness_blinding() {
    let base = streaming_trace_evals(&streaming(&OS, &BLIND));
    assert!(base.values == streaming_trace_evals(&streaming(&OS, &BLIND)).values, "same seeds give the same masks");
    assert!(base.values != streaming_trace_evals(&streaming(&[9; 32], &BLIND)).values, "masks must depend on os_rand");
    assert!(base.values != streaming_trace_evals(&streaming(&OS, &[9; 32])).values, "masks must depend on the witness blinding");
    let other_domain = {
        let mut pid = crate::BUILD_PROGRAM_ID;
        pid[0] ^= 1;
        let pcs = StreamingHidingFriPcs::new_for(&OS, &DIGEST, &BLIND, 3, 7, 42, &pid, crate::BUILD_GENESIS).unwrap();
        streaming_trace_evals(&pcs)
    };
    assert!(base.values != other_domain.values, "masks must depend on the deployment domain");
    // The 128 inserted rows (odd rows) are not the input: they carry random values.
    let nonzero = base.values.iter().filter(|v| v.as_canonical_u64() != 0).count();
    assert!(nonzero > base.values.len() / 2, "trace commitment evaluations are mostly nonzero");
}
