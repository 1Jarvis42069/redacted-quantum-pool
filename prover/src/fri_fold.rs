//! Wasm-only FRI fold. Same scalar formula as `TwoAdicFriFolding::fold_matrix`
//! (the path this target already takes: packing width is 1), with each row
//! written by `parallel_for`. The coordinator still squares beta and swaps
//! buffers between rounds, so the transcript and the field words stay in the
//! stock order.

use core::fmt::Debug;
use core::marker::PhantomData;

use p3_field::{ExtensionField, PackedValue, TwoAdicField};
use p3_fri::{FriFoldingStrategy, TwoAdicFriFolding};
use p3_matrix::Matrix;
use p3_util::{log2_strict_usize, reverse_slice_index_bits};

pub struct ParallelTwoAdicFolding<InputProof, InputError>(
    pub PhantomData<(InputProof, InputError)>,
);

impl<F, InputProof, InputError, EF> FriFoldingStrategy<F, EF>
    for ParallelTwoAdicFolding<InputProof, InputError>
where
    F: TwoAdicField,
    InputProof: Sync,
    InputError: Debug + Sync,
    EF: ExtensionField<F>,
{
    type InputProof = InputProof;
    type InputError = InputError;

    fn extra_query_index_bits(&self) -> usize {
        0
    }

    fn fold_row(
        &self,
        index: usize,
        log_height: usize,
        log_arity: usize,
        beta: EF,
        evals: impl Iterator<Item = EF>,
    ) -> EF {
        TwoAdicFriFolding::<InputProof, InputError>(PhantomData).fold_row(
            index,
            log_height,
            log_arity,
            beta,
            evals,
        )
    }

    fn fold_matrix<M: Matrix<EF>>(&self, beta: EF, log_arity: usize, m: M) -> Vec<EF> {
        // simd128 is not in this wasm target. If a future build grows a packing,
        // keep the stock kernel, packed path included, instead of diverging.
        if F::Packing::WIDTH > 1 {
            return TwoAdicFriFolding::<InputProof, InputError>(PhantomData).fold_matrix(
                beta, log_arity, m,
            );
        }
        if log_arity == 1 {
            fold_arity_one(beta, &m)
        } else {
            fold_arity_high(beta, log_arity, &m)
        }
    }
}

fn fold_arity_one<F, EF, M>(beta: EF, m: &M) -> Vec<EF>
where
    F: TwoAdicField,
    EF: ExtensionField<F>,
    M: Matrix<EF>,
{
    let g_inv = F::two_adic_generator(log2_strict_usize(m.height()) + 1).inverse();
    let mut halve_inv_powers = g_inv.shifted_powers(F::ONE.halve()).collect_n(m.height());
    reverse_slice_index_bits(&mut halve_inv_powers);

    let mut out = EF::zero_vec(m.height());
    let out_ptr = out.as_mut_ptr() as usize;
    let inv_ptr = halve_inv_powers.as_ptr() as usize;
    let m_ptr = m as *const M as usize;
    crate::wasm_pool::parallel_for(m.height(), move |r| {
        let m = unsafe { &*(m_ptr as *const M) };
        let mut row = unsafe { m.row_unchecked(r) }.into_iter();
        let lo = row.next().unwrap();
        let hi = row.next().unwrap();
        let halve_inv_power = unsafe { *(inv_ptr as *const F).add(r) };
        let value = (lo + hi).halve() + (lo - hi) * beta * halve_inv_power;
        unsafe {
            *(out_ptr as *mut EF).add(r) = value;
        }
    });
    out
}

fn fold_arity_high<F, EF, M>(beta: EF, log_arity: usize, m: &M) -> Vec<EF>
where
    F: TwoAdicField,
    EF: ExtensionField<F>,
    M: Matrix<EF>,
{
    debug_assert!(m.width().is_multiple_of(2));
    let pairs_per_row = m.width() / 2;
    let initial_height = m.height() * pairs_per_row;
    let g_inv = F::two_adic_generator(log2_strict_usize(initial_height) + 1).inverse();
    let mut halve_inv_powers = g_inv
        .shifted_powers(F::ONE.halve())
        .collect_n(initial_height);
    reverse_slice_index_bits(&mut halve_inv_powers);

    let mut data = EF::zero_vec(initial_height);
    let height = m.height();
    let data_ptr = data.as_mut_ptr() as usize;
    let inv_ptr = halve_inv_powers.as_ptr() as usize;
    let m_ptr = m as *const M as usize;
    crate::wasm_pool::parallel_for(height, move |r| {
        let m = unsafe { &*(m_ptr as *const M) };
        let mut row = unsafe { m.row_unchecked(r) }.into_iter();
        let out = unsafe {
            core::slice::from_raw_parts_mut((data_ptr as *mut EF).add(r * pairs_per_row), pairs_per_row)
        };
        let inv = unsafe {
            core::slice::from_raw_parts((inv_ptr as *const F).add(r * pairs_per_row), pairs_per_row)
        };
        for (o, &halve_inv_power) in out.iter_mut().zip(inv.iter()) {
            let (Some(lo), Some(hi)) = (row.next(), row.next()) else {
                break;
            };
            *o = (lo + hi).halve() + (lo - hi) * beta * halve_inv_power;
        }
    });

    let mut current_beta = beta.square();
    let mut next_data = EF::zero_vec(initial_height / 2);

    for _ in 1..log_arity {
        let n = data.len() / 2;
        let dst = next_data.as_mut_ptr() as usize;
        let src = data.as_ptr() as usize;
        let inv_ptr = halve_inv_powers.as_ptr() as usize;
        crate::wasm_pool::parallel_for(n, move |i| {
            let lo = unsafe { *(src as *const EF).add(2 * i) };
            let hi = unsafe { *(src as *const EF).add(2 * i + 1) };
            let halve_inv_power = unsafe { *(inv_ptr as *const F).add(i) };
            let value = (lo + hi).halve() + (lo - hi) * current_beta * halve_inv_power;
            unsafe {
                *(dst as *mut EF).add(i) = value;
            }
        });
        current_beta = current_beta.square();
        core::mem::swap(&mut data, &mut next_data);
        data.truncate(n);
    }
    data
}
