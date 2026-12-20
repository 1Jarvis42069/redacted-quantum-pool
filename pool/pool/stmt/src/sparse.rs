//! Evaluate sparse periodic selectors without building an n-by-columns dense matrix.
//! The subgroup Lagrange basis is (z^n-1)/n * w_i/(z-w_i).
use alloc::{collections::BTreeMap, vec::Vec};
use p3_field::{ExtensionField, TwoAdicField, batch_multiplicative_inverse};

pub fn evaluate<F: TwoAdicField, EF: ExtensionField<F>>(cols: &[Vec<F>], height: usize, point: EF) -> Vec<EF> {
    evaluate_part(cols,height,point,0,usize::MAX)
}
/// Additive partial evaluation over periodic row numbers in [start,end).
pub fn evaluate_part<F:TwoAdicField,EF:ExtensionField<F>>(cols:&[Vec<F>],height:usize,point:EF,start:usize,end:usize)->Vec<EF> {
    let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (i, c) in cols.iter().enumerate() { groups.entry(c.len()).or_default().push(i); }
    let mut result = alloc::vec![EF::ZERO; cols.len()];
    for (period, indices) in groups {
        let log_period = period.trailing_zeros() as usize;
        let z = point.exp_power_of_2(height.trailing_zeros() as usize - log_period);
        let g = F::two_adic_generator(log_period);
        // Only rows in the support of at least one column need a denominator.
        let mut support = Vec::new();
        let mut roots = Vec::new();
        let mut root = F::ONE;
        let mut on_domain = None;
        for row in 0..period {
            if z == EF::from(root) { on_domain = Some(row); }
            if (start..end).contains(&row) && indices.iter().any(|&c| !cols[c][row].is_zero()) {
                support.push(row); roots.push(root);
            }
            root *= g;
        }
        if let Some(row) = on_domain {
            for &c in &indices { result[c] = if (start..end).contains(&row) {EF::from(cols[c][row])} else {EF::ZERO}; }
            continue;
        }
        let diffs: Vec<EF> = roots.iter().map(|&r| z-r).collect();
        let inverses = batch_multiplicative_inverse(&diffs);
        let factor = (z.exp_power_of_2(log_period) - EF::ONE).div_2exp_u64(log_period as u64);
        for ((&row, &r), inv) in support.iter().zip(&roots).zip(inverses) {
            let basis = factor * r * inv;
            for &c in &indices {
                let v = cols[c][row];
                if !v.is_zero() { result[c] += basis * v; }
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use p3_air::BaseAir;
    use p3_commit::{PeriodicColumns, PolynomialSpace};
    use p3_field::{PrimeCharacteristicRing, coset::TwoAdicMultiplicativeCoset};
    macro_rules! check {
        ($target:ident) => {{
            use crate::$target::*;
            let air = air(); let cols = air.periodic_columns();
            let d = TwoAdicMultiplicativeCoset::new(Val::ONE, HEIGHT.trailing_zeros() as usize).unwrap();
            for z in [Challenge::ZERO, Challenge::ONE, Challenge::from_u64(37),
                <Challenge as p3_field::BasedVectorSpace<Val>>::ith_basis_element(1).unwrap(),
                Challenge::from_u64(99) + <Challenge as p3_field::BasedVectorSpace<Val>>::ith_basis_element(2).unwrap()] {
                let reference = d.evaluate_periodic_columns_at(PeriodicColumns::new(&cols, HEIGHT).unwrap(), z);
                assert_eq!(evaluate(&cols, HEIGHT, z), reference);
                let a=evaluate_part(&cols,HEIGHT,z,0,112);let b=evaluate_part(&cols,HEIGHT,z,112,usize::MAX);
                assert_eq!(a.into_iter().zip(b).map(|(a,b)|a+b).collect::<Vec<_>>(),reference,"partial periodic range mismatch");
            }
        }};
    }
    #[test] fn sparse_matches_dense_t128() { check!(t128); }
    #[test] fn sparse_matches_dense_t256() { check!(t256); }
}

/// Verifier-key support lists avoid scanning thousands of known-zero selector rows.
/// Supersets of the nonzero support are sufficient; supplied rows must be unique and sorted.
pub fn evaluate_supported<F:TwoAdicField,EF:ExtensionField<F>>(cols:&[Vec<F>],height:usize,point:EF,supports:&[(usize,Vec<usize>)],start:usize,end:usize)->Vec<EF> {
    evaluate_supported_fn(cols.len(),|c|cols[c].len(),|c,r|cols[c][r],height,point,supports,start,end)
}
#[inline(never)]
fn ef_mul<EF: p3_field::Field>(a: EF, b: EF) -> EF { a * b }
/// Zero-allocation variant of `evaluate_supported`: evaluates periodic columns from an O(1)
/// formula without materializing dense `height`-element Vecs on the 256 KB sBPF heap.
pub fn evaluate_supported_fn<F:TwoAdicField,EF:ExtensionField<F>>(
    num_cols:usize,
    period_of:impl Fn(usize)->usize,
    val_at:impl Fn(usize,usize)->F,
    height:usize,
    point:EF,
    supports:&[(usize,Vec<usize>)],
    start:usize,
    end:usize,
)->Vec<EF> {
    let mut result=alloc::vec![EF::ZERO;num_cols];
    for (period,support) in supports {
        let indices:Vec<_>=(0..num_cols).filter(|&i|period_of(i)==*period).collect();
        let log_period=period.trailing_zeros() as usize;
        let z=point.exp_power_of_2(height.trailing_zeros() as usize-log_period);
        let g=F::two_adic_generator(log_period);
        let active:Vec<_>=support.iter().copied().filter(|r|(start..end).contains(r)).collect();
        if active.is_empty() {continue;}
        let mut roots=Vec::with_capacity(active.len());let mut root=F::ONE;let mut prev=0;
        for &r in &active {root*=g.exp_u64((r-prev) as u64);prev=r;roots.push(root);}
        if let Some(pos)=roots.iter().position(|&r|z==EF::from(r)) {
            for &c in &indices {result[c]=EF::from(val_at(c,active[pos]));}
            continue;
        }
        let inverses=batch_multiplicative_inverse(&roots.iter().map(|&r|z-r).collect::<Vec<_>>());
        let factor=(z.exp_power_of_2(log_period)-EF::ONE).div_2exp_u64(log_period as u64);
        for ((&row,&r),inv) in active.iter().zip(&roots).zip(inverses) {
            let basis=ef_mul(factor*r,inv);
            for &c in &indices {let v=val_at(c,row);if !v.is_zero() {result[c]+=basis*v;}}
        }
    }
    result
}
