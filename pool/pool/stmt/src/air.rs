//! The pool's withdrawal statement as an AIR (M0 prototype).
//!
//! Proves knowledge of sk, nk, r, a 20-bit leaf index and 20 sibling digests such that
//!   ak = P(sk | tag_ak),  N = P(nk | tag_nf),  t = P(nk | r),  C = P(ak | t),
//!   MerklePath(C, index, siblings) = root
//! where P(a | b) is a Poseidon2 permutation of the state [a, b, capacity tag, 0..] truncated to the
//! first D elements (compression mode). Public values: root (D), N (D), recipient (16 x 16-bit limbs),
//! mode (1). The recipient and mode enter no constraint: they are bound through the Fiat-Shamir
//! transcript, which absorbs every public value before the first challenge (Plonky3 `constraint_phase`).
//!
//! One permutation per row (Plonky3's stock `Poseidon2Air`, unmodified, evaluated through
//! `SubAirBuilder` on columns 0..P). Extra columns: sibling (D), index bit (1), carry (D).
//! Row r: 0 ak, 1 N, 2 t, 3 C, 4..=23 Merkle levels 0..=19. Rows 24.. are padding permutations of a
//! zero state, unconstrained beyond Poseidon2 itself. Row roles come from periodic columns whose period
//! is the whole trace height, so the verifier evaluates them; nothing about the layout is prover-chosen.

use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;

use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{PrimeCharacteristicRing, PrimeField};
use p3_matrix::dense::RowMajorMatrix;
use p3_poseidon2::GenericPoseidon2LinearLayers;
use p3_poseidon2_air::{Poseidon2Air, RoundConstants, generate_trace_rows, num_cols};
use p3_uni_stark::SubAirBuilder;

pub const DEPTH: usize = 20;
pub const ROWS_USED: usize = 4 + DEPTH;
pub const RECIP_LIMBS: usize = 16;

// periodic column indices
const S_AK: usize = 0; // row 0: ak row (single input), carry = out
const S_NF: usize = 1; // row 1: nullifier row (single input), out = N
const S_NK: usize = 2; // row 1 -> 2: next.left = local.left (nk reused)
const S_T2CM: usize = 3; // row 2 -> 3: next.right = local.out (t feeds C)
const S_CARRY: usize = 4; // rows 0..=2 -> next: carry constant
const S_CM: usize = 5; // row 3: left = carry (ak)
const S_CHAIN: usize = 6; // rows 3..=22 -> next Merkle row: next inputs = ordered (out, sibling)
const S_M: usize = 7; // rows 4..=23: bit is boolean
const S_ROOT: usize = 8; // row 23: out = root
const TAG: usize = 9; // capacity tag per row (used when WIDTH > 2D)
const RTAG: usize = 10; // right-half tag for single-input rows (used when WIDTH == 2D)
const NUM_PERIODIC: usize = 11;

pub struct PoolAir<
    F: PrimeCharacteristicRing,
    LL,
    const W: usize,
    const SD: u64,
    const SR: usize,
    const HF: usize,
    const PR: usize,
    const D: usize,
> {
    pub p2: Poseidon2Air<F, LL, W, SD, SR, HF, PR>,
    pub constants: Box<RoundConstants<F, W, HF, PR>>,
    pub height: usize,
    periodic: Vec<Vec<F>>,
}

pub struct Witness<F, const D: usize> {
    pub sk: [F; D],
    pub nk: [F; D],
    pub r: [F; D],
    pub v_in: u64,
    pub v_out: u64,
    pub pre_out: [F; D],
    pub index: u32,
    pub siblings: [[F; D]; DEPTH],
}

impl<F, LL, const W: usize, const SD: u64, const SR: usize, const HF: usize, const PR: usize, const D: usize>
    PoolAir<F, LL, W, SD, SR, HF, PR, D>
where
    F: PrimeField,
    LL: GenericPoseidon2LinearLayers<W>,
{
    pub const P: usize = num_cols::<W, SD, SR, HF, PR>();
    pub const WIDTH: usize = Self::P + 2 * D + 1;
    pub const NUM_PUBLIC: usize = 2 * D + RECIP_LIMBS + 1;

    pub fn new(constants: Box<RoundConstants<F, W, HF, PR>>, height: usize) -> Self {
        assert!(height.is_power_of_two() && height >= 32);
        assert!(W > 2 * D, "wide AIR requires capacity; use secure NarrowAir for T256");
        let mut per = vec![vec![F::ZERO; height]; NUM_PERIODIC];
        per[S_AK][0] = F::ONE;
        per[S_NF][1] = F::ONE;
        per[S_NK][1] = F::ONE;
        per[S_T2CM][2] = F::ONE;
        for r in 0..=2 {
            per[S_CARRY][r] = F::ONE;
        }
        per[S_CM][3] = F::ONE;
        for r in 3..=22 {
            per[S_CHAIN][r] = F::ONE;
        }
        for r in 4..=23 {
            per[S_M][r] = F::ONE;
        }
        per[S_ROOT][23] = F::ONE;
        for r in 0..ROWS_USED {
            // distinct domain tags: 1 ak, 2 nf, 3 t, 4 cm, 16 + level for Merkle nodes
            per[TAG][r] = F::from_u64(match r { 0 => 1, 1 => 2, 2 => 3, 3 => 4, _ => 16 + (r as u64 - 4) });
        }
        if W == 2 * D {
            per[RTAG][0] = F::from_u64(1);
            per[RTAG][1] = F::from_u64(2);
        }
        let p2 = Self::mk_p2(&constants);
        Self { p2, constants, height, periodic: per }
    }

    #[inline(never)]
    fn mk_p2(c: &RoundConstants<F, W, HF, PR>) -> Poseidon2Air<F, LL, W, SD, SR, HF, PR> {
        Poseidon2Air::new(c.clone())
    }

    fn row_tag(&self, r: usize) -> F {
        if W > 2 * D { self.periodic[TAG][r] } else { F::ZERO }
    }

    /// Run one permutation in compression mode through the AIR's own trace generator.
    fn perm_row(&self, input: [F; W]) -> (Vec<F>, [F; D]) {
        let m = generate_trace_rows::<F, LL, W, SD, SR, HF, PR>(vec![input], &self.constants, 0);
        let row = m.values;
        let mut out = [F::ZERO; D];
        out.copy_from_slice(&row[Self::P - W..Self::P - W + D]);
        (row, out)
    }

    fn state(&self, r: usize, left: [F; D], right: [F; D]) -> [F; W] {
        let mut s = [F::ZERO; W];
        s[..D].copy_from_slice(&left);
        s[D..2 * D].copy_from_slice(&right);
        if W > 2 * D {
            s[2 * D] = self.row_tag(r);
        }
        s
    }

    fn single_right(&self, r: usize) -> [F; D] {
        let mut x = [F::ZERO; D];
        if W == 2 * D {
            x[0] = self.periodic[RTAG][r];
        }
        x
    }

    /// Build the trace and the public values (root, N, recipient limbs, mode).
    pub fn generate(&self, w: &Witness<F, D>, recipient: &[u8; 32], mode: u8) -> (RowMajorMatrix<F>, Vec<F>) {
        let width = Self::WIDTH;
        let mut values = Vec::with_capacity(self.height * width);
        let zero = [F::ZERO; D];
        let mut push = |pcols: Vec<F>, sib: [F; D], bit: F, carry: [F; D]| {
            values.extend_from_slice(&pcols);
            values.extend_from_slice(&sib);
            values.push(bit);
            values.extend_from_slice(&carry);
        };
        let (r0, ak) = self.perm_row(self.state(0, w.sk, self.single_right(0)));
        push(r0, zero, F::ZERO, ak);
        let (r1, nf) = self.perm_row(self.state(1, w.nk, self.single_right(1)));
        push(r1, zero, F::ZERO, ak);
        let (r2, t) = self.perm_row(self.state(2, w.nk, w.r));
        push(r2, zero, F::ZERO, ak);
        let (r3, mut cur) = self.perm_row(self.state(3, ak, t));
        push(r3, zero, F::ZERO, ak);
        for lvl in 0..DEPTH {
            let b = (w.index >> lvl) & 1;
            let sib = w.siblings[lvl];
            let (l, rr) = if b == 1 { (sib, cur) } else { (cur, sib) };
            let (row, out) = self.perm_row(self.state(4 + lvl, l, rr));
            push(row, sib, F::from_u32(b), zero);
            cur = out;
        }
        for _ in ROWS_USED..self.height {
            let (row, _) = self.perm_row([F::ZERO; W]);
            push(row, zero, F::ZERO, zero);
        }
        let mut pis = Vec::with_capacity(Self::NUM_PUBLIC);
        pis.extend_from_slice(&cur);
        pis.extend_from_slice(&nf);
        for i in 0..RECIP_LIMBS {
            pis.push(F::from_u32(u16::from_le_bytes([recipient[2 * i], recipient[2 * i + 1]]) as u32));
        }
        pis.push(F::from_u32(mode as u32));
        (RowMajorMatrix::new(values, width), pis)
    }

    /// Native Merkle node, same compression as the AIR's Merkle rows (used to build test trees).
    pub fn node(&self, level: usize, left: [F; D], right: [F; D]) -> [F; D] {
        self.perm_row(self.state(4 + level, left, right)).1
    }
    pub fn leaf(&self, sk: [F; D], nk: [F; D], r: [F; D]) -> [F; D] {
        let ak = self.perm_row(self.state(0, sk, self.single_right(0))).1;
        let t = self.perm_row(self.state(2, nk, r)).1;
        self.perm_row(self.state(3, ak, t)).1
    }
}

impl<F, LL, const W: usize, const SD: u64, const SR: usize, const HF: usize, const PR: usize, const D: usize> BaseAir<F>
    for PoolAir<F, LL, W, SD, SR, HF, PR, D>
where
    F: PrimeField,
    LL: GenericPoseidon2LinearLayers<W> + Sync,
{
    fn width(&self) -> usize {
        Self::WIDTH
    }
    fn num_periodic_columns(&self) -> usize {
        NUM_PERIODIC
    }
    fn periodic_columns(&self) -> Cow<'_, [Vec<F>]> {
        Cow::Borrowed(&self.periodic)
    }
    fn main_next_row_columns(&self) -> Vec<usize> {
        let mut v: Vec<usize> = (0..2 * D).collect();
        v.extend(Self::P + D + 1..Self::P + 2 * D + 1);
        v.extend(Self::P..Self::P + D + 1);
        v.sort_unstable();
        v
    }
    fn max_constraint_degree(&self) -> Option<usize> {
        Some(3)
    }
    fn num_public_values(&self) -> usize {
        Self::NUM_PUBLIC
    }
}

impl<AB, LL, const W: usize, const SD: u64, const SR: usize, const HF: usize, const PR: usize, const D: usize> Air<AB>
    for PoolAir<AB::F, LL, W, SD, SR, HF, PR, D>
where
    AB: AirBuilder,
    AB::F: PrimeField,
    LL: GenericPoseidon2LinearLayers<W> + Sync,
{
    fn eval(&self, builder: &mut AB) {
        let p = Self::P;
        let main = builder.main();
        let local: Vec<AB::Var> = main.current_slice().to_vec();
        let next: Vec<AB::Var> = main.next_slice().to_vec();
        let pv: Vec<AB::PublicVar> = builder.public_values().to_vec();
        let per: Vec<AB::Expr> = builder.periodic_values().iter().map(|&x| x.into()).collect();

        {
            let mut sub = SubAirBuilder::<AB, Poseidon2Air<AB::F, LL, W, SD, SR, HF, PR>, AB::Var>::new(builder, 0..p);
            self.p2.eval(&mut sub);
        }

        let inp = |v: &Vec<AB::Var>, i: usize| -> AB::Expr { v[i].into() };
        let out = |v: &Vec<AB::Var>, i: usize| -> AB::Expr { v[p - W + i].into() };
        let sib = |v: &Vec<AB::Var>, i: usize| -> AB::Expr { v[p + i].into() };
        let bit = |v: &Vec<AB::Var>| -> AB::Expr { v[p + D].into() };
        let carry = |v: &Vec<AB::Var>, i: usize| -> AB::Expr { v[p + D + 1 + i].into() };
        let s = |i: usize| per[i].clone();
        let single = s(S_AK) + s(S_NF);

        // capacity: [tag, 0, ...] on every row (only when the width leaves room)
        if W > 2 * D {
            builder.assert_eq(inp(&local, 2 * D), s(TAG));
            for i in 2 * D + 1..W {
                builder.assert_zero(inp(&local, i));
            }
        }
        for i in 0..D {
            // single-input rows: right half is the fixed tag vector
            let rt = if i == 0 { s(RTAG) } else { AB::Expr::ZERO };
            builder.assert_zero(single.clone() * (inp(&local, D + i) - rt));
            // ak row: carry = out
            builder.assert_zero(s(S_AK) * (carry(&local, i) - out(&local, i)));
            // nullifier row: out = N
            builder.assert_zero(s(S_NF) * (out(&local, i) - pv[D + i].into()));
            // nk reused on the t row
            builder.assert_zero(s(S_NK) * (inp(&next, i) - inp(&local, i)));
            // t feeds the right input of the commitment row
            builder.assert_zero(s(S_T2CM) * (inp(&next, D + i) - out(&local, i)));
            // ak carried to row 3
            builder.assert_zero(s(S_CARRY) * (carry(&next, i) - carry(&local, i)));
            // commitment row: left = ak
            builder.assert_zero(s(S_CM) * (inp(&local, i) - carry(&local, i)));
            // Merkle chain: next = bit ? (sib, out) : (out, sib)
            let b = bit(&next);
            let o = out(&local, i);
            let sb = sib(&next, i);
            builder.assert_zero(s(S_CHAIN) * (inp(&next, i) - o.clone() - b.clone() * (sb.clone() - o.clone())));
            builder.assert_zero(s(S_CHAIN) * (inp(&next, D + i) - sb.clone() - b * (o - sb)));
            // root
            builder.assert_zero(s(S_ROOT) * (out(&local, i) - pv[i].into()));
        }
        let b = bit(&local);
        builder.assert_zero(s(S_M) * b.clone() * (b - AB::Expr::ONE));
    }
}
