//! Round 2: the same withdrawal statement as `air.rs`, laid out one Poseidon2 round per row.
//!
//! T128 retains its capacity-tagged one-permutation compression. T256 (W=8,D=4)
//! uses P(left || tag || 0^3), then absorbs right into the four rate lanes,
//! permutes again while retaining all four capacity lanes, and adds right to
//! the four output lanes (feed-forward). All message links are AIR-constrained.
//! Public values: root (D), N (D), recipient (16 x 16-bit limbs), mode (1), bound by Fiat-Shamir.
//!
//! Layout: block b (64 rows, b = 0..h/64) holds one permutation. Row 64b + j for j < R holds the state
//! before round j (row 64b = the raw input; round 0 first applies the external layer), row 64b + R holds
//! the output, rows R+1..=63 copy it, so the output sits on row 64b + 63, next to the following block's
//! input row. Blocks 0 ak, 1 nf, 2 t, 3 C, 4..=23 Merkle levels 0..=19, the rest padding permutations.
//! Round constants and round-type selectors are period-64 periodic columns; statement roles are
//! periodic columns with period = trace height (evaluated by the verifier, never prover-chosen).
//!
//! Columns: [state W][sbox aux X][sib D][bit 1][carry D], X = W when the S-box is x^7 (one x^3 register
//! per lane keeps the constraint degree at 4) and X = 0 for x^3.

use alloc::borrow::Cow;
use alloc::vec;
use alloc::vec::Vec;
use core::marker::PhantomData;

use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{PrimeCharacteristicRing, PrimeField};
use p3_matrix::dense::RowMajorMatrix;
use p3_poseidon2::GenericPoseidon2LinearLayers;

pub use crate::air::{DEPTH, RECIP_LIMBS, Witness};

pub const BLOCK: usize = 64;
pub const BLOCKS_USED: usize = 6 + DEPTH;
pub const VALUE_LIMBS: usize = 4;

// period-64 columns
const FIRST: usize = 0; // j = 0: external layer, then full round
const FULL: usize = 1; // full rounds other than round 0
const PART: usize = 2; // partial rounds
const COPY: usize = 3; // j = R..=62: next = local
const RC0: usize = 4; // RC0 + k: round constant of lane k at round j (lane 0 only on partial rounds)

// period-height columns (statement roles); index offset after the RC columns
const S_IN: usize = 0; // input row of a used block: capacity = [TAG, 0..]
const TAG: usize = 1;
const S_SINGLE: usize = 2; // input rows of blocks 0, 1: right half = [RTAG, 0..]
const RTAG: usize = 3; // only when W == 2D
const S_NKSET: usize = 4; // row inr(1): sib = left input (nk)
const S_NKHOLD: usize = 5; // rows inr(1)..inr(2): sib carried to the next row
const S_NKUSE: usize = 6; // row inr(2): left input = sib (nk reused for t)
const S_AK: usize = 7; // rows outr(0) & outr(3): carry = out (ak, pre_in)
const S_CARRY: usize = 8; // rows outr(0)..inr(3) & outr(3)..inr(5): carry carried
const S_CM: usize = 9; // rows inr(3) & inr(5): left input = carry (ak -> pre_in, pre_in -> C_in)
const S_NF: usize = 10; // row outr(1): out = N
const S_T2CM: usize = 11; // row outr(2): next right input = out (t -> pre_in)
const S_CHAIN: usize = 12; // output rows of blocks 5..=24: next inputs = ordered (out, sib)
const S_M: usize = 13; // input rows of blocks 6..=25: bit boolean
const S_ROOT: usize = 14; // output row of block 25: out = root
const S_VOUT_BIT0: usize = 15; // row inr(4)-16: sib[0..4] = 0
const S_VOUT_BITS: usize = 16; // rows inr(4)-16..inr(4): forward 16-bit decomp of v_out in sib[0..4]
const S_COUT_IN: usize = 17; // row inr(4): right[0..4] = sib[0..4], right[4..D] = 0
const S_COUT_OUT: usize = 18; // row outr(4): out = pv[C_out]
const S_VOUT_HOLD: usize = 19; // rows inr(4)..inr(5): hold v_out in sib[0..4]
const S_CIN_IN: usize = 20; // row inr(5): right[4..D]=0, signed value conservation, next.sib[0..4]=v_in
const S_VIN_BITS: usize = 21; // rows inr(5)+1..inr(5)+17: backward 16-bit decomp of v_in in sib[0..4]
const S_VIN_BIT0: usize = 22; // row inr(5)+17: sib[0..4] = 0
const S_ABSORB: usize = 23; // first permutation output -> second input (W == 2D)
const S_RIGHT: usize = 24; // hold the right message for absorb and feed-forward (W == 2D)
const NUM_LONG_BASE: usize = 23;
const NUM_LONG: usize = 25;

pub struct NarrowAir<F, LL, const W: usize, const SD: u64, const HF: usize, const PR: usize, const D: usize> {
    pub rc_begin: [[F; W]; HF],
    pub rc_partial: [F; PR],
    pub rc_end: [[F; W]; HF],
    pub height: usize,
    periodic: Vec<Vec<F>>,
    _ll: PhantomData<LL>,
}

impl<F, LL, const W: usize, const SD: u64, const HF: usize, const PR: usize, const D: usize> NarrowAir<F, LL, W, SD, HF, PR, D>
where
    F: PrimeField,
    LL: GenericPoseidon2LinearLayers<W>,
{
    pub const ROUNDS: usize = 2 * HF + PR;
    pub const AUX: usize = if SD == 7 { W } else { 0 };
    pub const C_SIB: usize = W + Self::AUX;
    pub const C_BIT: usize = Self::C_SIB + D;
    pub const C_CARRY: usize = Self::C_BIT + 1;
    pub const C_RIGHT: usize = Self::C_CARRY + D;
    pub const WIDTH: usize = Self::C_RIGHT + if W == 2 * D { D } else { 0 };
    pub const STRIDE: usize = if W == 2 * D { 2 * BLOCK } else { BLOCK };
    /// Public values: root (D) | N (D) | recipient (16) | mode (1) | C_out (D) | pub_amount (4) | pub_sign (1).
    pub const PV_COUT: usize = 2 * D + RECIP_LIMBS + 1;
    pub const PV_PUB: usize = Self::PV_COUT + D;
    pub const PV_SIGN: usize = Self::PV_PUB + VALUE_LIMBS;
    pub const NUM_PUBLIC: usize = Self::PV_SIGN + 1;
    pub const NUM_SHORT: usize = RC0 + W;

    pub fn new(rc_begin: [[F; W]; HF], rc_partial: [F; PR], rc_end: [[F; W]; HF], height: usize) -> Self {
        assert!(SD == 3 || SD == 7);
        assert!(Self::ROUNDS < BLOCK);
        assert!(height.is_power_of_two() && height >= Self::STRIDE * BLOCKS_USED);
        assert!(W >= 2 * D && D >= VALUE_LIMBS);
        let mut per = vec![vec![F::ZERO; BLOCK]; Self::NUM_SHORT];
        for j in 0..Self::ROUNDS {
            if j < HF {
                per[if j == 0 { FIRST } else { FULL }][j] = F::ONE;
                for k in 0..W {
                    per[RC0 + k][j] = rc_begin[j][k];
                }
            } else if j < HF + PR {
                per[PART][j] = F::ONE;
                per[RC0][j] = rc_partial[j - HF];
            } else {
                per[FULL][j] = F::ONE;
                for k in 0..W {
                    per[RC0 + k][j] = rc_end[j - HF - PR][k];
                }
            }
        }
        for j in Self::ROUNDS..BLOCK - 1 {
            per[COPY][j] = F::ONE;
        }
        let mut long = vec![vec![F::ZERO; height]; if W == 2*D {NUM_LONG} else {NUM_LONG_BASE}];
        let inr = |b: usize| Self::STRIDE * b;
        let outr = |b: usize| Self::STRIDE * (b + 1) - 1;
        for b in 0..BLOCKS_USED {
            long[S_IN][inr(b)] = F::ONE;
            long[TAG][inr(b)] = Self::tag(b);
        }
        long[S_SINGLE][inr(0)] = F::ONE;
        long[S_SINGLE][inr(1)] = F::ONE;
        if W == 2 * D {
            // These roles repeat every logical compression, including padding.
            // Keep their true 128-row period: a height-sized S_RIGHT column makes
            // the sparse evaluator scan almost every row of a 4096-row trace.
            long[S_ABSORB]=vec![F::ZERO;Self::STRIDE];
            long[S_ABSORB][BLOCK-1]=F::ONE;
            long[S_RIGHT]=vec![F::ONE;Self::STRIDE];
            long[S_RIGHT][Self::STRIDE-1]=F::ZERO;
        }
        long[S_NKSET][inr(1)] = F::ONE;
        for r in inr(1)..inr(2) {
            long[S_NKHOLD][r] = F::ONE;
        }
        long[S_NKUSE][inr(2)] = F::ONE;
        // Carry ak: outr(0) -> inr(3); carry pre_in: outr(3) -> inr(5).
        long[S_AK][outr(0)] = F::ONE;
        long[S_AK][outr(3)] = F::ONE;
        for r in outr(0)..inr(3) {
            long[S_CARRY][r] = F::ONE;
        }
        for r in outr(3)..inr(5) {
            long[S_CARRY][r] = F::ONE;
        }
        long[S_CM][inr(3)] = F::ONE;
        long[S_CM][inr(5)] = F::ONE;
        long[S_NF][outr(1)] = F::ONE;
        long[S_T2CM][outr(2)] = F::ONE;
        // Block 4 = C_out (range-checked v_out in sib[0..4] on inr(4)-16..=inr(4), held to inr(5)).
        long[S_VOUT_BIT0][inr(4) - 16] = F::ONE;
        for r in inr(4) - 16..inr(4) {
            long[S_VOUT_BITS][r] = F::ONE;
        }
        long[S_COUT_IN][inr(4)] = F::ONE;
        long[S_COUT_OUT][outr(4)] = F::ONE;
        for r in inr(4)..inr(5) {
            long[S_VOUT_HOLD][r] = F::ONE;
        }
        // Block 5 = C_in (signed value conservation at inr(5), backward 16-bit decomp of v_in on inr(5)+1..=inr(5)+17).
        long[S_CIN_IN][inr(5)] = F::ONE;
        for r in inr(5) + 1..inr(5) + 17 {
            long[S_VIN_BITS][r] = F::ONE;
        }
        long[S_VIN_BIT0][inr(5) + 17] = F::ONE;
        // Blocks 5..=24 chain C_in through 20 Merkle levels (blocks 6..=25) to root at outr(25).
        for b in 5..BLOCKS_USED - 1 {
            long[S_CHAIN][outr(b)] = F::ONE;
        }
        for b in 6..BLOCKS_USED {
            long[S_M][inr(b)] = F::ONE;
        }
        long[S_ROOT][outr(BLOCKS_USED - 1)] = F::ONE;
        per.extend(long);
        Self { rc_begin, rc_partial, rc_end, height, periodic: per, _ll: PhantomData }
    }

    /// Internal key for a callback that supplies previously authenticated periodic values.
    /// Table coefficients are unused in that path; preserve the transcript column count.
    pub(crate) fn cached_periodic_key(rc_begin:[[F;W];HF],rc_partial:[F;PR],rc_end:[[F;W];HF],height:usize)->Self {
        Self {rc_begin,rc_partial,rc_end,height,
            periodic:vec![vec![F::ZERO];Self::NUM_SHORT+if W==2*D {NUM_LONG} else {NUM_LONG_BASE}],_ll:PhantomData}
    }
    pub fn periodic_period(&self, col: usize) -> usize {
        if col < Self::NUM_SHORT { BLOCK }
        else if W == 2 * D && (col - Self::NUM_SHORT == S_ABSORB || col - Self::NUM_SHORT == S_RIGHT) { Self::STRIDE }
        else { self.height }
    }
    pub fn periodic_val(&self, col: usize, row: usize) -> F {
        if col < Self::NUM_SHORT {
            return match col {
                FIRST => if row == 0 { F::ONE } else { F::ZERO },
                FULL => if (row > 0 && row < HF) || (row >= HF + PR && row < Self::ROUNDS) { F::ONE } else { F::ZERO },
                PART => if row >= HF && row < HF + PR { F::ONE } else { F::ZERO },
                COPY => if row >= Self::ROUNDS && row < BLOCK - 1 { F::ONE } else { F::ZERO },
                _ => {
                    let k = col - RC0;
                    if row < HF { self.rc_begin[row][k] }
                    else if row < HF + PR { if k == 0 { self.rc_partial[row - HF] } else { F::ZERO } }
                    else if row < Self::ROUNDS { self.rc_end[row - HF - PR][k] }
                    else { F::ZERO }
                }
            };
        }
        let lc = col - Self::NUM_SHORT;
        let inr = |b: usize| Self::STRIDE * b;
        let outr = |b: usize| Self::STRIDE * (b + 1) - 1;
        let bit = |cond: bool| if cond { F::ONE } else { F::ZERO };
        match lc {
            S_IN => bit(row % Self::STRIDE == 0 && row / Self::STRIDE < BLOCKS_USED),
            TAG => if row % Self::STRIDE == 0 && row / Self::STRIDE < BLOCKS_USED { Self::tag(row / Self::STRIDE) } else { F::ZERO },
            S_SINGLE => bit(row == inr(0) || row == inr(1)),
            RTAG => F::ZERO,
            S_NKSET => bit(row == inr(1)),
            S_NKHOLD => bit(row >= inr(1) && row < inr(2)),
            S_NKUSE => bit(row == inr(2)),
            S_AK => bit(row == outr(0) || row == outr(3)),
            S_CARRY => bit((row >= outr(0) && row < inr(3)) || (row >= outr(3) && row < inr(5))),
            S_CM => bit(row == inr(3) || row == inr(5)),
            S_NF => bit(row == outr(1)),
            S_T2CM => bit(row == outr(2)),
            S_CHAIN => bit(row % Self::STRIDE == Self::STRIDE - 1 && (5..BLOCKS_USED - 1).contains(&(row / Self::STRIDE))),
            S_M => bit(row % Self::STRIDE == 0 && (6..BLOCKS_USED).contains(&(row / Self::STRIDE))),
            S_ROOT => bit(row == outr(BLOCKS_USED - 1)),
            S_VOUT_BIT0 => bit(row == inr(4) - 16),
            S_VOUT_BITS => bit(row >= inr(4) - 16 && row < inr(4)),
            S_COUT_IN => bit(row == inr(4)),
            S_COUT_OUT => bit(row == outr(4)),
            S_VOUT_HOLD => bit(row >= inr(4) && row < inr(5)),
            S_CIN_IN => bit(row == inr(5)),
            S_VIN_BITS => bit(row >= inr(5) + 1 && row < inr(5) + 17),
            S_VIN_BIT0 => bit(row == inr(5) + 17),
            S_ABSORB => bit(W == 2 * D && row == BLOCK - 1),
            S_RIGHT => bit(W == 2 * D && row < Self::STRIDE - 1),
            _ => F::ZERO,
        }
    }

    fn sbox(x: F) -> F {
        if SD == 3 { x.cube() } else { x.exp_const_u64::<7>() }
    }

    /// States before each round (R entries) plus the output, and the x^3 register per round.
    pub fn rounds(&self, input: [F; W]) -> (Vec<[F; W]>, Vec<[F; W]>) {
        let mut states = Vec::with_capacity(Self::ROUNDS + 1);
        let mut aux = Vec::with_capacity(Self::ROUNDS);
        let mut s = input;
        for j in 0..Self::ROUNDS {
            states.push(s);
            let mut u = s;
            if j == 0 {
                LL::external_linear_layer(&mut u);
            }
            let mut a = [F::ZERO; W];
            if j < HF || j >= HF + PR {
                let rc = if j < HF { &self.rc_begin[j] } else { &self.rc_end[j - HF - PR] };
                for k in 0..W {
                    u[k] += rc[k];
                    a[k] = u[k].cube();
                    u[k] = Self::sbox(u[k]);
                }
                LL::external_linear_layer(&mut u);
            } else {
                u[0] += self.rc_partial[j - HF];
                a[0] = u[0].cube();
                u[0] = Self::sbox(u[0]);
                LL::internal_linear_layer(&mut u);
            }
            aux.push(a);
            s = u;
        }
        states.push(s);
        (states, aux)
    }

    pub fn permute(&self, input: [F; W]) -> [F; W] {
        *self.rounds(input).0.last().unwrap()
    }

    pub fn tag(b: usize) -> F {
        // Distinct domain tags: 1 ak, 2 nf, 3 t, 4 pre_in, 5 note commitment (C_out & C_in share tag 5 so change is spendable), 16+lvl Merkle.
        F::from_u64(match b { 0 => 1, 1 => 2, 2 => 3, 3 => 4, 4 | 5 => 5, _ => 16 + (b as u64 - 6) })
    }

    fn value_vec(v: u64) -> [F; D] {
        let mut out = [F::ZERO; D];
        for j in 0..VALUE_LIMBS {
            out[j] = F::from_u32(((v >> (16 * j)) & 0xffff) as u32);
        }
        out
    }

    fn state(b: usize, left: [F; D], right: [F; D]) -> [F; W] {
        let mut s = [F::ZERO; W];
        s[..D].copy_from_slice(&left);
        if W == 2 * D {
            s[D] = Self::tag(b); // four capacity lanes: tag, 0, 0, 0
        } else {
            s[D..2 * D].copy_from_slice(&right);
            s[2 * D] = Self::tag(b);
        }
        s
    }

    fn single_right(b: usize) -> [F; D] {
        let _ = b;
        [F::ZERO; D]
    }

    fn compress(&self, b: usize, left: [F; D], right: [F; D]) -> [F; D] {
        let mut o = self.permute(Self::state(b, left, right));
        if W == 2 * D {
            for i in 0..D { o[i] += right[i]; }
            o = self.permute(o); // preserve first permutation's capacity
            return core::array::from_fn(|i| o[i] + right[i]); // feed-forward
        }
        core::array::from_fn(|i| o[i])
    }

    pub fn node(&self, level: usize, left: [F; D], right: [F; D]) -> [F; D] {
        self.compress(6 + level, left, right)
    }
    pub fn pre_commit(&self, sk: [F; D], nk: [F; D], r: [F; D]) -> [F; D] {
        let ak = self.compress(0, sk, Self::single_right(0));
        let t = self.compress(2, nk, r);
        self.compress(3, ak, t)
    }
    pub fn commit_note(&self, pre: [F; D], value: u64) -> [F; D] {
        self.compress(5, pre, Self::value_vec(value))
    }
    pub fn leaf(&self, sk: [F; D], nk: [F; D], r: [F; D], value: u64) -> [F; D] {
        let pre = self.pre_commit(sk, nk, r);
        self.commit_note(pre, value)
    }

    /// Build the trace and public values (root, N, recipient limbs, mode, C_out, pub_amount limbs, pub_sign).
    /// `pub_sign == 0` is a public exit (`v_in = v_out + pub_amount`);
    /// `pub_sign == 1` is a public top-up (`v_in + pub_amount = v_out`).
    pub fn generate(&self, w: &Witness<F, D>, recipient: &[u8; 32], mode: u8, pub_amount: u64, pub_sign: u8) -> (RowMajorMatrix<F>, Vec<F>) {
        let width = Self::WIDTH;
        let mut m = vec![F::ZERO; self.height * width];
        let nblocks = self.height / Self::STRIDE;
        let zero = [F::ZERO; D];
        let v_out_vec = Self::value_vec(w.v_out);
        let v_in_vec = Self::value_vec(w.v_in);
        let (mut ak, mut nf, mut t, mut pre_in, mut c_out, mut cur) = (zero, zero, zero, zero, zero, zero);
        for b in 0..nblocks {
            let (left, right) = match b {
                0 => (w.sk, zero),
                1 => (w.nk, zero),
                2 => (w.nk, w.r),
                3 => (ak, t),
                4 => (w.pre_out, v_out_vec),
                5 => (pre_in, v_in_vec),
                _ if b < BLOCKS_USED => {
                    let lvl = b - 6;
                    if (w.index >> lvl) & 1 == 1 { (w.siblings[lvl], cur) } else { (cur, w.siblings[lvl]) }
                }
                _ => (zero, zero),
            };
            let input = if b < BLOCKS_USED { Self::state(b, left, right) } else { [F::ZERO; W] };
            let (mut states, mut aux) = self.rounds(input);
            let mut output = *states.last().unwrap();
            if W == 2 * D {
                for i in 0..D { output[i] += right[i]; }
                let (s2,a2) = self.rounds(output);
                // Pad each permutation to 64 rows, then absorb on the boundary.
                states.resize(BLOCK, *states.last().unwrap());
                aux.resize(BLOCK, [F::ZERO; W]);
                states.extend(s2); aux.extend(a2);
                output = *states.last().unwrap();
            }
            for j in 0..Self::STRIDE {
                let row = &mut m[(Self::STRIDE*b+j)*width..(Self::STRIDE*b+j+1)*width];
                row[..W].copy_from_slice(&states[j.min(states.len()-1)]);
                if Self::AUX > 0 && j % BLOCK < Self::ROUNDS {
                    row[W..W+Self::AUX].copy_from_slice(&aux[j]);
                }
                if W == 2 * D { row[Self::C_RIGHT..Self::C_RIGHT+D].copy_from_slice(&right); }
            }
            let o = core::array::from_fn(|i| output[i] + if W == 2*D {right[i]} else {F::ZERO});
            match b { 0=>ak=o, 1=>nf=o, 2=>t=o, 3=>pre_in=o, 4=>c_out=o, _ if b<BLOCKS_USED=>cur=o, _=>{} }
            if (6..BLOCKS_USED).contains(&b) {
                let lvl=b-6;
                let row=&mut m[Self::STRIDE*b*width..(Self::STRIDE*b+1)*width];
                row[Self::C_SIB..Self::C_SIB+D].copy_from_slice(&w.siblings[lvl]);
                row[Self::C_BIT]=F::from_u32((w.index>>lvl)&1);
            }
        }
        // Hold nk (block 1 -> 2), ak (block 0 -> 3), pre_in (block 3 -> 5).
        for r in Self::STRIDE..=2*Self::STRIDE {
            m[r*width+Self::C_SIB..r*width+Self::C_SIB+D].copy_from_slice(&w.nk);
        }
        for r in Self::STRIDE-1..=3*Self::STRIDE {
            m[r*width+Self::C_CARRY..r*width+Self::C_CARRY+D].copy_from_slice(&ak);
        }
        for r in 4*Self::STRIDE-1..=5*Self::STRIDE {
            m[r*width+Self::C_CARRY..r*width+Self::C_CARRY+D].copy_from_slice(&pre_in);
        }
        // Forward 16-bit decomposition of v_out on sib[0..4] in rows inr(4)-16..=inr(4), then hold to inr(5).
        let inr4 = 4 * Self::STRIDE;
        let inr5 = 5 * Self::STRIDE;
        for j in 0..VALUE_LIMBS {
            let limb = ((w.v_out >> (16 * j)) & 0xffff) as u32;
            let mut acc = 0u32;
            m[(inr4 - 16) * width + Self::C_SIB + j] = F::ZERO;
            for step in 0..16 {
                let bit = (limb >> (15 - step)) & 1;
                acc = (acc << 1) | bit;
                m[(inr4 - 16 + step + 1) * width + Self::C_SIB + j] = F::from_u32(acc);
            }
            for r in inr4..=inr5 {
                m[r * width + Self::C_SIB + j] = F::from_u32(limb);
            }
        }
        // Carry bits c_0, c_1, c_2 placed on row inr(5)+1 in C_CARRY[0..3].
        let mut carry = 0u32;
        for j in 0..VALUE_LIMBS {
            let a_limb = if pub_sign == 0 { ((w.v_out >> (16 * j)) & 0xffff) as u32 } else { ((w.v_in >> (16 * j)) & 0xffff) as u32 };
            let p_limb = ((pub_amount >> (16 * j)) & 0xffff) as u32;
            let sum = a_limb + p_limb + carry;
            carry = sum >> 16;
            if j < VALUE_LIMBS - 1 {
                m[(inr5 + 1) * width + Self::C_CARRY + j] = F::from_u32(carry);
            }
        }
        // Backward 16-bit decomposition of v_in on sib[0..4] in rows inr(5)+1..=inr(5)+17.
        for j in 0..VALUE_LIMBS {
            let mut acc = ((w.v_in >> (16 * j)) & 0xffff) as u32;
            for step in 0..=16 {
                m[(inr5 + 1 + step) * width + Self::C_SIB + j] = F::from_u32(acc);
                acc >>= 1;
            }
        }
        let mut pis = Vec::with_capacity(Self::NUM_PUBLIC);
        pis.extend_from_slice(&cur);
        pis.extend_from_slice(&nf);
        for i in 0..RECIP_LIMBS {
            pis.push(F::from_u32(u16::from_le_bytes([recipient[2 * i], recipient[2 * i + 1]]) as u32));
        }
        pis.push(F::from_u32(mode as u32));
        pis.extend_from_slice(&c_out);
        for j in 0..VALUE_LIMBS {
            pis.push(F::from_u32(((pub_amount >> (16 * j)) & 0xffff) as u32));
        }
        pis.push(F::from_u32(pub_sign as u32));
        (RowMajorMatrix::new(m, width), pis)
    }
}

impl<F, LL, const W: usize, const SD: u64, const HF: usize, const PR: usize, const D: usize> BaseAir<F>
    for NarrowAir<F, LL, W, SD, HF, PR, D>
where
    F: PrimeField,
    LL: GenericPoseidon2LinearLayers<W> + Sync,
{
    fn width(&self) -> usize {
        Self::WIDTH
    }
    fn num_periodic_columns(&self) -> usize {
        Self::NUM_SHORT + if W == 2*D {NUM_LONG} else {NUM_LONG_BASE}
    }
    fn periodic_columns(&self) -> Cow<'_, [Vec<F>]> {
        Cow::Borrowed(&self.periodic)
    }
    fn main_next_row_columns(&self) -> Vec<usize> {
        let mut v: Vec<usize> = (0..W).collect();
        v.extend(Self::C_SIB..Self::WIDTH);
        v
    }
    fn max_constraint_degree(&self) -> Option<usize> {
        Some(4)
    }
    fn num_public_values(&self) -> usize {
        Self::NUM_PUBLIC
    }
}

impl<AB, LL, const W: usize, const SD: u64, const HF: usize, const PR: usize, const D: usize> Air<AB>
    for NarrowAir<AB::F, LL, W, SD, HF, PR, D>
where
    AB: AirBuilder,
    AB::F: PrimeField,
    LL: GenericPoseidon2LinearLayers<W> + Sync,
{
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local: Vec<AB::Expr> = main.current_slice().iter().map(|&v| v.into()).collect();
        let next: Vec<AB::Expr> = main.next_slice().iter().map(|&v| v.into()).collect();
        let pv: Vec<AB::Expr> = builder.public_values().iter().map(|&v| v.into()).collect();
        let per: Vec<AB::Expr> = builder.periodic_values().iter().map(|&x| x.into()).collect();
        let ns = Self::NUM_SHORT;
        let p = |i: usize| per[i].clone();
        let l = |i: usize| per[ns + i].clone();

        // ---- Poseidon2 rounds ----
        let s: [AB::Expr; W] = core::array::from_fn(|k| local[k].clone());
        let n: [AB::Expr; W] = core::array::from_fn(|k| next[k].clone());
        Self::eval_full_round(builder, &s, &n, &local, &per, p(FIRST), true);
        Self::eval_full_round(builder, &s, &n, &local, &per, p(FULL), false);
        Self::eval_part_round(builder, &s, &n, &local, &per);
        for k in 0..W {
            Self::assert_sel(builder, p(COPY), n[k].clone() - s[k].clone());
        }

        if W == 2 * D {
            for i in 0..W {
                let absorb = if i < D { local[Self::C_RIGHT+i].clone() } else { AB::Expr::ZERO };
                Self::assert_sel(builder, l(S_ABSORB), n[i].clone()-s[i].clone()-absorb);
            }
            for i in 0..D {
                Self::assert_sel(builder, l(S_RIGHT), next[Self::C_RIGHT+i].clone()-local[Self::C_RIGHT+i].clone());
            }
        }
        Self::eval_statement(builder, &local, &next, &pv, &per[ns..]);
        Self::eval_values(builder, &local, &next, &pv, &per[ns..]);
    }
}

impl<F, LL, const W: usize, const SD: u64, const HF: usize, const PR: usize, const D: usize> NarrowAir<F, LL, W, SD, HF, PR, D>
where
    F: PrimeField,
    LL: GenericPoseidon2LinearLayers<W>,
{
    #[inline(never)]
    fn expr_add<AB: AirBuilder<F = F>>(a: AB::Expr, b: AB::Expr) -> AB::Expr { a + b }
    #[inline(never)]
    fn expr_sub<AB: AirBuilder<F = F>>(a: AB::Expr, b: AB::Expr) -> AB::Expr { a - b }
    #[inline(never)]
    fn expr_mul<AB: AirBuilder<F = F>>(a: AB::Expr, b: AB::Expr) -> AB::Expr { a * b }
    #[inline(never)]
    fn expr_cube<AB: AirBuilder<F = F>>(a: AB::Expr) -> AB::Expr { a.cube() }
    #[inline(never)]
    fn assert_sel<AB: AirBuilder<F = F>>(builder: &mut AB, sel: AB::Expr, val: AB::Expr) {
        builder.assert_zero(sel * val);
    }
    #[inline(never)]
    fn external_layer_expr<AB: AirBuilder<F = F>>(v: &mut [AB::Expr; W]) {
        if W == 24 {
            // Concrete MDSMat4 ([2,3,1,1; 1,2,3,1; 1,1,2,3; 3,1,1,2]) + outer circulant for width 24.
            let m: [[F; 4]; 4] = [
                [F::from_u32(2), F::from_u32(3), F::ONE, F::ONE],
                [F::ONE, F::from_u32(2), F::from_u32(3), F::ONE],
                [F::ONE, F::ONE, F::from_u32(2), F::from_u32(3)],
                [F::from_u32(3), F::ONE, F::ONE, F::from_u32(2)],
            ];
            for c in 0..6 {
                let base = 4 * c;
                let x = [v[base].clone(), v[base + 1].clone(), v[base + 2].clone(), v[base + 3].clone()];
                for i in 0..4 {
                    let mut acc = AB::Expr::ZERO;
                    for j in 0..4 {
                        acc = Self::expr_add::<AB>(acc, x[j].clone() * m[i][j]);
                    }
                    v[base + i] = acc;
                }
            }
            let mut sums = [AB::Expr::ZERO, AB::Expr::ZERO, AB::Expr::ZERO, AB::Expr::ZERO];
            for c in 0..6 {
                for k in 0..4 {
                    sums[k] = Self::expr_add::<AB>(sums[k].clone(), v[4 * c + k].clone());
                }
            }
            for c in 0..6 {
                for k in 0..4 {
                    v[4 * c + k] = Self::expr_add::<AB>(v[4 * c + k].clone(), sums[k].clone());
                }
            }
        } else {
            LL::external_linear_layer(v);
        }
    }
    #[inline(never)]
    fn internal_layer_expr<AB: AirBuilder<F = F>>(v: &mut [AB::Expr; W]) {
        if W == 24 {
            // Exact KoalaBear width-24 Poseidon2 diagonal V (M = J + diag(V)).
            let one = F::ONE;
            let diag: [F; 24] = [
                -F::from_u32(2), one, F::from_u32(2), one.halve(),
                F::from_u32(3), F::from_u32(4), -one.halve(), -F::from_u32(3),
                -F::from_u32(4), one.div_2exp_u64(8), one.div_2exp_u64(2), one.div_2exp_u64(3),
                one.div_2exp_u64(4), one.div_2exp_u64(5), one.div_2exp_u64(6), one.div_2exp_u64(24),
                -one.div_2exp_u64(8), -one.div_2exp_u64(3), -one.div_2exp_u64(4), -one.div_2exp_u64(5),
                -one.div_2exp_u64(6), -one.div_2exp_u64(7), -one.div_2exp_u64(9), -one.div_2exp_u64(24),
            ];
            let mut sum = AB::Expr::ZERO;
            for x in v.iter() {
                sum = Self::expr_add::<AB>(sum, x.clone());
            }
            for i in 0..24 {
                v[i] = Self::expr_add::<AB>(v[i].clone() * diag[i], sum.clone());
            }
        } else {
            LL::internal_linear_layer(v);
        }
    }
    #[inline(never)]
    fn eval_full_round<AB: AirBuilder<F = F>>(
        builder: &mut AB,
        s: &[AB::Expr; W],
        n: &[AB::Expr; W],
        local: &[AB::Expr],
        per: &[AB::Expr],
        sel: AB::Expr,
        apply_pre_mds: bool,
    ) {
        let mut v: [AB::Expr; W] = s.clone();
        if apply_pre_mds {
            Self::external_layer_expr::<AB>(&mut v);
        }
        for k in 0..W {
            let u = v[k].clone() + per[RC0 + k].clone();
            if Self::AUX > 0 {
                let a = local[W + k].clone();
                Self::assert_sel(builder, sel.clone(), a.clone() - Self::expr_cube::<AB>(u.clone()));
                v[k] = Self::expr_mul::<AB>(Self::expr_mul::<AB>(a.clone(), a), u);
            } else {
                v[k] = Self::expr_cube::<AB>(u);
            }
        }
        Self::external_layer_expr::<AB>(&mut v);
        for k in 0..W {
            Self::assert_sel(builder, sel.clone(), n[k].clone() - v[k].clone());
        }
    }
    #[inline(never)]
    fn eval_part_round<AB: AirBuilder<F = F>>(
        builder: &mut AB,
        s: &[AB::Expr; W],
        n: &[AB::Expr; W],
        local: &[AB::Expr],
        per: &[AB::Expr],
    ) {
        let sel = per[PART].clone();
        let mut v = s.clone();
        let u = v[0].clone() + per[RC0].clone();
        if Self::AUX > 0 {
            let a = local[W].clone();
            Self::assert_sel(builder, sel.clone(), a.clone() - Self::expr_cube::<AB>(u.clone()));
            v[0] = Self::expr_mul::<AB>(Self::expr_mul::<AB>(a.clone(), a), u);
        } else {
            v[0] = Self::expr_cube::<AB>(u);
        }
        Self::internal_layer_expr::<AB>(&mut v);
        for k in 0..W {
            Self::assert_sel(builder, sel.clone(), n[k].clone() - v[k].clone());
        }
    }
    #[inline(never)]
    fn eval_statement<AB: AirBuilder<F = F>>(
        builder: &mut AB,
        local: &[AB::Expr],
        next: &[AB::Expr],
        pv: &[AB::Expr],
        long: &[AB::Expr],
    ) {
        let l = |i: usize| long[i].clone();
        let output = |i: usize| if W == 2 * D { Self::expr_add::<AB>(local[i].clone(), local[Self::C_RIGHT + i].clone()) } else { local[i].clone() };
        let right = |v: &[AB::Expr], i: usize| if W == 2 * D { v[Self::C_RIGHT + i].clone() } else { v[D + i].clone() };
        let sib = |v: &[AB::Expr], i: usize| v[Self::C_SIB + i].clone();
        let carry = |v: &[AB::Expr], i: usize| v[Self::C_CARRY + i].clone();
        let capacity = if W == 2 * D { D } else { 2 * D };
        Self::assert_sel(builder, l(S_IN), Self::expr_sub::<AB>(local[capacity].clone(), l(TAG)));
        for i in capacity + 1..W {
            Self::assert_sel(builder, l(S_IN), local[i].clone());
        }
        for i in 0..D {
            let rt = if i == 0 { l(RTAG) } else { AB::Expr::ZERO };
            Self::assert_sel(builder, l(S_SINGLE), Self::expr_sub::<AB>(right(local, i), rt));
            Self::assert_sel(builder, l(S_NKSET), Self::expr_sub::<AB>(sib(local, i), local[i].clone()));
            Self::assert_sel(builder, l(S_NKHOLD), Self::expr_sub::<AB>(sib(next, i), sib(local, i)));
            Self::assert_sel(builder, l(S_NKUSE), Self::expr_sub::<AB>(local[i].clone(), sib(local, i)));
            Self::assert_sel(builder, l(S_AK), Self::expr_sub::<AB>(carry(local, i), output(i)));
            Self::assert_sel(builder, l(S_CARRY), Self::expr_sub::<AB>(carry(next, i), carry(local, i)));
            Self::assert_sel(builder, l(S_CM), Self::expr_sub::<AB>(local[i].clone(), carry(local, i)));
            Self::assert_sel(builder, l(S_NF), Self::expr_sub::<AB>(output(i), pv[D + i].clone()));
            Self::assert_sel(builder, l(S_T2CM), Self::expr_sub::<AB>(right(next, i), output(i)));
            let b = next[Self::C_BIT].clone();
            let o = output(i);
            let sb = sib(next, i);
            Self::assert_sel(builder, l(S_CHAIN), Self::expr_sub::<AB>(Self::expr_sub::<AB>(next[i].clone(), o.clone()), Self::expr_mul::<AB>(b.clone(), Self::expr_sub::<AB>(sb.clone(), o.clone()))));
            Self::assert_sel(builder, l(S_CHAIN), Self::expr_sub::<AB>(Self::expr_sub::<AB>(right(next, i), sb.clone()), Self::expr_mul::<AB>(b, Self::expr_sub::<AB>(o, sb))));
            Self::assert_sel(builder, l(S_ROOT), Self::expr_sub::<AB>(output(i), pv[i].clone()));
            Self::assert_sel(builder, l(S_COUT_OUT), Self::expr_sub::<AB>(output(i), pv[Self::PV_COUT + i].clone()));
        }
        let b = local[Self::C_BIT].clone();
        Self::assert_sel(builder, l(S_M), Self::expr_mul::<AB>(b.clone(), Self::expr_sub::<AB>(b, AB::Expr::ONE)));
    }
    #[inline(never)]
    fn eval_values<AB: AirBuilder<F = F>>(
        builder: &mut AB,
        local: &[AB::Expr],
        next: &[AB::Expr],
        pv: &[AB::Expr],
        long: &[AB::Expr],
    ) {
        let l = |i: usize| long[i].clone();
        let right = |v: &[AB::Expr], i: usize| if W == 2 * D { v[Self::C_RIGHT + i].clone() } else { v[D + i].clone() };
        let sib = |v: &[AB::Expr], i: usize| v[Self::C_SIB + i].clone();
        let carry = |v: &[AB::Expr], i: usize| v[Self::C_CARRY + i].clone();
        // ---- Any-amount 1-to-1 signed value conservation & 16-bit limb range checks ----
        let two = AB::Expr::TWO;
        let base16 = AB::Expr::from_u32(65536);
        let sign = pv[Self::PV_SIGN].clone();
        let sign_dir = Self::expr_sub::<AB>(AB::Expr::ONE, Self::expr_mul::<AB>(two.clone(), sign.clone()));
        Self::assert_sel(builder, l(S_CIN_IN), Self::expr_mul::<AB>(sign.clone(), Self::expr_sub::<AB>(sign, AB::Expr::ONE)));
        for i in VALUE_LIMBS..D {
            Self::assert_sel(builder, l(S_COUT_IN), right(local, i));
            Self::assert_sel(builder, l(S_CIN_IN), right(local, i));
        }
        let c0 = carry(next, 0);
        let c1 = carry(next, 1);
        let c2 = carry(next, 2);
        for c in [&c0, &c1, &c2] {
            Self::assert_sel(builder, l(S_CIN_IN), Self::expr_mul::<AB>(c.clone(), Self::expr_sub::<AB>(c.clone(), AB::Expr::ONE)));
        }
        for j in 0..VALUE_LIMBS {
            Self::assert_sel(builder, l(S_VOUT_BIT0), sib(local, j));
            let bit_out = Self::expr_sub::<AB>(sib(next, j), Self::expr_mul::<AB>(two.clone(), sib(local, j)));
            Self::assert_sel(builder, l(S_VOUT_BITS), Self::expr_mul::<AB>(bit_out.clone(), Self::expr_sub::<AB>(bit_out, AB::Expr::ONE)));
            Self::assert_sel(builder, l(S_COUT_IN), Self::expr_sub::<AB>(right(local, j), sib(local, j)));
            Self::assert_sel(builder, l(S_VOUT_HOLD), Self::expr_sub::<AB>(sib(next, j), sib(local, j)));
            let v_out_j = sib(local, j);
            let v_in_j = right(local, j);
            Self::assert_sel(builder, l(S_CIN_IN), Self::expr_sub::<AB>(sib(next, j), v_in_j.clone()));
            let c_prev = match j { 0 => AB::Expr::ZERO, 1 => c0.clone(), 2 => c1.clone(), _ => c2.clone() };
            let c_cur = match j { 0 => c0.clone(), 1 => c1.clone(), 2 => c2.clone(), _ => AB::Expr::ZERO };
            let lhs = Self::expr_add::<AB>(
                Self::expr_add::<AB>(Self::expr_mul::<AB>(sign_dir.clone(), Self::expr_sub::<AB>(v_out_j, v_in_j)), pv[Self::PV_PUB + j].clone()),
                c_prev,
            );
            Self::assert_sel(builder, l(S_CIN_IN), Self::expr_sub::<AB>(lhs, Self::expr_mul::<AB>(base16.clone(), c_cur)));
            let bit_in = Self::expr_sub::<AB>(sib(local, j), Self::expr_mul::<AB>(two.clone(), sib(next, j)));
            Self::assert_sel(builder, l(S_VIN_BITS), Self::expr_mul::<AB>(bit_in.clone(), Self::expr_sub::<AB>(bit_in, AB::Expr::ONE)));
            Self::assert_sel(builder, l(S_VIN_BIT0), sib(local, j));
        }
    }
}

#[cfg(test)]
mod secure_tests {
    extern crate std;
    use super::*;
    use crate::t256b10::{air, Air, Val};
    #[test]
    fn secure_trace_and_domain_separation() {
        let a=air();
        let w=Witness {
            sk:[Val::from_u64(3);4],nk:[Val::from_u64(5);4],r:[Val::from_u64(7);4],
            v_in:1_000_000_000,v_out:500_000_000,pre_out:[Val::from_u64(19);4],
            index:42,siblings:[[Val::from_u64(11);4];DEPTH],
        };
        let (m,pv)=a.generate(&w,&[9;32],1,500_000_000,0);
        p3_air::check_constraints(&a,&m,&pv);
        let l=[Val::from_u64(13);4];let r=[Val::from_u64(17);4];
        let mut first=[Val::ZERO;8]; first[..4].copy_from_slice(&l);first[4]=Val::from_u64(16);
        let mut mid=a.permute(first);for i in 0..4 {mid[i]+=r[i];}
        let second=a.permute(mid);
        assert_eq!(a.node(0,l,r),core::array::from_fn(|i|second[i]+r[i]),"T256 must retain capacity and feed-forward");
        assert_ne!(a.node(0,l,r),a.node(1,l,r),"T256 Merkle domains must differ");
        let mut old=[Val::ZERO;8];old[..4].copy_from_slice(&l);old[4..].copy_from_slice(&r);
        assert_ne!(a.node(0,l,r),a.permute(old)[..4],"T256 must reject old zero-capacity compression");
    }
    #[test]
    fn signed_value_conservation_and_range_checks() {
        use crate::t128s10::{air as kb_air, Air as KbAir, Val as KbVal};
        let a = kb_air();
        let mk = |v_in: u64, v_out: u64| Witness {
            sk: [KbVal::from_u32(3); 9], nk: [KbVal::from_u32(5); 9], r: [KbVal::from_u32(7); 9],
            v_in, v_out, pre_out: [KbVal::from_u32(19); 9],
            index: 42, siblings: [[KbVal::from_u32(11); 9]; DEPTH],
        };
        let fails = |m: RowMajorMatrix<KbVal>, pv: Vec<KbVal>| {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| p3_air::check_constraints(&a, &m, &pv))).is_err()
        };
        // 1. Valid public exit (sign=0): 1.0 SOL -> 0.5 SOL change + 0.5 SOL public exit (cross-limb borrow!)
        let (m, pv) = a.generate(&mk(1_000_000_000, 500_000_000), &[9; 32], 1, 500_000_000, 0);
        p3_air::check_constraints(&a, &m, &pv);
        // 2. Valid public top-up (sign=1): 0.5 SOL + 0.3 SOL top-up -> 0.8 SOL output (cross-limb carry!)
        let (m, pv) = a.generate(&mk(500_000_000, 800_000_000), &[9; 32], 1, 300_000_000, 1);
        p3_air::check_constraints(&a, &m, &pv);
        // 3. Valid zero-pub private re-randomization (sign=0 and sign=1)
        let (m, pv) = a.generate(&mk(123_456_789, 123_456_789), &[9; 32], 1, 0, 0);
        p3_air::check_constraints(&a, &m, &pv);
        let (m, pv) = a.generate(&mk(123_456_789, 123_456_789), &[9; 32], 1, 0, 1);
        p3_air::check_constraints(&a, &m, &pv);
        // 4. Negative: exit inflation (v_out + pub = v_in + 1)
        let (m, pv) = a.generate(&mk(1_000_000_000, 500_000_001), &[9; 32], 1, 500_000_000, 0);
        assert!(fails(m, pv), "exit inflation must be rejected");
        // 5. Negative: top-up inflation (v_out = v_in + pub + 1)
        let (m, pv) = a.generate(&mk(500_000_000, 800_000_001), &[9; 32], 1, 300_000_000, 1);
        assert!(fails(m, pv), "top-up inflation must be rejected");
        // 6. Negative: wrong sign (sign=1 on exit witness)
        let (m, pv) = a.generate(&mk(1_000_000_000, 500_000_000), &[9; 32], 1, 500_000_000, 1);
        assert!(fails(m, pv), "wrong sign must be rejected");
        // 7. Negative: invalid sign = 2
        let (m, mut pv) = a.generate(&mk(1_000_000_000, 1_000_000_000), &[9; 32], 1, 0, 0);
        pv[KbAir::PV_SIGN] = KbVal::from_u32(2);
        assert!(fails(m, pv), "sign=2 must be rejected");
        // 8. Negative: 64-bit overflow on top-up (v_in = u64::MAX, pub = 1, v_out = 0)
        let (m, pv) = a.generate(&mk(u64::MAX, 0), &[9; 32], 1, 1, 1);
        assert!(fails(m, pv), "u64 top-up overflow must be rejected");
        // 9. Negative: 16-bit limb range violation (try to forge v_out_0 = 65536 in C_out input)
        let (mut m, pv) = a.generate(&mk(1_000_000_000, 500_000_000), &[9; 32], 1, 500_000_000, 0);
        let inr4 = 4 * KbAir::STRIDE;
        m.values[inr4 * KbAir::WIDTH + KbAir::C_SIB] = KbVal::from_u32(65536);
        assert!(fails(m, pv), "16-bit limb overflow on v_out must be rejected");
        // 10. Negative: non-zero unused lane in C_in right half
        let (mut m, pv) = a.generate(&mk(1_000_000_000, 500_000_000), &[9; 32], 1, 500_000_000, 0);
        let inr5 = 5 * KbAir::STRIDE;
        m.values[inr5 * KbAir::WIDTH + 9 + 4] = KbVal::ONE;
        assert!(fails(m, pv), "non-zero high lane in C_in must be rejected");
    }
    #[test]
    fn true_period_matches_height_expansion() {
        use crate::t256b10::Challenge;
        use p3_field::BasedVectorSpace;
        let a=air();let mut expanded=a.periodic.clone();
        for role in [S_ABSORB,S_RIGHT] {
            let column=&a.periodic[Air::NUM_SHORT+role];
            assert_eq!(column.len(),128);
            expanded[Air::NUM_SHORT+role]=column.iter().copied().cycle().take(a.height).collect();
        }
        for z in [Challenge::ZERO,Challenge::ONE,Challenge::from_u64(37),<Challenge as BasedVectorSpace<Val>>::ith_basis_element(1).unwrap()] {
            assert_eq!(crate::sparse::evaluate(&a.periodic,a.height,z),crate::sparse::evaluate(&expanded,a.height,z),"selector period changed the AIR polynomial");
        }
    }
    fn isolated(selector:usize, mutate:impl FnOnce(&mut [Val],&mut [Val],&mut [Val])) -> bool {
        let mut a=air();for col in &mut a.periodic {col.fill(Val::ZERO);}
        a.periodic[Air::NUM_SHORT+selector][0]=Val::ONE;
        let mut m=vec![Val::ZERO;a.height*Air::WIDTH];let mut pv=vec![Val::ZERO;Air::NUM_PUBLIC];
        let (local,rest)=m.split_at_mut(Air::WIDTH);mutate(local,&mut rest[..Air::WIDTH],&mut pv);
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(||p3_air::check_constraints(&a,&RowMajorMatrix::new(m,Air::WIDTH),&pv))).is_err()
    }
    #[test]
    fn capacity_tag_guard() {
        assert!(isolated(S_IN,|l,_,_|l[4]=Val::ONE),"capacity tag guard missing");
    }
    #[test]
    fn capacity_zero_guard() {
        assert!(isolated(S_IN,|l,_,_|l[5]=Val::ONE),"capacity zero guard missing");
    }
    #[test]
    fn absorb_guard() {
        assert!(isolated(S_ABSORB,|_,n,_|n[0]=Val::ONE),"absorb guard missing");
        assert!(isolated(S_ABSORB,|_,n,_|n[4]=Val::ONE),"capacity retention guard missing");
    }
    #[test]
    fn right_hold_guard() {
        assert!(isolated(S_RIGHT,|_,n,_|n[Air::C_RIGHT]=Val::ONE),"right hold guard missing");
    }
    #[test]
    fn feed_forward_constraint() {
        assert!(!isolated(S_ROOT,|l,_,pv|{l[Air::C_RIGHT]=Val::ONE;pv[0]=Val::ONE;}),"feed-forward constraint mismatch");
    }
    #[test]
    fn trace_height_guard() {
        let (b,p,e)=crate::t256b10::round_constants();
        let result=std::panic::catch_unwind(||Air::new(b,p,e,2048));
        let error=match result {Err(error)=>error,Ok(_)=>panic!("trace height guard missing")};
        let message=error.downcast_ref::<std::string::String>().map(|s|s.as_str())
            .or_else(||error.downcast_ref::<&str>().copied()).unwrap_or("");
        assert!(message.contains("height.is_power_of_two()"),"trace height guard missing");
    }
    #[test]
    #[should_panic(expected="wide AIR requires capacity")]
    fn wide_zero_capacity_rejected() {
        let (b,p,e)=crate::t256::round_constants();
        crate::air::PoolAir::<Val,crate::t256::LL,8,7,1,6,44,4>::new(alloc::boxed::Box::new(p3_poseidon2_air::RoundConstants::new(b,p,e)),128);
    }
    #[test]
    fn koalabear24_linear_layers_match_plonky3() {
        use p3_field::BasedVectorSpace;
        use crate::t128s10::{Air as KbAir, Challenge as KbChallenge, LL as KbLL, Val as KbVal};
        type Folder<'a> = p3_uni_stark::VerifierConstraintFolder<'a, crate::t128s10::VerifierConfig>;
        let init: [KbChallenge; 24] = core::array::from_fn(|i| {
            KbChallenge::from_basis_coefficients_fn(|j| KbVal::from_u32(((i * 13 + j * 7 + 1) * 997) as u32))
        });
        let mut a = init;
        let mut b = init;
        KbAir::external_layer_expr::<Folder<'_>>(&mut a);
        KbLL::external_linear_layer(&mut b);
        assert_eq!(a, b, "external linear layer mismatch");
        let mut c = init;
        let mut d = init;
        KbAir::internal_layer_expr::<Folder<'_>>(&mut c);
        KbLL::internal_linear_layer(&mut d);
        assert_eq!(c, d, "internal linear layer mismatch");
    }
}

/// Isolated negative tests for every statement binding of the production KoalaBear AIR (A-D3).
#[cfg(test)]
mod audit_r1_tests {
    extern crate std;
    use super::*;
    use crate::t128s10::{air, Air, Val};
    /// Only `selector` is live, on row 0. True when the constraint system rejects the mutated rows.
    fn isolated(selector: usize, mutate: impl FnOnce(&mut [Val], &mut [Val], &mut [Val])) -> bool {
        let mut a = air();
        for col in &mut a.periodic { col.fill(Val::ZERO); }
        a.periodic[Air::NUM_SHORT + selector][0] = Val::ONE;
        let mut m = std::vec![Val::ZERO; a.height * Air::WIDTH];
        let mut pv = std::vec![Val::ZERO; Air::NUM_PUBLIC];
        let (local, rest) = m.split_at_mut(Air::WIDTH);
        mutate(local, &mut rest[..Air::WIDTH], &mut pv);
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| p3_air::check_constraints(&a, &RowMajorMatrix::new(m, Air::WIDTH), &pv))).is_err()
    }
    const D: usize = 9;
    #[test] fn control_untouched_rows_pass() { for s in 0..NUM_LONG_BASE { assert!(!isolated(s, |_, _, _| {}), "selector {s} rejects the zero trace"); } }
    #[test] fn a1_nullifier_bound_to_public() { for i in 0..D { assert!(isolated(S_NF, |_, _, pv| pv[D + i] = Val::ONE), "N limb {i}"); } }
    #[test] fn a2_root_bound_to_public() { for i in 0..D { assert!(isolated(S_ROOT, |_, _, pv| pv[i] = Val::ONE), "root limb {i}"); } }
    #[test] fn a3_cout_bound_to_public() { for i in 0..D { assert!(isolated(S_COUT_OUT, |_, _, pv| pv[Air::PV_COUT + i] = Val::ONE), "C_out limb {i}"); } }
    #[test] fn a4_nk_reused_for_t() { for i in 0..D { assert!(isolated(S_NKUSE, |l, _, _| l[i] = Val::ONE), "nk limb {i}"); } }
    #[test] fn a4b_nk_set_and_hold() {
        for i in 0..D {
            assert!(isolated(S_NKSET, |l, _, _| l[i] = Val::ONE), "nk set {i}");
            assert!(isolated(S_NKHOLD, |_, n, _| n[Air::C_SIB + i] = Val::ONE), "nk hold {i}");
        }
    }
    #[test] fn a5_carry_feeds_commitment() {
        for i in 0..D {
            assert!(isolated(S_CM, |l, _, _| l[i] = Val::ONE), "cm limb {i}");
            assert!(isolated(S_AK, |l, _, _| l[i] = Val::ONE), "ak limb {i}");
            assert!(isolated(S_CARRY, |_, n, _| n[Air::C_CARRY + i] = Val::ONE), "carry hold {i}");
            assert!(isolated(S_T2CM, |l, _, _| l[i] = Val::ONE), "t -> pre_in {i}");
        }
    }
    #[test] fn a6_v_in_range_bits() {
        for j in 0..VALUE_LIMBS {
            assert!(isolated(S_VIN_BITS, |l, _, _| l[Air::C_SIB + j] = Val::TWO), "v_in bit {j}");
            assert!(isolated(S_VIN_BIT0, |l, _, _| l[Air::C_SIB + j] = Val::ONE), "v_in top {j}");
            assert!(isolated(S_VOUT_BITS, |_, n, _| n[Air::C_SIB + j] = Val::TWO), "v_out bit {j}");
            assert!(isolated(S_VOUT_BIT0, |l, _, _| l[Air::C_SIB + j] = Val::ONE), "v_out start {j}");
            assert!(isolated(S_VOUT_HOLD, |_, n, _| n[Air::C_SIB + j] = Val::ONE), "v_out hold {j}");
        }
    }
    #[test] fn a7_v_in_linked_to_c_in() { for j in 0..VALUE_LIMBS { assert!(isolated(S_CIN_IN, |_, n, _| n[Air::C_SIB + j] = Val::ONE), "v_in link {j}"); } }
    #[test] fn a7b_value_lanes_and_public_amount() {
        for j in 0..VALUE_LIMBS {
            assert!(isolated(S_CIN_IN, |_, _, pv| pv[Air::PV_PUB + j] = Val::ONE), "pub limb {j}");
            assert!(isolated(S_COUT_IN, |l, _, _| l[D + j] = Val::ONE), "v_out into C_out {j}");
        }
        for i in VALUE_LIMBS..D {
            assert!(isolated(S_COUT_IN, |l, _, _| l[D + i] = Val::ONE), "C_out high lane {i}");
            assert!(isolated(S_CIN_IN, |l, _, _| l[D + i] = Val::ONE), "C_in high lane {i}");
        }
        assert!(isolated(S_CIN_IN, |_, _, pv| pv[Air::PV_SIGN] = Val::TWO), "sign boolean");
        for c in 0..3 { assert!(isolated(S_CIN_IN, |_, n, _| n[Air::C_CARRY + c] = Val::TWO), "carry boolean {c}"); }
    }
    #[test] fn a8_path_bit_boolean_and_chain() {
        assert!(isolated(S_M, |l, _, _| l[Air::C_BIT] = Val::TWO), "bit boolean");
        for i in 0..D {
            assert!(isolated(S_CHAIN, |_, n, _| n[i] = Val::ONE), "chain left {i}");
            assert!(isolated(S_CHAIN, |_, n, _| n[D + i] = Val::ONE), "chain right {i}");
            assert!(isolated(S_SINGLE, |l, _, _| l[D + i] = Val::ONE), "single right {i}");
        }
    }
}
