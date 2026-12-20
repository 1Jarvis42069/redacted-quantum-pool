//! Append-only on-chain Merkle note tree using Poseidon2 KoalaBear width 24.
//!
//! Matches `NarrowAir::node(level, left, right)` bit-for-bit:
//! - Field: KoalaBear (`p = 2^31 - 2^24 + 1 = 0x7f000001`).
//! - Width `W = 24`, digest `D = 9` field elements (36 bytes, canonical `u32` LE `< p`).
//! - Rounds: `R_F = 12` (`HF = 6` begin + `HF = 6` end), `R_P = 46`, S-box `x^3`.
//! - Constants: HorizenLabs Grain-LFSR (`constants::KB_BEGIN`, `KB_PART`, `KB_END`),
//!   pre-converted to KoalaBear Montgomery form at compile time to avoid per-round conversions on sBPF.
//! - Merkle node compression at `level in 0..DEPTH`:
//!   `state = [left (9), right (9), tag = 16 + level (1), 0 (5)]`, output `permute(state)[0..9]`.
//! - Capacity: `2^20 = 1,048,576` notes (`DEPTH = 20`).

use alloc::vec::Vec;

use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::{GenericPoseidon2LinearLayersKoalaBear, KoalaBear};
use p3_poseidon2::GenericPoseidon2LinearLayers;

use crate::air::DEPTH;
use crate::constants::{KB_BEGIN, KB_END, KB_PART};

pub const TREE_DEPTH: usize = DEPTH;
pub const TREE_CAPACITY: u32 = 1u32 << TREE_DEPTH;
/// Deposits stop here. Payouts may keep appending until `TREE_CAPACITY`.
/// One frontier serves both, and every payout appends a leaf, so spending can
/// still walk the reserved half down to zero. This is a high-water mark.
pub const DEPOSIT_HIGH_WATER: u32 = TREE_CAPACITY / 2;
pub const DIGEST_ELEMS: usize = 9;
pub const DIGEST_BYTES: usize = DIGEST_ELEMS * 4;
pub const KOALABEAR_PRIME: u32 = 0x7f00_0001;

pub type Digest = [KoalaBear; DIGEST_ELEMS];
pub type DigestBytes = [u8; DIGEST_BYTES];

const fn to_kb_2d<const R: usize, const C: usize>(src: &[[u64; C]; R]) -> [[KoalaBear; C]; R] {
    let mut out = [[KoalaBear::ZERO; C]; R];
    let mut r = 0;
    while r < R {
        let mut c = 0;
        while c < C {
            out[r][c] = KoalaBear::new(src[r][c] as u32);
            c += 1;
        }
        r += 1;
    }
    out
}

const fn to_kb_1d<const N: usize>(src: &[u64; N]) -> [KoalaBear; N] {
    let mut out = [KoalaBear::ZERO; N];
    let mut i = 0;
    while i < N {
        out[i] = KoalaBear::new(src[i] as u32);
        i += 1;
    }
    out
}

const fn to_kb_2d_u32<const R: usize, const C: usize>(src: &[[u32; C]; R]) -> [[KoalaBear; C]; R] {
    let mut out = [[KoalaBear::ZERO; C]; R];
    let mut r = 0;
    while r < R {
        let mut c = 0;
        while c < C {
            out[r][c] = KoalaBear::new(src[r][c]);
            c += 1;
        }
        r += 1;
    }
    out
}

const KB_BEGIN_M: [[KoalaBear; 24]; 6] = to_kb_2d(&KB_BEGIN);
const KB_PART_M: [KoalaBear; 46] = to_kb_1d(&KB_PART);
const KB_END_M: [[KoalaBear; 24]; 6] = to_kb_2d(&KB_END);

/// Precomputed zero-subtree digests `ZERO[0..=20]` (canonical `u32` limbs).
/// `ZERO[0] = [0; 9]`, `ZERO[lvl + 1] = hash_node(lvl, ZERO[lvl], ZERO[lvl])`.
/// `ZERO[20]` is the empty tree root.
pub const ZERO_HASHES_U32: [[u32; DIGEST_ELEMS]; TREE_DEPTH + 1] = [
    [0, 0, 0, 0, 0, 0, 0, 0, 0], // level 0
    [1177985071, 841874785, 1559739610, 1500953972, 1539772964, 1308601669, 52134112, 1142079933, 427379387], // level 1
    [1104594624, 1855983868, 395093705, 257607628, 1416533957, 1886607661, 1089958745, 1759085237, 1240496942], // level 2
    [1033892144, 936323235, 1468508932, 391678846, 498731766, 888075700, 1856733449, 797782077, 339611747], // level 3
    [36247146, 700583588, 705447817, 733413851, 969480500, 1511821584, 1705428211, 793938047, 1307499755], // level 4
    [875475004, 1938459802, 1989915981, 310985620, 846859471, 209140563, 1248825569, 561336020, 782369046], // level 5
    [331860907, 319572685, 1383595877, 1788871100, 1972990766, 2037115321, 782387783, 396517889, 1482454738], // level 6
    [326244396, 342375930, 615966662, 1683036065, 1063072588, 1803313552, 1490723409, 1462854940, 415647002], // level 7
    [1575630717, 255493694, 1328189862, 1514101584, 1837108544, 550914885, 33323659, 579515976, 1859119157], // level 8
    [1993757633, 1063533582, 1806161274, 2068564528, 2037119677, 2082291921, 538515714, 138454846, 1314509], // level 9
    [171103293, 970390412, 1571562622, 1668288089, 1493532036, 1454186813, 984261429, 489432885, 1035220904], // level 10
    [328403132, 655757131, 1768392861, 1357216427, 1348949073, 113691494, 1328164513, 1889933247, 361374981], // level 11
    [246698497, 1120334855, 1359052891, 1515746624, 1884086514, 1821375435, 1861768161, 1063686472, 964143162], // level 12
    [1609817072, 491941733, 1370995089, 284051845, 436417263, 915385338, 474201031, 759511037, 357402969], // level 13
    [513077258, 128390113, 1176796189, 1863086708, 1749761780, 1168926828, 783142813, 90020157, 1195219302], // level 14
    [245011744, 1850515138, 432796249, 1105554727, 209025469, 1014818793, 1491554276, 1991976387, 914014189], // level 15
    [334490233, 1760342821, 845574382, 485032781, 1254393833, 1558133275, 1584007908, 266478293, 1422278729], // level 16
    [1970030215, 1972233083, 910432515, 435307564, 1042192996, 1068603899, 161298052, 919025289, 1814748271], // level 17
    [1717462434, 1767959589, 850640374, 2112746067, 1328917420, 55741172, 47448852, 901243795, 1937147935], // level 18
    [2061016004, 1574277886, 228176674, 1015118686, 92803287, 1485288613, 2119012967, 1099881607, 605258654], // level 19
    [161128268, 1471288321, 635774934, 362968931, 338092530, 705258175, 1205794646, 256721004, 145002421], // level 20
];

const ZERO_HASHES_M: [[KoalaBear; DIGEST_ELEMS]; TREE_DEPTH + 1] = to_kb_2d_u32(&ZERO_HASHES_U32);

/// Zero-allocation in-place Poseidon2 KoalaBear width-24 permutation.
/// Matches `NarrowAir::permute` (with `KB_BEGIN`, `KB_PART`, `KB_END`) bit-for-bit.
#[inline(never)]
pub fn permute_kb24(s: &mut [KoalaBear; 24]) {
    // Round 0 begins with external linear layer before adding round constants.
    GenericPoseidon2LinearLayersKoalaBear::external_linear_layer(s);
    for r in 0..6 {
        let rc = &KB_BEGIN_M[r];
        for k in 0..24 {
            let x = s[k] + rc[k];
            s[k] = x.cube();
        }
        GenericPoseidon2LinearLayersKoalaBear::external_linear_layer(s);
    }
    for r in 0..46 {
        let x = s[0] + KB_PART_M[r];
        s[0] = x.cube();
        GenericPoseidon2LinearLayersKoalaBear::internal_linear_layer(s);
    }
    for r in 0..6 {
        let rc = &KB_END_M[r];
        for k in 0..24 {
            let x = s[k] + rc[k];
            s[k] = x.cube();
        }
        GenericPoseidon2LinearLayersKoalaBear::external_linear_layer(s);
    }
}

/// Merkle node compression matching `NarrowAir::node(level, left, right)`.
#[inline(never)]
pub fn hash_node(level: usize, left: &Digest, right: &Digest) -> Digest {
    let mut s = [KoalaBear::ZERO; 24];
    s[..DIGEST_ELEMS].copy_from_slice(left);
    s[DIGEST_ELEMS..2 * DIGEST_ELEMS].copy_from_slice(right);
    s[2 * DIGEST_ELEMS] = KoalaBear::new((16 + level) as u32);
    permute_kb24(&mut s);
    core::array::from_fn(|i| s[i])
}

/// Decode a 36-byte canonical KoalaBear digest (`9 x u32 LE`, every limb strictly `< p`).
/// Returns `None` if any limb is `>= KOALABEAR_PRIME`.
pub fn decode_digest(bytes: &DigestBytes) -> Option<Digest> {
    let mut out = [KoalaBear::ZERO; DIGEST_ELEMS];
    for i in 0..DIGEST_ELEMS {
        let v = u32::from_le_bytes([
            bytes[4 * i],
            bytes[4 * i + 1],
            bytes[4 * i + 2],
            bytes[4 * i + 3],
        ]);
        if v >= KOALABEAR_PRIME {
            return None;
        }
        out[i] = KoalaBear::new(v);
    }
    Some(out)
}

/// Note commitment matching `NarrowAir::commit_note(pre, amount)`.
///
/// One width-24 Poseidon2 permutation of
/// `[pre (9), value_vec(amount) (9), tag = 5, 0 (5)]`.
/// `value_vec` is four little-endian 16-bit limbs in the first four lanes.
/// Returns `None` if `pre` is non-canonical. The output is the leaf a deposit
/// of `amount` must append; callers never choose that leaf themselves.
pub fn commit_note_bytes(pre: &DigestBytes, amount: u64) -> Option<DigestBytes> {
    let pre_d = decode_digest(pre)?;
    let mut s = [KoalaBear::ZERO; 24];
    s[..DIGEST_ELEMS].copy_from_slice(&pre_d);
    for j in 0..4 {
        let limb = ((amount >> (16 * j)) & 0xffff) as u32;
        s[DIGEST_ELEMS + j] = KoalaBear::new(limb);
    }
    s[2 * DIGEST_ELEMS] = KoalaBear::new(5);
    permute_kb24(&mut s);
    let out: Digest = core::array::from_fn(|i| s[i]);
    Some(encode_digest(&out))
}

/// Encode a KoalaBear digest as 36 canonical bytes (`9 x u32 LE`).
pub fn encode_digest(d: &Digest) -> DigestBytes {
    let mut out = [0u8; DIGEST_BYTES];
    for i in 0..DIGEST_ELEMS {
        out[4 * i..4 * i + 4].copy_from_slice(&d[i].as_canonical_u32().to_le_bytes());
    }
    out
}

#[inline]
pub fn zero_digest(level: usize) -> Digest {
    ZERO_HASHES_M[level]
}

#[inline]
pub fn empty_root_bytes() -> DigestBytes {
    encode_digest(&ZERO_HASHES_M[TREE_DEPTH])
}

/// Compute one depth-20 append into the incremental Merkle frontier.
/// - `frontier`: 20 filled left-subtree digests (`frontier[lvl]` holds the left child at `lvl`).
/// - `next_index`: 0-based leaf index (`0 <= next_index < 2^20`).
/// - `leaf_bytes`: 36-byte canonical commitment (`9 x u32 LE < p`).
/// Updates `frontier` in place and returns the new 36-byte Merkle root.
/// Returns `None` if `next_index >= TREE_CAPACITY` or `leaf_bytes` is non-canonical.
#[inline(never)]
pub fn frontier_append(
    frontier: &mut [DigestBytes; TREE_DEPTH],
    next_index: u32,
    leaf_bytes: &DigestBytes,
) -> Option<DigestBytes> {
    if next_index >= TREE_CAPACITY {
        return None;
    }
    let mut cur = decode_digest(leaf_bytes)?;
    let mut idx = next_index;
    for lvl in 0..TREE_DEPTH {
        if (idx & 1) == 0 {
            frontier[lvl] = encode_digest(&cur);
            cur = hash_node(lvl, &cur, &ZERO_HASHES_M[lvl]);
        } else {
            let left = decode_digest(&frontier[lvl])?;
            cur = hash_node(lvl, &left, &cur);
        }
        idx >>= 1;
    }
    Some(encode_digest(&cur))
}

/// Host/client full sparse Merkle tree for generating real inclusion proofs (Merkle paths).
#[derive(Clone, Debug)]
pub struct NoteTree {
    leaves: Vec<Digest>,
    frontier: [DigestBytes; TREE_DEPTH],
    root: DigestBytes,
}

impl NoteTree {
    pub fn new() -> Self {
        Self {
            leaves: Vec::new(),
            frontier: [[0u8; DIGEST_BYTES]; TREE_DEPTH],
            root: empty_root_bytes(),
        }
    }

    pub fn len(&self) -> u32 {
        self.leaves.len() as u32
    }

    pub fn is_empty(&self) -> bool {
        self.leaves.is_empty()
    }

    pub fn root_bytes(&self) -> DigestBytes {
        self.root
    }

    pub fn root(&self) -> Digest {
        decode_digest(&self.root).expect("internal root is canonical")
    }

    pub fn frontier(&self) -> &[DigestBytes; TREE_DEPTH] {
        &self.frontier
    }

    pub fn append(&mut self, leaf: Digest) -> Option<u32> {
        let idx = self.leaves.len() as u32;
        let leaf_bytes = encode_digest(&leaf);
        let new_root = frontier_append(&mut self.frontier, idx, &leaf_bytes)?;
        self.leaves.push(leaf);
        self.root = new_root;
        Some(idx)
    }

    pub fn append_bytes(&mut self, leaf_bytes: &DigestBytes) -> Option<u32> {
        let leaf = decode_digest(leaf_bytes)?;
        self.append(leaf)
    }

    /// Compute the real 20-level Merkle authentication path (`siblings`) for `leaf_index`
    /// against the current tree state.
    pub fn proof(&self, leaf_index: u32) -> Option<([Digest; TREE_DEPTH], Digest)> {
        let idx = leaf_index as usize;
        if idx >= self.leaves.len() {
            return None;
        }
        let mut layer = self.leaves.clone();
        let mut siblings = [[KoalaBear::ZERO; DIGEST_ELEMS]; TREE_DEPTH];
        let mut pos = idx;
        for lvl in 0..TREE_DEPTH {
            let sib_pos = pos ^ 1;
            siblings[lvl] = if sib_pos < layer.len() {
                layer[sib_pos]
            } else {
                ZERO_HASHES_M[lvl]
            };
            let next_len = layer.len().div_ceil(2);
            let mut next = Vec::with_capacity(next_len);
            for pair in 0..next_len {
                let l = layer[2 * pair];
                let r = if 2 * pair + 1 < layer.len() {
                    layer[2 * pair + 1]
                } else {
                    ZERO_HASHES_M[lvl]
                };
                next.push(hash_node(lvl, &l, &r));
            }
            layer = next;
            pos >>= 1;
        }
        let root = layer[0];
        debug_assert_eq!(encode_digest(&root), self.root);
        Some((siblings, root))
    }
}

impl Default for NoteTree {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn permute_and_node_match_narrow_air() {
        let air = crate::t128s10::air();
        let left: Digest = core::array::from_fn(|i| KoalaBear::new((i as u32 + 1) * 12345));
        let right: Digest = core::array::from_fn(|i| KoalaBear::new((i as u32 + 10) * 67891));
        for lvl in [0, 1, 7, 19] {
            assert_eq!(
                hash_node(lvl, &left, &right),
                air.node(lvl, left, right),
                "hash_node mismatch at level {lvl}"
            );
        }
    }

    #[test]
    fn zero_hashes_table_matches_iterative_hash_node() {
        let mut cur = [KoalaBear::ZERO; DIGEST_ELEMS];
        for lvl in 0..=TREE_DEPTH {
            let expected: [u32; DIGEST_ELEMS] = core::array::from_fn(|i| cur[i].as_canonical_u32());
            assert_eq!(ZERO_HASHES_U32[lvl], expected, "ZERO_HASHES_U32 mismatch at level {lvl}");
            assert_eq!(ZERO_HASHES_M[lvl], cur, "ZERO_HASHES_M mismatch at level {lvl}");
            if lvl < TREE_DEPTH {
                cur = hash_node(lvl, &cur, &cur);
            }
        }
    }

    #[test]
    fn commit_note_bytes_matches_narrow_air() {
        let air = crate::t128s10::air();
        let pres = [
            [KoalaBear::ZERO; DIGEST_ELEMS],
            core::array::from_fn(|i| KoalaBear::new((i as u32 + 1) * 17)),
            core::array::from_fn(|i| KoalaBear::new(0x0100_0000 + i as u32)),
        ];
        let amounts = [0u64, 1, 500_000_000, 1_000_000_000, u64::MAX];
        for pre in pres {
            for amount in amounts {
                let got = commit_note_bytes(&encode_digest(&pre), amount).unwrap();
                let expect = encode_digest(&air.commit_note(pre, amount));
                assert_eq!(got, expect, "commit_note mismatch at amount {amount}");
            }
            let one = commit_note_bytes(&encode_digest(&pre), 1).unwrap();
            let half = commit_note_bytes(&encode_digest(&pre), 500_000_000).unwrap();
            assert_ne!(one, half, "1 lamport and 0.5 SOL must not share a leaf");
        }
    }

    #[test]
    fn decode_digest_rejects_non_canonical_limb() {
        let mut bytes = [0u8; DIGEST_BYTES];
        assert!(decode_digest(&bytes).is_some());
        bytes[0..4].copy_from_slice(&KOALABEAR_PRIME.to_le_bytes());
        assert!(decode_digest(&bytes).is_none());
        bytes[0..4].copy_from_slice(&(KOALABEAR_PRIME - 1).to_le_bytes());
        assert!(decode_digest(&bytes).is_some());
    }

    #[test]
    fn note_tree_proofs_open_to_live_root() {
        let air = crate::t128s10::air();
        let mut tree = NoteTree::new();
        let leaves: Vec<Digest> = (0..17u32)
            .map(|k| core::array::from_fn(|i| KoalaBear::new(k * 100 + i as u32 + 1)))
            .collect();
        for (expected_idx, &leaf) in leaves.iter().enumerate() {
            let idx = tree.append(leaf).unwrap();
            assert_eq!(idx as usize, expected_idx);
            let root = tree.root();
            for j in 0..=expected_idx {
                let (sibs, p_root) = tree.proof(j as u32).unwrap();
                assert_eq!(p_root, root);
                let mut cur = leaves[j];
                for lvl in 0..TREE_DEPTH {
                    cur = if ((j >> lvl) & 1) == 1 {
                        air.node(lvl, sibs[lvl], cur)
                    } else {
                        air.node(lvl, cur, sibs[lvl])
                    };
                }
                assert_eq!(cur, root, "leaf {j} failed to open at size {}", expected_idx + 1);
            }
        }
    }
}
