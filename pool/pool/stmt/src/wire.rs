//! P5 proposal: a fixed-size envelope around the library's compact proof.
//! Query-collision variation is hidden by zero padding; proof contents remain unchanged.
extern crate alloc;
use alloc::vec::Vec;

// FRI37 T128: exact maximum compact payload 125646, plus four bytes of length.
// See REPORT2.md for the frontier bound and how this number was checked.
pub const T128_FRI37_FRAME_BYTES: usize = 125_650;
/// Three instruction bytes are reserved for the operation/query/fragment header.
pub const UPLOAD_BYTES: usize = 3_697;

pub fn encode(payload: &[u8], frame_bytes: usize) -> Result<Vec<u8>, &'static str> {
    if frame_bytes < 4 || payload.len() > frame_bytes - 4 || payload.len() > u32::MAX as usize {
        return Err("proof exceeds fixed frame");
    }
    let mut frame = alloc::vec![0; frame_bytes];
    frame[..4].copy_from_slice(&(payload.len() as u32).to_le_bytes());
    frame[4..4 + payload.len()].copy_from_slice(payload);
    Ok(frame)
}
pub fn decode(frame: &[u8], frame_bytes: usize) -> Result<&[u8], &'static str> {
    if frame.len() != frame_bytes || frame_bytes < 4 { return Err("wrong fixed frame length"); }
    let n = u32::from_le_bytes(frame[..4].try_into().unwrap()) as usize;
    if n > frame_bytes - 4 { return Err("payload out of bounds"); }
    if frame[4+n..].iter().any(|&b| b != 0) { return Err("noncanonical padding"); }
    Ok(&frame[4..4+n])
}

/// Maximum binary Merkle boundary count for at most q queries and a root-only cap.
/// At level l the number of distinct occupied nodes is <= min(q, 2^(h-l)).
/// The frontier boundary telescopes to sum(n_l, l=1..h-1) + 2 - n_0.
/// For an at-most-q bound it suffices to cap q at half the leaves; beyond that
/// the largest frontier is already attained by a smaller subset.
pub fn max_siblings(height: usize, queries: usize) -> usize {
    if height == 0 || queries == 0 { return 0; }
    let q = queries.min(1usize << (height-1));
    (1..height).map(|l| q.min(1usize << (height-l))).sum::<usize>() + 2 - q
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fixed_length_and_chunk_schedule() {
        for n in [0, 1, 127, 128, 119406, 123566, 125646] {
            let p = alloc::vec![7; n];
            let f = encode(&p, T128_FRI37_FRAME_BYTES).unwrap();
            assert_eq!(f.len(), T128_FRI37_FRAME_BYTES);
            assert_eq!(decode(&f, T128_FRI37_FRAME_BYTES).unwrap(), p);
            let chunks: Vec<usize> = f.chunks(UPLOAD_BYTES).map(|x| x.len()).collect();
            assert_eq!(chunks.len(), 34);
            assert_eq!(*chunks.last().unwrap(), 3649);
        }
    }
    #[test]
    fn malformed_envelopes_rejected() {
        let mut f = encode(&[1,2,3], 12).unwrap();
        f[11] = 1;
        assert!(decode(&f, 12).is_err());
        f[11] = 0;
        f[..4].copy_from_slice(&9u32.to_le_bytes());
        assert!(decode(&f, 12).is_err());
        assert!(decode(&[0;11], 12).is_err());
        assert!(encode(&[0;9], 12).is_err());
    }
    #[test]
    fn frontier_bound_exhaustive_small_trees() {
        // Enumerate every subset (including collisions via fewer unique queries).
        for h in 1..=4 {
            let n = 1usize << h;
            for q in 1..=n {
                let mut actual_max = 0;
                for mask in 1u32..(1u32 << n) {
                    if mask.count_ones() as usize > q { continue; }
                    let mut nodes = mask;
                    let mut count = 0;
                    let mut width = n;
                    while width > 1 {
                        let mut parents = 0;
                        for i in 0..width/2 {
                            let pair = (nodes >> (2*i)) & 3;
                            if pair != 0 { parents |= 1 << i; }
                            if pair == 1 || pair == 2 { count += 1; }
                        }
                        nodes = parents; width /= 2;
                    }
                    actual_max = actual_max.max(count);
                }
                // For q near all leaves, fewer distinct queries can maximize the frontier.
                let bound = (1..=q).map(|k| max_siblings(h,k)).max().unwrap();
                assert_eq!(actual_max, bound);
            }
        }
        assert_eq!(max_siblings(22, 28), 480);
        assert_eq!(max_siblings(19, 28), 396);
        assert_eq!(max_siblings(17, 28), 340);
    }
}
