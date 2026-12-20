//! Host-side note pre-images. Same `StdRng` seed stream as `gen_note` in the prover bins,
//! so a deposit of `amount` appends the leaf those proofs were built against.
use pool_stmt::notetree::{encode_digest, DigestBytes};
use solana_pubkey::Pubkey;
use pool_stmt::t128s10::{air, Val, DIGEST};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

pub fn pre_and_leaf(seed: u8, amount: u64) -> (DigestBytes, DigestBytes) {
    let a = air();
    let mut rng = StdRng::from_seed([seed; 32]);
    let mut rnd = || -> [Val; DIGEST] { core::array::from_fn(|_| rng.random()) };
    let (sk, nk, r) = (rnd(), rnd(), rnd());
    let pre = a.pre_commit(sk, nk, r);
    let leaf = a.commit_note(pre, amount);
    (encode_digest(&pre), encode_digest(&leaf))
}

pub fn pending_pda(leaf: &[u8; 36]) -> Pubkey {
    Pubkey::find_program_address(&[b"pend-r4", &leaf[..32], &leaf[32..36]], &crate::program()).0
}

pub fn seen_pda(leaf: &[u8; 36]) -> Pubkey {
    Pubkey::find_program_address(&[b"seen-r4", &leaf[..32], &leaf[32..36]], &crate::program()).0
}

pub fn print_leaf(seed: u8, amount: u64) {
    let (pre, leaf) = pre_and_leaf(seed, amount);
    println!("seed={seed} amount={amount} pre={} cm={}", hex(&pre), hex(&leaf));
}

pub fn print_pres() {
    let initial: [(u8, u64, u8); 6] = [
        (0, 500_000_000, 0x60),
        (1, 600_000_000, 0x61),
        (2, 700_000_000, 0x62),
        (3, 800_000_000, 0x63),
        (4, 900_000_000, 0x64),
        (5, 1_000_000_000, 0x65),
    ];
    let extra: [(u8, u64, u8); 3] = [(6, 150_000_000, 0xA0), (7, 250_000_000, 0xA1), (8, 350_000_000, 0xA2)];
    for (user, amount, seed) in initial.into_iter().chain(extra) {
        let (pre, leaf) = pre_and_leaf(seed, amount);
        println!("user={user} amount={amount} pre={} cm={}", hex(&pre), hex(&leaf));
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
