//! Deterministic Mollusk interleaving & concurrency tests (A1..A6) against the PROD ELF.
//!
//! Run via: `pool-harness concurrency <prod-elf.so> <out/conc-e2e/part-a>`

use super::*;
use crate::notes::pre_and_leaf;
use p3_field::PrimeField32;
use pool_stmt::notetree::{encode_digest, NoteTree};
use sha2::{Digest, Sha256};

const POOL_BYTES: usize = 104;
const NOTETREE_BYTES: usize = 10_240;
const ROOT_RING_LEN: usize = 256;
const FRONTIER_OFF: usize = 64;
const RING_OFF: usize = FRONTIER_OFF + 20 * 36;
const FLOAT_BYTES: usize = 64;
const CONFIG_BYTES: usize = 256;
const RECEIPTS_BYTES: usize = 42 * 32;
const SETUP_FRAME_BYTES: usize = pool_stmt::streaming::SETUP_FRAME_BYTES;
const SETUP_END: usize = RECEIPTS_BYTES + SETUP_FRAME_BYTES;
const SLOT_END: usize = SETUP_END + 8;
const META_OFF: usize = SLOT_END;
const SESSION_BYTES: usize = META_OFF + 168 + 48;
const LATE_ATTACH_OFF: usize = META_OFF + 168 + 2;
const QUERY_FRAME: usize = 4 + 4800;
const TIMEOUT_SLOTS: u64 = 9_000;
const ROLES: [&[u8]; 6] = [b"input", b"progress", b"output", b"session", b"cache", b"query"];

fn hash(b: &[u8]) -> [u8; 32] {
    Sha256::digest(b).into()
}
fn rd_u32(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}
fn rd_u64(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().unwrap())
}

fn prepared(ix: &Instruction) -> Instruction {
    let mut ix = ix.clone();
    crate::attach_sysvar(&mut ix);
    ix
}
fn subset(accounts: &[(Pubkey, Account)], ix: &Instruction) -> Vec<(Pubkey, Account)> {
    let skip = crate::ix_sysvar();
    let mut v: Vec<(Pubkey, Account)> = vec![];
    for m in &ix.accounts {
        if m.pubkey == skip { continue; }
        if !v.iter().any(|(k, _)| *k == m.pubkey) {
            v.push(
                accounts
                    .iter()
                    .find(|(k, _)| *k == m.pubkey)
                    .cloned()
                    .unwrap_or((m.pubkey, Account::default())),
            );
        }
    }
    v
}

fn merge(accounts: &mut Vec<(Pubkey, Account)>, sub: Vec<(Pubkey, Account)>) {
    for (k, a) in sub {
        if let Some(slot) = accounts.iter_mut().find(|(x, _)| *x == k) {
            slot.1 = a;
        } else {
            accounts.push((k, a));
        }
    }
}

fn get_acc<'a>(store: &'a [(Pubkey, Account)], key: &Pubkey) -> &'a Account {
    &store.iter().find(|(k, _)| k == key).expect("account in store").1
}

fn ensure_acc(store: &mut Vec<(Pubkey, Account)>, key: Pubkey, acc: Account) {
    if !store.iter().any(|(k, _)| *k == key) {
        store.push((key, acc));
    }
}

fn invoke_ok(m: &Mollusk, store: &mut Vec<(Pubkey, Account)>, ix: &Instruction, label: &str) -> u64 {
    let ix = prepared(ix);
    let mut sub = subset(store, &ix);
    let r = m.process_instruction(&ix, &sub);
    assert!(r.raw_result.is_ok(), "CONC {label} expected Ok, got {:?}", r.raw_result);
    for (k, acc) in &mut sub {
        if let Some(updated) = r.get_account(k) {
            *acc = updated.clone();
        }
    }
    merge(store, sub);
    r.compute_units_consumed
}

fn invoke_err(m: &Mollusk, store: &[(Pubkey, Account)], ix: &Instruction, expected_custom: u32, label: &str) {
    let ix = prepared(ix);
    let sub = subset(store, &ix);
    let r = m.process_instruction(&ix, &sub);
    assert_eq!(
        format!("{:?}", r.raw_result),
        format!("Err(Custom({expected_custom}))"),
        "CONC {label}: expected Custom({expected_custom}), got {:?}",
        r.raw_result
    );
}

struct Bundle {
    input: Vec<u8>,
    digest: [u8; 32],
    root: [u8; 36],
    nfhash: [u8; 32],
    recipient: Pubkey,
    c_out: [u8; 36],
    pub_amount: u64,
    pub_sign: u8,
    packed_dir: String,
}

fn load_bundle(bundle_dir: &str) -> Bundle {
    let input = fs::read(format!("{bundle_dir}/cached/setup-input.bin")).unwrap();
    let digest = hash(&input);
    let st: pool_stmt::setup::Input = pool_stmt::binwire::decode_input(&input).unwrap();
    let public: Vec<u32> = st.public.iter().map(|v| v.as_canonical_u32()).collect();
    let mut root = [0u8; 36];
    let mut n = [0u8; 36];
    let mut c_out = [0u8; 36];
    for i in 0..9 {
        root[4 * i..4 * i + 4].copy_from_slice(&public[i].to_le_bytes());
        n[4 * i..4 * i + 4].copy_from_slice(&public[9 + i].to_le_bytes());
        c_out[4 * i..4 * i + 4].copy_from_slice(&public[35 + i].to_le_bytes());
    }
    let nfhash = hash(&n);
    let rec_bytes: Vec<u8> = public[18..34].iter().flat_map(|&v| (v as u16).to_le_bytes()).collect();
    let recipient = Pubkey::new_from_array(rec_bytes.try_into().unwrap());
    let pub_amount = (public[44] as u64)
        | ((public[45] as u64) << 16)
        | ((public[46] as u64) << 32)
        | ((public[47] as u64) << 48);
    let pub_sign = public[48] as u8;
    Bundle {
        input,
        digest,
        root,
        nfhash,
        recipient,
        c_out,
        pub_amount,
        pub_sign,
        packed_dir: format!("{bundle_dir}/full"),
    }
}

#[derive(Clone, Copy)]
struct EnvKeys {
    pool: Pubkey,
    notetree: Pubkey,
    config: Pubkey,
    float: Pubkey,
    system: Pubkey,
}

struct Env {
    pool: Pubkey,
    notetree: Pubkey,
    config: Pubkey,
    float: Pubkey,
    system: Pubkey,
    gov_vault: Pubkey,
    store: Vec<(Pubkey, Account)>,
}

impl Env {
    fn keys(&self) -> EnvKeys {
        EnvKeys {
            pool: self.pool,
            notetree: self.notetree,
            config: self.config,
            float: self.float,
            system: self.system,
        }
    }
    fn new(m: &Mollusk, float_seed: u64, value_cap: u64, max_pub: u64) -> Self {
        let pool = Pubkey::find_program_address(&[b"pool-r4"], &program()).0;
        let notetree = Pubkey::find_program_address(&[b"notetree-r4"], &program()).0;
        let float = Pubkey::find_program_address(&[b"float-r4"], &program()).0;
        let config = Pubkey::find_program_address(&[b"config-r4"], &program()).0;
        let gov_vault = Pubkey::new_from_array([0x77; 32]);
        let admin = Pubkey::new_from_array([0x01; 32]);
        let system_acc = mollusk_svm::program::keyed_account_for_system_program();
        let system = system_acc.0;

        let mut store = vec![
            (admin, Account { lamports: 200_000_000_000, ..acct(vec![], Pubkey::default()) }),
            (pool, Account::default()),
            (notetree, Account::default()),
            (config, Account::default()),
            (float, Account::default()),
            system_acc,
        ];

        // Op 47: init config + float
        let mut d47 = vec![47];
        d47.extend(gov_vault.as_ref());
        d47.extend(float_seed.to_le_bytes());
        d47.extend(value_cap.to_le_bytes());
        let ix47 = Instruction::new_with_bytes(
            program(),
            &d47,
            vec![
                AccountMeta::new(admin, true),
                AccountMeta::new(config, false),
                AccountMeta::new(float, false),
                AccountMeta::new_readonly(system, false),
                AccountMeta::new_readonly(program_data_pda(), false),
            ],
        );
        store.push((program_data_pda(), program_data_account(&admin)));
        invoke_ok(m, &mut store, &ix47, "init-config-float");

        // Op 54: init pool + notetree
        let mut d54 = vec![54];
        d54.extend(max_pub.to_le_bytes());
        let ix54 = Instruction::new_with_bytes(
            program(),
            &d54,
            vec![
                AccountMeta::new(admin, true),
                AccountMeta::new(pool, false),
                AccountMeta::new(notetree, false),
                AccountMeta::new_readonly(system, false),
                AccountMeta::new_readonly(program_data_pda(), false),
            ],
        );
        invoke_ok(m, &mut store, &ix54, "init-pool-tree");

        // Op 48: top up float with float_seed
        if float_seed > 0 {
            let mut d48 = vec![48];
            d48.extend(float_seed.to_le_bytes());
            let ix48 = Instruction::new_with_bytes(
                program(),
                &d48,
                vec![
                    AccountMeta::new(admin, true),
                    AccountMeta::new(float, false),
                    AccountMeta::new_readonly(system, false),
                ],
            );
            invoke_ok(m, &mut store, &ix48, "topup-float");
        }

        if fee_wallet_mode() {
            // V7 7.7 measurement mode: Config names a fee wallet (as op 66 writes it); op 41 passes it as a[14].
            store.iter_mut().find(|(k, _)| *k == config).unwrap().1.data[181..213].copy_from_slice(fee_wallet().as_ref());
            store.push((fee_wallet(), Account { lamports: 2_000_000_000, ..acct(vec![], Pubkey::default()) }));
        }
        Self { pool, notetree, config, float, system, gov_vault, store }
    }

    fn deposit(&mut self, m: &Mollusk, who: Pubkey, amount: u64, pre: &[u8; 36], cm: &[u8; 36], label: &str) -> u64 {
        let (b, a) = self.deposit2(m, who, amount, pre, cm, label);
        b.max(a)
    }
    fn deposit2(&mut self, m: &Mollusk, who: Pubkey, amount: u64, pre: &[u8; 36], cm: &[u8; 36], label: &str) -> (u64, u64) {
        ensure_acc(&mut self.store, who, Account { lamports: 50_000_000_000, ..acct(vec![], Pubkey::default()) });
        let pend = crate::notes::pending_pda(cm);
        ensure_acc(&mut self.store, pend, Account { lamports: 1, ..Account::default() });
        let seen = crate::notes::seen_pda(cm);
        ensure_acc(&mut self.store, seen, Account { lamports: 1, ..Account::default() });
        let mut d = vec![53];
        d.extend(amount.to_le_bytes());
        d.extend_from_slice(pre);
        d.extend_from_slice(cm);
        let ix = Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(who, true),
                AccountMeta::new(self.pool, false),
                AccountMeta::new(self.notetree, false),
                AccountMeta::new_readonly(self.config, false),
                AccountMeta::new_readonly(self.system, false),
                AccountMeta::new(pend, false),
                AccountMeta::new(seen, false),
            ],
        );
        let bind_cu = invoke_ok(m, &mut self.store, &ix, &format!("{label}-bind"));
        let ax = Instruction::new_with_bytes(
            program(),
            &[55],
            vec![
                AccountMeta::new(pend, false),
                AccountMeta::new(self.pool, false),
                AccountMeta::new(self.notetree, false),
                AccountMeta::new(who, false),
                // P3a: the self-paid append credits the escrowed fee to the float (V7 7.7: the fee sink, then Config).
                AccountMeta::new(if fee_wallet_mode() { fee_wallet() } else { self.float }, false),
                AccountMeta::new_readonly(self.config, false),
                AccountMeta::new(self.float, false),
            ],
        );
        let append_cu = invoke_ok(m, &mut self.store, &ax, &format!("{label}-append"));
        (bind_cu, append_cu)
    }

    fn top_up_float(&mut self, m: &Mollusk, who: Pubkey, amount: u64, label: &str) {
        ensure_acc(&mut self.store, who, Account { lamports: 50_000_000_000, ..acct(vec![], Pubkey::default()) });
        let mut d = vec![48];
        d.extend(amount.to_le_bytes());
        let ix = Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(who, true),
                AccountMeta::new(self.float, false),
                AccountMeta::new_readonly(self.system, false),
            ],
        );
        invoke_ok(m, &mut self.store, &ix, label);
    }
}

/// V7 7.7: `V7_FEE_WALLET=1` runs the suite with a fee wallet set in Config and passed to every op 41.
fn fee_wallet_mode() -> bool { std::env::var("V7_FEE_WALLET").is_ok_and(|v| v == "1") }
fn fee_wallet() -> Pubkey { Pubkey::new_from_array(hash(b"v7-fee-wallet")) }

struct SessionHandle {
    ek: EnvKeys,
    payer: Pubkey,
    keys: [Pubkey; 6],
    bumps: [u8; 6],
    nf: Pubkey,
    sizes: [usize; 6],
}

impl SessionHandle {
    fn new(env: &mut Env, payer: Pubkey, b: &Bundle) -> Self {
        let mut keys = [Pubkey::default(); 6];
        let mut bumps = [0u8; 6];
        for (i, role) in ROLES.iter().enumerate() {
            let (k, bp) = Pubkey::find_program_address(&[b"r4", payer.as_ref(), &b.digest, role], &program());
            keys[i] = k;
            bumps[i] = bp;
            ensure_acc(&mut env.store, k, Account::default());
        }
        let nf = Pubkey::find_program_address(&[b"nullifier", env.pool.as_ref(), &b.nfhash], &program()).0;
        ensure_acc(&mut env.store, nf, Account::default());
        ensure_acc(&mut env.store, payer, Account { lamports: 50_000_000_000, ..acct(vec![], Pubkey::default()) });
        ensure_acc(&mut env.store, b.recipient, acct(vec![], Pubkey::default()));
        // P1a: no-cache suites, so role 4 (cache) is never created.
        let sizes = [b.input.len(), 16384, SETUP_FRAME_BYTES, SESSION_BYTES, 0, 8 + 5 * 42 * 32];
        Self { ek: env.keys(), payer, keys, bumps, nf, sizes }
    }

    fn create_ix(&self, b: &Bundle, role: usize) -> Instruction {
        let pre = match role { 5 | 3 => 5, _ => 3 };
        let mut d = vec![43];
        d.extend(b.digest);
        d.push(role as u8);
        d.extend((if role == 0 { b.input.len() as u16 } else { 0 }).to_le_bytes());
        let mut ix = Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(self.ek.float, false),
                AccountMeta::new(self.payer, true),
                AccountMeta::new(self.keys[role], false),
                AccountMeta::new_readonly(self.ek.system, false),
                if matches!(role, 0 | 1 | 2 | 4) {
                    AccountMeta::new(self.keys[pre], false)
                } else {
                    AccountMeta::new_readonly(self.keys[pre], false)
                },
                AccountMeta::new_readonly(self.ek.config, false),
            ],
        );
        if role == 3 {
            ix.data.extend_from_slice(&b.root);
            ix.data.push(b.pub_sign);
            ix.data.extend_from_slice(b.recipient.as_ref());
            ix.data.extend_from_slice(&b.pub_amount.to_le_bytes());
            ix.data.extend_from_slice(&b.nfhash);
            ix.accounts.push(AccountMeta::new_readonly(self.ek.pool, false));
            ix.accounts.push(AccountMeta::new_readonly(self.ek.notetree, false));
            ix.accounts.push(AccountMeta::new_readonly(self.nf, false));
        }
        ix
    }

    fn upload_ix(&self, signer: Pubkey, b: &Bundle, role: usize, offset: usize, bytes: &[u8]) -> Instruction {
        let mut d = vec![46];
        d.extend(b.digest);
        d.push(role as u8);
        d.extend((offset as u32).to_le_bytes());
        d.extend(bytes);
        Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(signer, true),
                AccountMeta::new(self.keys[role], false),
                AccountMeta::new_readonly(self.keys[1], false),
                AccountMeta::new(self.keys[3], false),
            ],
        )
    }

    fn setup_ix(&self, signer: Pubkey, b: &Bundle, stage: u8) -> Instruction {
        let mut d = vec![30 + stage];
        d.extend(b.digest);
        Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new_readonly(self.keys[0], false),
                AccountMeta::new(self.keys[1], false),
                AccountMeta::new(self.keys[2], false),
                AccountMeta::new_readonly(signer, true),
                AccountMeta::new(self.keys[3], false),
            ],
        )
    }

    fn query_ix(&self, signer: Pubkey, b: &Bundle, q: u8) -> Instruction {
        // P1a op 23: full-path query; the whole payload sits in the query buffer.
        let mut d = vec![23, q];
        d.extend(b.digest);
        d.extend([self.bumps[3], self.bumps[5]]);
        Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(self.keys[3], false),
                AccountMeta::new_readonly(self.keys[5], false),
                AccountMeta::new_readonly(signer, true),
            ],
        )
    }

    fn lc_ix(&self, b: &Bundle, op: u8, payer_override: Option<Pubkey>, payer_signs: bool) -> Instruction {
        let mut d = vec![op];
        d.extend(b.digest);
        d.extend(b.nfhash);
        let p = payer_override.unwrap_or(self.payer);
        let mut metas = vec![AccountMeta::new(self.ek.pool, false), AccountMeta::new(p, payer_signs)];
        for k in &self.keys {
            metas.push(AccountMeta::new(*k, false));
        }
        metas.push(AccountMeta::new(self.nf, false));
        metas.push(AccountMeta::new(b.recipient, false));
        metas.push(AccountMeta::new_readonly(self.ek.system, false));
        metas.push(AccountMeta::new(self.ek.float, false));
        metas.push(AccountMeta::new(self.ek.notetree, false));
        metas.push(AccountMeta::new_readonly(self.ek.config, false));
        if op == 41 && fee_wallet_mode() { metas.push(AccountMeta::new(fee_wallet(), false)); }
        Instruction::new_with_bytes(program(), &d, metas)
    }

    fn run_to_attach(&self, m: &Mollusk, env: &mut Env, b: &Bundle, label: &str) {
        for r in [5, 3, 0, 1, 2] {
            let ix = self.create_ix(b, r);
            for step in 0..self.sizes[r].div_ceil(10240) {
                invoke_ok(m, &mut env.store, &ix, &format!("{label}-create-{r}-{step}"));
            }
        }
        for (i, chunk) in b.input.chunks(3600).enumerate() {
            let ix = self.upload_ix(self.payer, b, 0, i * 3600, chunk);
            invoke_ok(m, &mut env.store, &ix, &format!("{label}-upload-in-{i}"));
        }
        for stage in 0..8u8 {
            let ix = self.setup_ix(self.payer, b, stage);
            invoke_ok(m, &mut env.store, &ix, &format!("{label}-setup-{stage}"));
        }
    }

    fn run_phase1_to_cache(&self, m: &Mollusk, env: &mut Env, b: &Bundle, label: &str) {
        self.run_to_attach(m, env, b, label);
        let att = self.lc_ix(b, 39, None, true);
        invoke_ok(m, &mut env.store, &att, &format!("{label}-attach"));
        // P1a: no cache to create after attach.
    }

    fn cap_ix(&self, op: u8, x: u8, b: &Bundle, bytes: &[u8]) -> Instruction {
        // P1b op 25 (seal tree x) / op 24 (capped query x), DESIGN 4.2a.
        let mut d = vec![op, x];
        d.extend(b.digest);
        d.extend([self.bumps[3], self.bumps[5]]);
        d.extend(bytes);
        let buffer = if op == 25 { AccountMeta::new(self.keys[5], false) } else { AccountMeta::new_readonly(self.keys[5], false) };
        Instruction::new_with_bytes(program(), &d, vec![AccountMeta::new(self.keys[3], false), buffer, AccountMeta::new_readonly(self.payer, true)])
    }

    fn run_queries(&self, m: &Mollusk, env: &mut Env, b: &Bundle, range: std::ops::Range<u8>, label: &str) {
        let range_start = range.start;
        // P1a cached-ops-gone: the production ELF refuses the retired cached query ops 20-22.
        {
            let qix = self.query_ix(self.payer, b, range_start);
            for op in [20u8, 21, 22] {
                let mut old = prepared(&qix);
                old.data[0] = op;
                let r = m.process_instruction(&old, &subset(&env.store, &old));
                assert_eq!(format!("{:?}", r.raw_result), "Err(InvalidInstructionData)", "CONC p1a cached-ops-gone op {op}");
                println!("CONC p1a cached-ops-gone {label} op {op} refused");
            }
        }
        let mode = env.store.iter().find(|(k, _)| *k == self.keys[3]).expect("session").1.data[META_OFF + 168 + 4];
        if mode == 2 {
            // P1b: a relayed session is born capped. Seal the five trees once, then capped queries.
            let base = b.packed_dir.strip_suffix("/full").expect("full dir");
            let bits = env.store.iter().find(|(k, _)| *k == self.keys[3]).unwrap().1.data[META_OFF + 168 + 3];
            for t in 0..5u8 {
                if bits & (1 << t) != 0 { continue; }
                let w = fs::read(format!("{base}/cap/tree-{t}.bin")).unwrap();
                invoke_ok(m, &mut env.store, &self.cap_ix(25, t, b, &w), &format!("{label}-seal-{t}"));
            }
            for q in range {
                let bytes = fs::read(format!("{base}/capped/query-{q:02}.bin")).unwrap();
                invoke_ok(m, &mut env.store, &self.cap_ix(24, q, b, &bytes), &format!("{label}-cq-{q}"));
            }
            println!("CONC p1b capped {label} sealed and queried");
            return;
        }
        for q in range {
            let payload = fs::read(format!("{}/query-{q:02}.bin", b.packed_dir)).unwrap();
            let frame = pool_stmt::wire::encode(&payload, QUERY_FRAME).unwrap();
            for (i, chunk) in frame.chunks(3600).enumerate() {
                let ix = self.upload_ix(self.payer, b, 5, i * 3600, chunk);
                invoke_ok(m, &mut env.store, &ix, &format!("{label}-uq-{q}-{i}"));
            }
            let qix = self.query_ix(self.payer, b, q);
            invoke_ok(m, &mut env.store, &qix, &format!("{label}-q-{q}"));
        }
    }
}

pub fn run(so: &str, part_a_dir: &str) {
    let mut m = mollusk(&fs::read(so).unwrap(), 262144, 1_400_000);
    crate::set_rent(&mut m);
    m.sysvars.clock.slot = 100;
    m.sysvars.clock.unix_timestamp = 1_700_000_000;

    let pool_min = m.sysvars.rent.minimum_balance(POOL_BYTES);
    let float_min = m.sysvars.rent.minimum_balance(FLOAT_BYTES);

    let b_a = load_bundle(&format!("{part_a_dir}/a-exit"));
    let b_e = load_bundle(&format!("{part_a_dir}/e-exit"));
    let b_a_alt = load_bundle(&format!("{part_a_dir}/a-exit-alt"));

    let deps_raw = fs::read(format!("{part_a_dir}/deposits-aebcd.bin")).unwrap();
    let deps: Vec<[u8; 36]> = deps_raw.chunks_exact(36).map(|c| c.try_into().unwrap()).collect();
    assert_eq!(deps.len(), 5);
    let part_a_specs: [(u8, u64); 5] = [
        (0x11, 1_000_000_000),
        (0x15, 800_000_000),
        (0x12, 400_000_000),
        (0x13, 300_000_000),
        (0x14, 200_000_000),
    ];
    let mut part_a_pre = Vec::new();
    for (i, &(seed, amt)) in part_a_specs.iter().enumerate() {
        let (pre, leaf) = pre_and_leaf(seed, amt);
        assert_eq!(leaf, deps[i], "part-a seed {seed:#x} must open deposits-aebcd.bin[{i}]");
        part_a_pre.push(pre);
    }
    let [c_a, c_e, c_b, c_c, c_d] = [deps[0], deps[1], deps[2], deps[3], deps[4]];
    let [p_a, p_e, p_b, p_c, p_d] = [part_a_pre[0], part_a_pre[1], part_a_pre[2], part_a_pre[3], part_a_pre[4]];

    let changes_raw = fs::read(format!("{part_a_dir}/changes-ea.bin")).unwrap();
    let changes: Vec<[u8; 36]> = changes_raw.chunks_exact(36).map(|c| c.try_into().unwrap()).collect();
    assert_eq!(changes[0], b_e.c_out);
    assert_eq!(changes[1], b_a.c_out);

    // =========================================================================
    // TEST A1: A mid-queries, B/C/D deposit, E full withdrawal w/ change, A finishes
    // =========================================================================
    {
        let mut env = Env::new(&m, 2_000_000_000, 20_000_000_000, 1_000_000_000);
        let float_start = get_acc(&env.store, &env.float).lamports;
        let payer_a = Pubkey::new_from_array([0xA1; 32]);
        let payer_b = Pubkey::new_from_array([0xB1; 32]);
        let payer_c = Pubkey::new_from_array([0xC1; 32]);
        let payer_d = Pubkey::new_from_array([0xD1; 32]);
        let payer_e = Pubkey::new_from_array([0xE1; 32]);

        // Initial deposits A (1.0 SOL) and E (0.8 SOL)
        env.deposit(&m, payer_a, 1_000_000_000, &p_a, &c_a, "a1-dep-a");
        env.deposit(&m, payer_e, 800_000_000, &p_e, &c_e, "a1-dep-e");
        assert_eq!(&get_acc(&env.store, &env.pool).data[4..40], &b_a.root[..]);

        // A opens session and runs through query 20 (mid-queries!)
        let sess_a = SessionHandle::new(&mut env, payer_a, &b_a);
        sess_a.run_phase1_to_cache(&m, &mut env, &b_a, "a1-A");
        sess_a.run_queries(&m, &mut env, &b_a, 0..21, "a1-A");

        // Interleaved: B, C, D deposit
        env.deposit(&m, payer_b, 400_000_000, &p_b, &c_b, "a1-dep-b");
        env.deposit(&m, payer_c, 300_000_000, &p_c, &c_c, "a1-dep-c");
        env.deposit(&m, payer_d, 200_000_000, &p_d, &c_d, "a1-dep-d");
        assert_eq!(&get_acc(&env.store, &env.pool).data[4..40], &b_e.root[..]);

        // Interleaved: E completes a whole withdrawal with change (0.3 SOL exit + c_e_change)
        let sess_e = SessionHandle::new(&mut env, payer_e, &b_e);
        sess_e.run_phase1_to_cache(&m, &mut env, &b_e, "a1-E");
        sess_e.run_queries(&m, &mut env, &b_e, 0..42, "a1-E");
        invoke_ok(&m, &mut env.store, &sess_e.lc_ix(&b_e, 40, None, true), "a1-E-finalize");
        invoke_ok(&m, &mut env.store, &sess_e.lc_ix(&b_e, 41, None, true), "a1-E-payout");
        invoke_ok(&m, &mut env.store, &sess_e.lc_ix(&b_e, 42, None, true), "a1-E-close");

        // Now A finishes remaining queries 21..42, finalize, payout (older root_ae!), close
        sess_a.run_queries(&m, &mut env, &b_a, 21..42, "a1-A");
        invoke_ok(&m, &mut env.store, &sess_a.lc_ix(&b_a, 40, None, true), "a1-A-finalize");
        invoke_ok(&m, &mut env.store, &sess_a.lc_ix(&b_a, 41, None, true), "a1-A-payout");
        invoke_ok(&m, &mut env.store, &sess_a.lc_ix(&b_a, 42, None, true), "a1-A-close");

        // Verify sequential replay matches on-chain NoteTree (root, frontier, counter) & Pool
        let mut seq_tree = NoteTree::new();
        let mut seq_frontier = [[0u8; 36]; 20];
        let mut seq_root = [0u8; 36];
        let ordered_appends = [c_a, c_e, c_b, c_c, c_d, b_e.c_out, b_a.c_out];
        for (idx, cm) in ordered_appends.iter().enumerate() {
            seq_tree.append_bytes(cm).unwrap();
            seq_root = pool_stmt::notetree::frontier_append(&mut seq_frontier, idx as u32, cm).unwrap();
        }
        assert_eq!(seq_root, encode_digest(&seq_tree.root()));

        let nt = &get_acc(&env.store, &env.notetree).data;
        let pool_acc = get_acc(&env.store, &env.pool);
        let head = rd_u32(nt, 8) as usize;
        assert_eq!(rd_u32(nt, 4), 7, "A1 next_index == 7");
        assert_eq!(rd_u32(nt, 12), 8, "A1 root_count == 8 (EMPTY + 7)");
        assert_eq!(rd_u64(&pool_acc.data, 84), 7, "A1 pool.note_count == 7");
        assert_eq!(&pool_acc.data[4..40], &seq_root[..], "A1 pool root == sequential replay");
        assert_eq!(&nt[RING_OFF + head * 36..RING_OFF + (head + 1) * 36], &seq_root[..], "A1 ring[head] == sequential replay");
        for lvl in 0..20 {
            assert_eq!(
                &nt[FRONTIER_OFF + lvl * 36..FRONTIER_OFF + (lvl + 1) * 36],
                &seq_frontier[lvl][..],
                "A1 frontier level {lvl} == sequential replay"
            );
        }
        let expected_pool_lam = pool_min + (1_000_000_000 + 800_000_000 + 400_000_000 + 300_000_000 + 200_000_000)
            - (300_000_000 + 500_000_000);
        assert_eq!(pool_acc.lamports, expected_pool_lam, "A1 exact pool balance");
        // P3a: five self-paid deposits and two exits each pay the 0.0001 SOL fee once.
        assert_eq!(get_acc(&env.store, &env.float).lamports, float_start + 700_000, "A1 float holds seven contributions");
        println!("CONC A1 PASS: interleaved deposits (B,C,D) + full E withdrawal + older-root A finish == sequential replay (next_index=7, pool_lamports={expected_pool_lam})");
    }

    // =========================================================================
    // TEST A6 (BRIEF10): the root race behind the old op-39 Custom(167) flake. Deposits land after the
    // proof's root, before the session's birth, between birth and the stamping grow, and between the stamp
    // and op 39. The stamp pins the proof's own root (admitted from the ring at birth), so op 39 accepts the
    // proof and the payout goes through. Ring edge: 255 newer roots still admit the proof root at birth,
    // 256 do not (Custom 164).
    // =========================================================================
    {
        m.sysvars.clock.slot = 100;
        let mut env = Env::new(&m, 3_000_000_000, 100_000_000_000, 1_000_000_000);
        let payer_a = Pubkey::new_from_array([0xA6; 32]);
        let payer_b = Pubkey::new_from_array([0xB6; 32]);
        let payer_c = Pubkey::new_from_array([0xC6; 32]);
        let depositor = Pubkey::new_from_array([0xD6; 32]);
        env.deposit(&m, payer_a, 1_000_000_000, &p_a, &c_a, "a6-dep-a");
        env.deposit(&m, depositor, 800_000_000, &p_e, &c_e, "a6-dep-e");
        assert_eq!(&get_acc(&env.store, &env.pool).data[4..40], &b_a.root[..], "A6 proof root is the pool root before the race");

        let fill = 10_000_000u64;
        let mut filled = 0u32;
        let mut fill_to = |env: &mut Env, n: u32| {
            while filled < n {
                let mut pre = [0u8; 36];
                pre[0..4].copy_from_slice(&filled.to_le_bytes());
                pre[4] = 0xC6;
                let cm = pool_stmt::notetree::commit_note_bytes(&pre, fill).expect("a6 filler");
                env.deposit(&m, depositor, fill, &pre, &cm, &format!("a6-fill-{filled}"));
                filled += 1;
            }
        };

        fill_to(&mut env, 1);
        let sess_a = SessionHandle::new(&mut env, payer_a, &b_a);
        invoke_ok(&m, &mut env.store, &sess_a.create_ix(&b_a, 5), "a6-stake");
        let ix3 = sess_a.create_ix(&b_a, 3);
        let grows = sess_a.sizes[3].div_ceil(10240);
        assert!(grows >= 2, "A6 needs a session that grows after birth");
        invoke_ok(&m, &mut env.store, &ix3, "a6-birth");
        fill_to(&mut env, 200);
        for step in 1..grows {
            invoke_ok(&m, &mut env.store, &ix3, &format!("a6-grow-{step}"));
        }
        let pool_root = get_acc(&env.store, &env.pool).data[4..40].to_vec();
        let sess = get_acc(&env.store, &sess_a.keys[3]).data.clone();
        assert_eq!(sess.len(), SESSION_BYTES);
        assert_ne!(&pool_root[..], &b_a.root[..], "A6 deposits must have moved the pool root before the stamp");

        fill_to(&mut env, 255);
        sess_a.run_to_attach(&m, &mut env, &b_a, "a6-A");
        // The old stamp (pool root at full size) fails here with Custom(167), the validator flake.
        invoke_ok(&m, &mut env.store, &sess_a.lc_ix(&b_a, 39, None, true), "a6-attach-after-255-appends");
        assert_eq!(&sess[META_OFF + 4..META_OFF + 40], &b_a.root[..], "A6 stamp must pin the proof root, not the pool root");
        assert_eq!(sess[META_OFF + 150], 1, "A6 pin flag");
        let ix4 = sess_a.create_ix(&b_a, 4);
        for step in 0..sess_a.sizes[4].div_ceil(10240) {
            invoke_ok(&m, &mut env.store, &ix4, &format!("a6-A-create-4-{step}"));
        }

        // Ring edge: the proof root is now 255 roots back and still admitted; one more append drops it.
        let sess_b = SessionHandle::new(&mut env, payer_b, &b_a_alt);
        invoke_ok(&m, &mut env.store, &sess_b.create_ix(&b_a_alt, 5), "a6-B-stake");
        invoke_ok(&m, &mut env.store, &sess_b.create_ix(&b_a_alt, 3), "a6-B-birth-255-back");
        fill_to(&mut env, 256);
        let sess_c = SessionHandle::new(&mut env, payer_c, &b_a_alt);
        invoke_ok(&m, &mut env.store, &sess_c.create_ix(&b_a_alt, 5), "a6-C-stake");
        invoke_err(&m, &env.store, &sess_c.create_ix(&b_a_alt, 3), 164, "a6-C-birth-256-back");

        sess_a.run_queries(&m, &mut env, &b_a, 0..42, "a6-A");
        let recip_before = get_acc(&env.store, &b_a.recipient).lamports;
        invoke_ok(&m, &mut env.store, &sess_a.lc_ix(&b_a, 40, None, true), "a6-finalize");
        invoke_ok(&m, &mut env.store, &sess_a.lc_ix(&b_a, 41, None, true), "a6-payout");
        invoke_ok(&m, &mut env.store, &sess_a.lc_ix(&b_a, 42, None, true), "a6-close");
        assert!(get_acc(&env.store, &b_a.recipient).lamports > recip_before, "A6 recipient must be paid");
        assert_eq!(get_acc(&env.store, &sess_a.nf).data[0], 2, "A6 nullifier paid");
        println!("CONC A6 PASS: 1 append before birth, 199 between birth and stamp, 55 between stamp and attach: the stamp pins the proof root and op 39/40/41/42 succeed; ring edge 255 back admitted, 256 back Custom(164)");
    }

    // =========================================================================
    // TEST A2: Parallel double-spend of same note by 2 different payers
    // =========================================================================
    {
        m.sysvars.clock.slot = 100;
        let mut env = Env::new(&m, 2_000_000_000, 20_000_000_000, 1_000_000_000);
        let float_start = get_acc(&env.store, &env.float).lamports;
        let payer_1 = Pubkey::new_from_array([0x11; 32]);
        let payer_2 = Pubkey::new_from_array([0x22; 32]);

        env.deposit(&m, payer_1, 1_000_000_000, &p_a, &c_a, "a2-dep-a");
        env.deposit(&m, payer_2, 800_000_000, &p_e, &c_e, "a2-dep-e");
        let pool_after_deps = get_acc(&env.store, &env.pool).lamports;

        // Both payers open parallel sessions spending the EXACT SAME note A (same nfhash, different proofs & recipients)
        assert_eq!(b_a.nfhash, b_a_alt.nfhash);
        let s1 = SessionHandle::new(&mut env, payer_1, &b_a);
        let s2 = SessionHandle::new(&mut env, payer_2, &b_a_alt);
        s1.run_phase1_to_cache(&m, &mut env, &b_a, "a2-S1");
        s2.run_phase1_to_cache(&m, &mut env, &b_a_alt, "a2-S2");
        s1.run_queries(&m, &mut env, &b_a, 0..42, "a2-S1");
        s2.run_queries(&m, &mut env, &b_a_alt, 0..42, "a2-S2");

        let stake2 = get_acc(&env.store, &s2.keys[5]).lamports;
        let sum_all = |store: &[(Pubkey, Account)]| -> u64 { store.iter().map(|(_, a)| a.lamports).sum() };
        let total_lam_before = sum_all(&env.store);

        // Both sessions can finalize. Neither one creates the global nullifier, so neither can squat the note.
        invoke_ok(&m, &mut env.store, &s1.lc_ix(&b_a, 40, None, true), "a2-S1-finalize");
        invoke_ok(&m, &mut env.store, &s2.lc_ix(&b_a_alt, 40, None, true), "a2-S2-finalize");

        // S1 pays out -> creates the status-2 tombstone and pays recip_a 0.5 SOL
        invoke_ok(&m, &mut env.store, &s1.lc_ix(&b_a, 41, None, true), "a2-S1-payout");
        // S2's finalize and payout now see a spent note -> Custom(124)
        invoke_err(&m, &env.store, &s2.lc_ix(&b_a_alt, 40, None, true), 124, "a2-S2-finalize-after-paid");
        invoke_err(&m, &env.store, &s2.lc_ix(&b_a_alt, 41, None, true), 124, "a2-S2-payout-after-paid");

        // S1 closes normally (op 42)
        invoke_ok(&m, &mut env.store, &s1.lc_ix(&b_a, 42, None, true), "a2-S1-close");
        // S2 releases immediately. The stake returns to its payer. The tombstone stays bound to S1.
        let payer2_before = get_acc(&env.store, &payer_2).lamports;
        invoke_ok(&m, &mut env.store, &s2.lc_ix(&b_a_alt, 42, None, true), "a2-S2-release");
        assert_eq!(get_acc(&env.store, &payer_2).lamports, payer2_before + stake2, "A2 loser stake must return to the payer");

        for role in 0..6 {
            let a = get_acc(&env.store, &s2.keys[role]);
            assert_eq!(a.lamports, 0, "A2 S2 role {role} must be closed");
            assert!(a.data.is_empty(), "A2 S2 role {role} data must be empty");
        }
        let nf_acc = get_acc(&env.store, &s1.nf);
        assert_eq!(nf_acc.data[0], 2, "A2 S1 paid nullifier must remain status=2");
        assert_eq!(&nf_acc.data[1..33], s1.keys[3].as_ref(), "A2 nullifier still bound to S1");
        assert_eq!(get_acc(&env.store, &env.pool).lamports, pool_after_deps - 500_000_000, "A2 exactly 1 payout");
        // P3a: two self-paid deposits and one exit each pay the 0.0001 SOL fee once.
        assert_eq!(get_acc(&env.store, &env.float).lamports, float_start + 300_000, "A2 float holds three contributions");
        assert_eq!(sum_all(&env.store), total_lam_before, "A2 exact global lamport conservation (zero lost/stuck)");
        println!("CONC A2 PASS: both sessions finalize; second payout is Custom(124); loser closes at once and the stake returns, 0 lamports lost/stuck");

        // r3 D3 (was G14): a third payer copies S1's paid public input and proof after the tombstone exists.
        // Birth refuses the session (Custom 193). The client sends the stake and the session birth in one
        // transaction, so the stake rolls back with it. Sent apart here, the payer takes its own stake back.
        let payer_3 = Pubkey::new_from_array([0x33; 32]);
        let tomb1 = nf_acc.data.clone();
        let s3 = SessionHandle::new(&mut env, payer_3, &b_a);
        let float3_before = get_acc(&env.store, &env.float).lamports;
        invoke_ok(&m, &mut env.store, &s3.create_ix(&b_a, 5), "a2-S3-stake");
        invoke_err(&m, &env.store, &s3.create_ix(&b_a, 3), 193, "a2-S3-born-after-paid");
        let stake3 = get_acc(&env.store, &s3.keys[5]).lamports;
        let payer3_before = get_acc(&env.store, &payer_3).lamports;
        invoke_ok(&m, &mut env.store, &s3.lc_ix(&b_a, 45, None, true), "a2-S3-stake-back");
        assert_eq!(get_acc(&env.store, &payer_3).lamports, payer3_before + stake3, "A2 D3 refused payer must get its stake back");
        assert_eq!(get_acc(&env.store, &env.float).lamports, float3_before, "A2 D3 float must not move");
        assert_eq!(get_acc(&env.store, &s1.nf).data, tomb1, "A2 D3 tombstone must stay bound to S1");
        let fd = get_acc(&env.store, &env.float).data.clone();
        assert_eq!((u64::from_le_bytes(fd[1..9].try_into().unwrap()), u64::from_le_bytes(fd[9..17].try_into().unwrap())), (0, 0), "A2 D3 float counters");
        println!("CONC A2 D3 PASS: birth on a paid note is refused (193); stake={stake3} back to its payer, float unchanged");
    }

    // G17: owner O is born first and is still in setup when copier C (same public input and proof, another payer)
    // runs setup, attach, queries, op 40 and op 41 and pays the proof's recipient. O was born before the payout, so its
    // attach is not late and anyone's op 45 returns O's stake. An O that has not attached lost no race (G18): anyone's
    // op 45 before the deadline is refused, so O attaches first and then reclaims.
    {
        m.sysvars.clock.slot = 100;
        let mut env = Env::new(&m, 2_000_000_000, 20_000_000_000, 1_000_000_000);
        let owner = Pubkey::new_from_array([0x44; 32]);
        let copier = Pubkey::new_from_array([0x55; 32]);
        env.deposit(&m, owner, 1_000_000_000, &p_a, &c_a, "g17-dep-a");
        env.deposit(&m, copier, 800_000_000, &p_e, &c_e, "g17-dep-e");
        let so = SessionHandle::new(&mut env, owner, &b_a);
        so.run_to_attach(&m, &mut env, &b_a, "g17-O");
        assert_eq!(get_acc(&env.store, &so.keys[3]).data[LATE_ATTACH_OFF], 0, "A2 G17 owner born late");
        let sc = SessionHandle::new(&mut env, copier, &b_a);
        sc.run_phase1_to_cache(&m, &mut env, &b_a, "g17-C");
        sc.run_queries(&m, &mut env, &b_a, 0..42, "g17-C");
        invoke_ok(&m, &mut env.store, &sc.lc_ix(&b_a, 40, None, true), "g17-C-finalize");
        invoke_ok(&m, &mut env.store, &sc.lc_ix(&b_a, 41, None, true), "g17-C-payout");
        invoke_ok(&m, &mut env.store, &sc.lc_ix(&b_a, 42, None, true), "g17-C-close");
        let tomb = get_acc(&env.store, &sc.nf).data.clone();
        assert_eq!(tomb[0], 2, "A2 G17 copier paid");
        assert_eq!(&tomb[1..33], sc.keys[3].as_ref(), "A2 G17 tombstone names the copier");
        let before_attach = env.store.clone();
        let stake_o = get_acc(&env.store, &so.keys[5]).lamports;
        invoke_err(&m, &env.store, &so.lc_ix(&b_a, 45, None, false), 181, "g18-O-reclaim-anyone-unattached");
        for attach in [true] {
            env.store = before_attach.clone();
            if attach {
                invoke_ok(&m, &mut env.store, &so.lc_ix(&b_a, 39, None, true), "g17-O-attach-after-payout");
                let sess = get_acc(&env.store, &so.keys[3]).data.clone();
                assert_eq!((sess[META_OFF], sess[LATE_ATTACH_OFF]), (1, 0), "A2 G17 owner attach marked late");
            }
            let payer_before = get_acc(&env.store, &owner).lamports;
            let float_before = get_acc(&env.store, &env.float).lamports;
            let held: u64 = so.keys.iter().map(|k| get_acc(&env.store, k).lamports).sum();
            invoke_ok(&m, &mut env.store, &so.lc_ix(&b_a, 45, None, false), &format!("g17-O-reclaim-anyone-attach-{attach}"));
            assert_eq!(get_acc(&env.store, &owner).lamports, payer_before + stake_o, "A2 G17 owner lost its stake (attach={attach})");
            assert_eq!(get_acc(&env.store, &env.float).lamports, float_before + held - stake_o, "A2 G17 float (attach={attach})");
            assert_eq!(get_acc(&env.store, &sc.nf).data, tomb, "A2 G17 tombstone must stay bound to the copier");
            for k in &so.keys {
                assert!(get_acc(&env.store, k).data.is_empty(), "A2 G17 owner role left open (attach={attach})");
            }
            let fd = get_acc(&env.store, &env.float).data.clone();
            assert_eq!((u64::from_le_bytes(fd[1..9].try_into().unwrap()), u64::from_le_bytes(fd[9..17].try_into().unwrap())), (0, 0), "A2 G17 float counters (attach={attach})");
            println!("CONC A2 G17 PASS: owner born before the copier's payout, attach={attach}, anyone's op 45 returns stake={stake_o}; float gain {}", held - stake_o);
        }
    }

    // =========================================================================
    // TEST A3: 300 appends during an open session cannot expire the pinned root.
    // A session created after those appends rejects the old proof at birth (Custom 164).
    // =========================================================================
    {
        m.sysvars.clock.slot = 100;
        let mut env = Env::new(&m, 1_000_000_000, 100_000_000_000, 1_000_000_000);
        let payer_a = Pubkey::new_from_array([0xA3; 32]);
        let depositor = Pubkey::new_from_array([0xD3; 32]);

        env.deposit(&m, payer_a, 1_000_000_000, &p_a, &c_a, "a3-dep-a");
        env.deposit(&m, depositor, 800_000_000, &p_e, &c_e, "a3-dep-e");

        let sess_a = SessionHandle::new(&mut env, payer_a, &b_a);
        sess_a.run_phase1_to_cache(&m, &mut env, &b_a, "a3-A");
        sess_a.run_queries(&m, &mut env, &b_a, 0..42, "a3-A");

        let fill = 10_000_000u64;
        for i in 0..300u32 {
            let mut pre = [0u8; 36];
            pre[0..4].copy_from_slice(&i.to_le_bytes());
            pre[4] = 0xC3;
            let cm = pool_stmt::notetree::commit_note_bytes(&pre, fill).expect("a3 filler");
            env.deposit(&m, depositor, fill, &pre, &cm, &format!("a3-fill-{i}"));
        }

        invoke_ok(&m, &mut env.store, &sess_a.lc_ix(&b_a, 40, None, true), "a3-finalize-after-300");
        invoke_ok(&m, &mut env.store, &sess_a.lc_ix(&b_a, 41, None, true), "a3-payout-after-300");
        invoke_ok(&m, &mut env.store, &sess_a.lc_ix(&b_a, 42, None, true), "a3-close-after-300");

        let payer_b = Pubkey::new_from_array([0xB3; 32]);
        let sess_b = SessionHandle::new(&mut env, payer_b, &b_a);
        invoke_ok(&m, &mut env.store, &sess_b.create_ix(&b_a, 5), "a3-later-stake");
        invoke_err(&m, &env.store, &sess_b.create_ix(&b_a, 3), 164, "a3-later-session-old-proof");
        println!("CONC A3 PASS: 300 appends during an open session still pay; a later session rejects the old proof at create with Custom(164)");
    }

    // =========================================================================
    // TEST A4: N sessions open until float runs short -> Custom(146), unblocked by close or top-up
    // =========================================================================
    {
        m.sysvars.clock.slot = 100;
        // P1a: no cache. A session's peak is admission: session rent plus the phase-1 promise
        // (max input 12,800 B + progress + output). Both suites share it. The seed holds 3.5 peaks.
        let peak_t192 = m.sysvars.rent.minimum_balance(SESSION_BYTES)
            + m.sysvars.rent.minimum_balance(12_800)
            + m.sysvars.rent.minimum_balance(16_384)
            + m.sysvars.rent.minimum_balance(SETUP_FRAME_BYTES);
        let peak_t128 = peak_t192;
        // r16: 397,555,200 at 6,960 x 1.0; follows the POOL_RENT schedule.
        assert_eq!(peak_t192, crate::rent_formula((SESSION_BYTES + 12_800 + 16_384 + SETUP_FRAME_BYTES) as u64 + 3 * 128), "CONC A4 no-cache peak");
        let float_seed = 3 * peak_t192 + peak_t192 / 2;
        let mut env = Env::new(&m, float_seed, 20_000_000_000, 1_000_000_000);

        // The proof is against the root after notes A and E. Pin that root before the sessions open.
        env.deposit(&m, Pubkey::new_from_array([0xD4; 32]), 1_000_000_000, &p_a, &c_a, "a4-dep-a");
        env.deposit(&m, Pubkey::new_from_array([0xD5; 32]), 800_000_000, &p_e, &c_e, "a4-dep-e");

        // Open 3 sessions through phase 1 (their peak) -> 3 * 397,555,200 = 1,192,665,600 lamports fronted or reserved
        let mut sessions = Vec::new();
        for i in 0..3u8 {
            let p = Pubkey::new_from_array([0x40 + i; 32]);
            let s = SessionHandle::new(&mut env, p, &b_a);
            s.run_to_attach(&m, &mut env, &b_a, &format!("a4-s{i}"));
            sessions.push(s);
        }
        let fl = get_acc(&env.store, &env.float);
        let avail_after_3 = fl.lamports - float_min - u64::from_le_bytes(fl.data[1..9].try_into().unwrap());
        // P3a: the two self-paid deposits above each paid the 0.0001 SOL fee into the float.
        assert_eq!(avail_after_3, float_seed - 3 * peak_t192 + 200_000);
        assert!(avail_after_3 < peak_t192);

        // 4th session: query (stake) succeeds, session create fails with Custom(146)
        let p3 = Pubkey::new_from_array([0x43; 32]);
        let s3 = SessionHandle::new(&mut env, p3, &b_a);
        invoke_ok(&m, &mut env.store, &s3.create_ix(&b_a, 5), "a4-s3-stake");
        let float_before_extras = get_acc(&env.store, &env.float).clone();
        // Serialized the way Solana would serialize the writable float: each extra create
        // is attempted against the same committed float, and none of them may land.
        let mut extras = vec![s3];
        for payer_byte in [0x44u8, 0x45, 0x46] {
            let extra = SessionHandle::new(&mut env, Pubkey::new_from_array([payer_byte; 32]), &b_a);
            invoke_ok(&m, &mut env.store, &extra.create_ix(&b_a, 5), &format!("a4-extra{}-stake", payer_byte));
            extras.push(extra);
        }
        for (n, extra) in extras.iter().enumerate() {
            let ix = extra.create_ix(&b_a, 3);
            let sub = subset(&env.store, &ix);
            let r = m.process_instruction(&ix, &sub);
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(146))", "CONC a4-extra{n} expected Custom(146), got {:?}", r.raw_result);
            let left = r.get_account(&extra.keys[3]).cloned().unwrap_or_default();
            assert!(left.data.is_empty() && left.lamports == 0, "CONC a4-extra{n} session committed: data {} lamports {}", left.data.len(), left.lamports);
        }
        assert_eq!(get_acc(&env.store, &env.float).lamports, float_before_extras.lamports, "CONC a4 extras moved float lamports");
        assert_eq!(get_acc(&env.store, &env.float).data, float_before_extras.data, "CONC a4 extras changed float reservation");
        let s3 = extras.remove(0);

        // Branch 1: top-up float -> 4th session proceeds through Phase 2
        {
            let mut env_top = Env {
                pool: env.pool, notetree: env.notetree, config: env.config,
                float: env.float, system: env.system, gov_vault: env.gov_vault,
                store: env.store.clone(),
            };
            env_top.top_up_float(&m, Pubkey::new_from_array([0x49; 32]), peak_t192, "a4-topup");
            for r in [3, 0, 1, 2] {
                let ix = s3.create_ix(&b_a, r);
                for step in 0..s3.sizes[r].div_ceil(10240) {
                    invoke_ok(&m, &mut env_top.store, &ix, &format!("a4-topup-s3-create-{r}-{step}"));
                }
            }
        }

        // Branch 2: close/reclaim session 0 -> frees float -> 4th session proceeds
        {
            m.sysvars.clock.slot = 100 + TIMEOUT_SLOTS + 1;
            invoke_ok(&m, &mut env.store, &sessions[0].lc_ix(&b_a, 45, None, false), "a4-reclaim-s0");
            for r in [3, 0, 1, 2] {
                let ix = s3.create_ix(&b_a, r);
                for step in 0..s3.sizes[r].div_ceil(10240) {
                    invoke_ok(&m, &mut env.store, &ix, &format!("a4-after-close-s3-create-{r}-{step}"));
                }
            }
        }
        let per_sol_t192 = 1_000_000_000.0 / (peak_t192 as f64);
        let per_sol_t128 = 1_000_000_000.0 / (peak_t128 as f64);
        println!(
            "CONC A4 PASS: a 3.5-peak float holds 3 concurrent no-cache sessions at peak, 4th gets Custom(146), unblocked by top-up & close; T192={peak_t192} lam/sess ({per_sol_t192:.4} sess/SOL), T128={peak_t128} lam/sess ({per_sol_t128:.4} sess/SOL)"
        );
    }

    // =========================================================================
    // TEST A5: Same session/query seeds -> no cross-talk, no cross-user advance/close
    // =========================================================================
    {
        m.sysvars.clock.slot = 100;
        let mut env = Env::new(&m, 2_000_000_000, 20_000_000_000, 1_000_000_000);
        let payer_1 = Pubkey::new_from_array([0x51; 32]);
        let payer_2 = Pubkey::new_from_array([0x52; 32]);

        env.deposit(&m, payer_1, 1_000_000_000, &p_a, &c_a, "a5-dep-a");
        env.deposit(&m, payer_2, 800_000_000, &p_e, &c_e, "a5-dep-e");

        // 5a: Different payers, SAME digest -> disjoint PDAs, zero cross-talk
        let s1 = SessionHandle::new(&mut env, payer_1, &b_a);
        let s2 = SessionHandle::new(&mut env, payer_2, &b_a);
        assert_ne!(s1.keys[3], s2.keys[3], "A5 session PDAs must differ across payers");
        assert_ne!(s1.keys[5], s2.keys[5], "A5 query PDAs must differ across payers");

        // Open s1 through Phase 1 create + upload input (before setup)
        for r in [5, 3, 0, 1, 2] {
            let ix = s1.create_ix(&b_a, r);
            for step in 0..s1.sizes[r].div_ceil(10240) {
                invoke_ok(&m, &mut env.store, &ix, &format!("a5-s1-create-{r}-{step}"));
            }
        }
        // 5c (same payer, same digest): a duplicate create must not touch session state.
        // The session resend is a real transaction, so the counter rises by one. The query
        // account is the stake role and does not count against the session.
        let s1_snap_before = get_acc(&env.store, &s1.keys[3]).clone();
        invoke_ok(&m, &mut env.store, &s1.create_ix(&b_a, 3), "a5-s1-dup-create-session");
        invoke_ok(&m, &mut env.store, &s1.create_ix(&b_a, 5), "a5-s1-dup-create-query");
        let s1_after_dup = get_acc(&env.store, &s1.keys[3]).clone();
        let tx_at = META_OFF + 168;
        assert_eq!(s1_after_dup.lamports, s1_snap_before.lamports, "A5 dup create moved lamports");
        assert_eq!(s1_after_dup.data[..tx_at], s1_snap_before.data[..tx_at], "A5 dup create altered session body");
        assert_eq!(s1_after_dup.data[tx_at + 2..], s1_snap_before.data[tx_at + 2..], "A5 dup create wrote past the counter");
        let before_tx = u16::from_le_bytes(s1_snap_before.data[tx_at..tx_at + 2].try_into().unwrap());
        let after_tx = u16::from_le_bytes(s1_after_dup.data[tx_at..tx_at + 2].try_into().unwrap());
        assert_eq!(after_tx, before_tx + 1, "A5 dup create must count the session resend once");

        for (i, chunk) in b_a.input.chunks(3600).enumerate() {
            invoke_ok(&m, &mut env.store, &s1.upload_ix(payer_1, &b_a, 0, i * 3600, chunk), &format!("a5-s1-up-{i}"));
        }
        // Same payer trying to overwrite input with different bytes -> Custom(143)
        let mut flipped = b_a.input[..32].to_vec();
        flipped[0] ^= 1;
        invoke_err(&m, &env.store, &s1.upload_ix(payer_1, &b_a, 0, 0, &flipped), 143, "a5-s1-overwrite-input");

        // 5b: payer_2 tries to upload into s1's input/query -> Custom(139), setup s1 -> Custom(144), attach s1 -> Custom(105)
        invoke_err(&m, &env.store, &s1.upload_ix(payer_2, &b_a, 0, 0, &b_a.input[..32]), 139, "a5-p2-upload-s1-input");
        invoke_err(&m, &env.store, &s1.upload_ix(payer_2, &b_a, 5, 0, &[1u8; 32]), 139, "a5-p2-upload-s1-query");
        invoke_err(&m, &env.store, &s1.setup_ix(payer_2, &b_a, 0), 144, "a5-p2-setup-s1");
        invoke_err(&m, &env.store, &s1.lc_ix(&b_a, 39, Some(payer_2), true), 105, "a5-p2-attach-s1");

        // Snapshot s1 accounts, then advance s2 (same digest!) through Phase 1 + attach + cache + query 0
        let s1_all_before: Vec<Account> = s1.keys.iter().map(|k| get_acc(&env.store, k).clone()).collect();
        s2.run_phase1_to_cache(&m, &mut env, &b_a, "a5-s2");
        s2.run_queries(&m, &mut env, &b_a, 0..1, "a5-s2");
        let s1_all_after: Vec<Account> = s1.keys.iter().map(|k| get_acc(&env.store, k).clone()).collect();
        assert_eq!(s1_all_before, s1_all_after, "A5 zero cross-talk from s2 to s1");

        // Advance s1 through setup-0..7, attach, cache, queries 0..42
        for stage in 0..8u8 {
            invoke_ok(&m, &mut env.store, &s1.setup_ix(payer_1, &b_a, stage), &format!("a5-s1-setup-{stage}"));
        }
        // Same payer trying to overwrite frozen input after setup -> Custom(142)
        invoke_err(&m, &env.store, &s1.upload_ix(payer_1, &b_a, 0, 0, &flipped), 142, "a5-s1-overwrite-frozen");

        invoke_ok(&m, &mut env.store, &s1.lc_ix(&b_a, 39, None, true), "a5-s1-attach");
        // Duplicate attach with wrong nfhash -> Custom(114)
        {
            let mut bad_att = s1.lc_ix(&b_a, 39, None, true);
            bad_att.data[33] ^= 1;
            let alt_nf = Pubkey::find_program_address(&[b"nullifier", env.pool.as_ref(), &bad_att.data[33..65]], &program()).0;
            bad_att.accounts[8].pubkey = alt_nf;
            invoke_err(&m, &env.store, &bad_att, 114, "a5-s1-reattach-bad-nf");
        }
        let ix4 = s1.create_ix(&b_a, 4);
        for step in 0..s1.sizes[4].div_ceil(10240) {
            invoke_ok(&m, &mut env.store, &ix4, &format!("a5-s1-create-4-{step}"));
        }
        // payer_2 cannot run query-0 on s1 -> Custom(144)
        invoke_err(&m, &env.store, &s1.query_ix(payer_2, &b_a, 0), 144, "a5-p2-query-s1");

        s1.run_queries(&m, &mut env, &b_a, 0..42, "a5-s1");
        // payer_2 cannot finalize/payout/close s1 -> Custom(105), nor reclaim before timeout -> Custom(181)
        invoke_err(&m, &env.store, &s1.lc_ix(&b_a, 40, Some(payer_2), true), 105, "a5-p2-finalize-s1");
        invoke_err(&m, &env.store, &s1.lc_ix(&b_a, 41, Some(payer_2), true), 105, "a5-p2-payout-s1");
        invoke_err(&m, &env.store, &s1.lc_ix(&b_a, 42, Some(payer_2), true), 105, "a5-p2-close-s1");
        invoke_err(&m, &env.store, &s1.lc_ix(&b_a, 45, None, false), 181, "a5-p2-reclaim-active-s1");

        // s1 finalizes & pays out. After the deadline anyone may sweep it: the stake returns to the payer,
        // and a caller-supplied nullifier hash cannot select a different account.
        invoke_ok(&m, &mut env.store, &s1.lc_ix(&b_a, 40, None, true), "a5-s1-finalize");
        invoke_ok(&m, &mut env.store, &s1.lc_ix(&b_a, 41, None, true), "a5-s1-payout");
        m.sysvars.clock.slot = 100 + TIMEOUT_SLOTS + 1;
        {
            let mut wrong = s1.lc_ix(&b_a, 45, None, false);
            wrong.data[33] ^= 1;
            wrong.accounts[8].pubkey = Pubkey::find_program_address(&[b"nullifier", env.pool.as_ref(), &wrong.data[33..65]], &program()).0;
            let mut snap = env.store.clone();
            snap.push((wrong.accounts[8].pubkey, Account::default()));
            invoke_err(&m, &snap, &wrong, 186, "a5-reclaim-wrong-nullifier");
        }
        let stake_lam = get_acc(&env.store, &s1.keys[5]).lamports;
        let payer_before = get_acc(&env.store, &payer_1).lamports;
        let nf_before = get_acc(&env.store, &s1.nf).data.clone();
        invoke_ok(&m, &mut env.store, &s1.lc_ix(&b_a, 45, None, false), "a5-reclaim-paid-s1");
        assert_eq!(get_acc(&env.store, &payer_1).lamports, payer_before + stake_lam, "A5 paid reclaim must return the stake");
        assert_eq!(get_acc(&env.store, &s1.nf).data, nf_before, "A5 paid reclaim must leave the spent nullifier");
        assert!(get_acc(&env.store, &s1.keys[3]).data.is_empty(), "A5 paid session must be swept");
        println!("CONC A5 PASS: zero cross-talk across same-digest payers; cross-user upload(139)/setup(144)/query(144)/attach-fin-pay-close(105)/reclaim-active(181)/reclaim-paid(stake returned) & dup-seed overwrite(143/142/114) all blocked");
    }

    println!("CONC SUMMARY: ALL 6 MOLLUSK INTERLEAVING TESTS (A1..A6) PASSED");
}

/// reviewer F3: CU envelope of ops 41 and 53/55 on the PROD ELF. PDA bump searches are the input-dependent cost
/// (each extra bump attempt is one create_program_address syscall). The run grinds 2^bits payers per digest on the
/// host, counts the attempts of op 41's payer-dependent searches (the six session roles), then runs the full
/// session flow on the prod ELF for the worst payers found and for the first plain payers. It does the same for
/// deposit commitments (pending + seen searches; ops 53 and 55). The limit is 4M so no case is cut at 1.4M.
/// Usage: pool-harness cu-envelope <prod-elf.so> <out/conc-e2e/part-a> <bits> <out.json>
pub fn envelope(so: &str, part_a_dir: &str, bits: u32, out: &str) {
    let elf = fs::read(so).unwrap();
    let elf_sha = hex32(&hash(&elf));
    let mut m = mollusk(&elf, 262144, 4_000_000);
    crate::set_rent(&mut m);
    m.sysvars.clock.slot = 100;
    m.sysvars.clock.unix_timestamp = 1_700_000_000;
    let tries = |seeds: &[&[u8]]| 256 - Pubkey::find_program_address(seeds, &program()).1 as u32;
    let fixed: Vec<(&str, u32)> = [&b"pool-r4"[..], b"float-r4", b"notetree-r4", b"config-r4"]
        .iter().map(|s| (std::str::from_utf8(s).unwrap(), tries(&[s]))).collect();
    let deps_raw = fs::read(format!("{part_a_dir}/deposits-aebcd.bin")).unwrap();
    let deps: Vec<[u8; 36]> = deps_raw.chunks_exact(36).map(|c| c.try_into().unwrap()).collect();
    let specs: [(u8, u64); 5] = [(0x11, 1_000_000_000), (0x15, 800_000_000), (0x12, 400_000_000), (0x13, 300_000_000), (0x14, 200_000_000)];
    let pres: Vec<[u8; 36]> = specs.iter().map(|&(s, a)| pre_and_leaf(s, a).0).collect();
    let mut cases: Vec<String> = vec![];
    let payer_of = |i: u64| Pubkey::new_from_array(hash(&[b"f3-payer".as_slice(), &i.to_le_bytes()].concat()));
    for (name, ndeps) in [("e-exit", 5usize), ("a-exit", 2usize)] {
        let b = load_bundle(&format!("{part_a_dir}/{name}"));
        let pool = Env::new(&m, 2_000_000_000, 20_000_000_000, 1_000_000_000).pool;
        let nf_tries = tries(&[b"nullifier", pool.as_ref(), &b.nfhash]);
        let role_tries = |p: &Pubkey| -> u32 { ROLES.iter().map(|r| tries(&[b"r4", p.as_ref(), &b.digest, r])).sum() };
        let n = 1u64 << bits;
        let mut hist = vec![0u64; 64];
        let mut worst: Vec<(u32, u64)> = vec![];
        for i in 0..n {
            let t = role_tries(&payer_of(i));
            hist[(t as usize).min(63)] += 1;
            worst.push((t, i));
            if worst.len() > 64 { worst.sort_by(|x, y| y.cmp(x)); worst.truncate(8); }
        }
        worst.sort_by(|x, y| y.cmp(x)); worst.truncate(4);
        let picks: Vec<(u32, u64)> = worst.iter().cloned().chain((0..4).map(|i| (role_tries(&payer_of(i)), i))).collect();
        let hs: Vec<String> = hist.iter().enumerate().filter(|(_, c)| **c > 0).map(|(t, c)| format!("\"{t}\":{c}")).collect();
        cases.push(format!("{{\"kind\":\"payer-grind\",\"bundle\":\"{name}\",\"payers\":{n},\"nullifier_tries\":{nf_tries},\"role_tries_hist\":{{{}}}}}", hs.join(",")));
        for (t, i) in picks {
            let mut env = Env::new(&m, 2_000_000_000, 20_000_000_000, 1_000_000_000);
            let who = Pubkey::new_from_array([0xA1; 32]);
            for k in 0..ndeps {
                env.deposit(&m, who, specs[k].1, &pres[k], &deps[k], &format!("f3-{name}-dep{k}"));
            }
            let payer = payer_of(i);
            let s = SessionHandle::new(&mut env, payer, &b);
            s.run_phase1_to_cache(&m, &mut env, &b, "f3");
            s.run_queries(&m, &mut env, &b, 0..42, "f3");
            let fin = invoke_ok(&m, &mut env.store, &s.lc_ix(&b, 40, None, true), "f3-finalize");
            let pay = invoke_ok(&m, &mut env.store, &s.lc_ix(&b, 41, None, true), "f3-payout");
            println!("F3 op41 {name} payer#{i} role_tries {t} nullifier_tries {nf_tries}: CU {pay} (op 40 {fin})");
            cases.push(format!("{{\"kind\":\"op41\",\"bundle\":\"{name}\",\"payer_index\":{i},\"payer\":\"{payer}\",\"role_tries\":{t},\"nullifier_tries\":{nf_tries},\"deposits_before\":{ndeps},\"op40_cu\":{fin},\"op41_cu\":{pay}}}"));
        }
    }
    // Deposits: commitments from (seed byte, amount). Grind amounts for the worst pending + seen searches.
    let leaf_tries = |cm: &[u8; 36]| tries(&[b"pend-r4", &cm[..32], &cm[32..36]]) + tries(&[b"seen-r4", &cm[..32], &cm[32..36]]);
    let mut dw: Vec<(u32, u64)> = vec![];
    let nd = 1u64 << bits.min(14);
    for j in 0..nd {
        let amt = 100_000_000 + j * 1_000;
        let (_, cm) = pre_and_leaf(0x77, amt);
        dw.push((leaf_tries(&cm), amt));
        if dw.len() > 64 { dw.sort_by(|x, y| y.cmp(x)); dw.truncate(8); }
    }
    dw.sort_by(|x, y| y.cmp(x)); dw.truncate(4);
    for (t, amt) in dw.into_iter().chain((0..4).map(|j| { let a = 100_000_000 + j * 1_000; (leaf_tries(&pre_and_leaf(0x77, a).1), a) })) {
        let mut env = Env::new(&m, 2_000_000_000, 20_000_000_000, 1_000_000_000);
        let (pre, cm) = pre_and_leaf(0x77, amt);
        let who = Pubkey::new_from_array([0xA2; 32]);
        ensure_acc(&mut env.store, who, Account { lamports: 50_000_000_000, ..acct(vec![], Pubkey::default()) });
        let (bind, app) = env.deposit2(&m, who, amt, &pre, &cm, "f3-dep");
        println!("F3 op53/55 amount {amt} pend+seen tries {t}: op 53 CU {bind} op 55 CU {app}");
        cases.push(format!("{{\"kind\":\"op53-55\",\"seed\":119,\"amount\":{amt},\"pend_seen_tries\":{t},\"op53_cu\":{bind},\"op55_cu\":{app}}}"));
    }
    // Op 55's own spread over commitment values (no bump search in op 55): 512 commitments, each the first append.
    let mut spread: Vec<(u64, u64)> = vec![];
    for j in 0..512u64 {
        let amt = 200_000_000 + j * 7_919;
        let mut env = Env::new(&m, 2_000_000_000, 20_000_000_000, 1_000_000_000);
        let (pre, cm) = pre_and_leaf(0x78, amt);
        let who = Pubkey::new_from_array([0xA3; 32]);
        let (_, app) = env.deposit2(&m, who, amt, &pre, &cm, "f3-spread");
        spread.push((app, amt));
    }
    spread.sort();
    let (lo, hi) = (spread[0], spread[spread.len() - 1]);
    println!("F3 op55 spread over 512 commitments: min {} (amount {}) max {} (amount {}) median {}", lo.0, lo.1, hi.0, hi.1, spread[256].0);
    let sv: Vec<String> = spread.iter().map(|(c, a)| format!("[{a},{c}]")).collect();
    cases.push(format!("{{\"kind\":\"op55-spread\",\"seed\":120,\"amount_cu\":[{}]}}", sv.join(",")));
    let fx: Vec<String> = fixed.iter().map(|(s, t)| format!("\"{s}\":{t}")).collect();
    fs::write(out, format!("{{\"elf_sha256\":\"{elf_sha}\",\"program\":\"{}\",\"fixed_seed_tries\":{{{}}},\"cases\":[\n{}\n]}}\n", program(), fx.join(","), cases.join(",\n"))).unwrap();
    println!("F3 ENVELOPE written {out}");
}
fn hex32(b: &[u8; 32]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }

/// reviewer F3 gate: D0 = op 41's cost with the session, stake and nullifier each found on the first bump try.
/// op 41 CU = D0 + 1,500 x extra tries (checked here with zero residual over 16 payers per bundle, worst of 2^bits
/// included). D0 is then swept over change notes, tree indices, nullifier funding and transaction shapes on the
/// PROD ELF. Exits 1 when any D0 exceeds `max_d0`. Usage: pool-harness d0-matrix <prod-elf> <part-a> <bits> <notes>
/// <max_d0> <out.json>
pub fn d0_matrix(so: &str, part_a_dir: &str, bits: u32, notes: u64, max_d0: u64, out: &str) {
    let elf = fs::read(so).unwrap();
    let elf_sha = hex32(&hash(&elf));
    let mut m = mollusk(&elf, 262144, 4_000_000);
    crate::set_rent(&mut m);
    m.sysvars.clock.slot = 100;
    m.sysvars.clock.unix_timestamp = 1_700_000_000;
    let tries = |seeds: &[&[u8]]| 256 - Pubkey::find_program_address(seeds, &program()).1 as u64;
    let fixed: Vec<(&str, u64)> = [&b"pool-r4"[..], b"float-r4", b"notetree-r4", b"config-r4"]
        .iter().map(|s| (std::str::from_utf8(s).unwrap(), tries(&[s]))).collect();
    let deps_raw = fs::read(format!("{part_a_dir}/deposits-aebcd.bin")).unwrap();
    let deps: Vec<[u8; 36]> = deps_raw.chunks_exact(36).map(|c| c.try_into().unwrap()).collect();
    let specs: [(u8, u64); 5] = [(0x11, 1_000_000_000), (0x15, 800_000_000), (0x12, 400_000_000), (0x13, 300_000_000), (0x14, 200_000_000)];
    let pres: Vec<[u8; 36]> = specs.iter().map(|&(s, a)| pre_and_leaf(s, a).0).collect();
    let payer_of = |i: u64| Pubkey::new_from_array(hash(&[b"f3-payer".as_slice(), &i.to_le_bytes()].concat()));
    let mut cases: Vec<String> = vec![];
    let mut worst_d0 = 0u64;
    let mut worst_cu = 0u64;
    let rent33 = m.sysvars.rent.minimum_balance(33);
    for (name, ndeps) in [("e-exit", 5usize), ("a-exit", 2usize)] {
        let b = load_bundle(&format!("{part_a_dir}/{name}"));
        // Env, deposits, session to op 40 for one payer; returns the store and the op 41 instruction.
        let prep = |payer: Pubkey| {
            let mut env = Env::new(&m, 2_000_000_000, 20_000_000_000, 1_000_000_000);
            let who = Pubkey::new_from_array([0xA1; 32]);
            for k in 0..ndeps { env.deposit(&m, who, specs[k].1, &pres[k], &deps[k], "d0-dep"); }
            let s = SessionHandle::new(&mut env, payer, &b);
            s.run_phase1_to_cache(&m, &mut env, &b, "d0");
            s.run_queries(&m, &mut env, &b, 0..42, "d0");
            invoke_ok(&m, &mut env.store, &s.lc_ix(&b, 40, None, true), "d0-finalize");
            let ix = s.lc_ix(&b, 41, None, true);
            (env, ix)
        };
        let pool = Env::new(&m, 2_000_000_000, 20_000_000_000, 1_000_000_000).pool;
        let nf_t = tries(&[b"nullifier", pool.as_ref(), &b.nfhash]);
        let sq = |p: &Pubkey| (tries(&[b"r4", p.as_ref(), &b.digest, b"session"]), tries(&[b"r4", p.as_ref(), &b.digest, b"query"]));
        let extra = |p: &Pubkey| { let (s, q) = sq(p); (s - 1) + (q - 1) + (nf_t - 1) };
        // 1. Slope: the 8 worst of 2^bits payers (session + stake tries) and the first 8.
        let mut worst: Vec<(u64, u64)> = vec![];
        for i in 0..(1u64 << bits) {
            let (s, q) = sq(&payer_of(i));
            worst.push((s + q, i));
            if worst.len() > 64 { worst.sort_by(|x, y| y.cmp(x)); worst.truncate(8); }
        }
        worst.sort_by(|x, y| y.cmp(x)); worst.truncate(8);
        let mut d0s = vec![];
        // V7 rollover test 10: the same slope with op 41 appending into tree 1 (stored-bump address check), at its last
        // leaf with the standby flag set (the seal branch), so the extra-tries law holds on tree k >= 1 as well.
        let mut d0s1 = vec![];
        let mut d0s1u: Vec<u64> = vec![];
        let (t1, b1) = Pubkey::find_program_address(&[b"notetree-r4", &1u32.to_le_bytes()], &program());
        for i in worst.iter().map(|w| w.1).chain(0..8) {
            let p = payer_of(i);
            let (mut env, ix) = prep(p);
            {
                let mut st = env.store.clone();
                let mut acc = get_acc(&st, &env.notetree).clone();
                let last = pool_stmt::notetree::TREE_CAPACITY - 1;
                acc.data[4..8].copy_from_slice(&last.to_le_bytes());
                acc.data[20..24].copy_from_slice(&1u32.to_le_bytes());
                acc.data[26] = b1;
                acc.data[27] = 1;
                st.push((t1, acc));
                st.iter_mut().find(|(k, _)| *k == env.pool).unwrap().1.data[100..104].copy_from_slice(&1u32.to_le_bytes());
                let mut ix1 = ix.clone();
                ix1.accounts[12].pubkey = t1;
                if fee_wallet_mode() {
                    // r29 L-2: the combined worst: tree 1, its last leaf (seal), and the fee wallet set but empty, so the
                    // payout reads Rent and sends the fee to the Float (counted).
                    let mut su = st.clone();
                    assert_eq!(ix1.accounts[14].pubkey, fee_wallet());
                    su.iter_mut().find(|(k, _)| *k == fee_wallet()).unwrap().1.lamports = 0;
                    let f0 = get_acc(&su, &env.float).lamports;
                    let cuu = invoke_ok(&m, &mut su, &ix1, "d0-slope-tree1-wallet-under-rent");
                    assert_eq!(get_acc(&su, &t1).data[25], 1, "D0 slope tree 1 under-rent sealed");
                    assert_eq!(get_acc(&su, &fee_wallet()).lamports, 0, "D0 slope tree 1 under-rent wallet untouched");
                    assert!(get_acc(&su, &env.float).lamports > f0, "D0 slope tree 1 under-rent fee to the Float");
                    let d0u = cuu - 1_500 * extra(&p);
                    println!("D0 slope tree 1 (seal, fee wallet under rent) {name} payer#{i}: CU {cuu} D0 {d0u}");
                    cases.push(format!("{{\"kind\":\"slope-tree1-seal-wallet-under-rent\",\"bundle\":\"{name}\",\"payer_index\":{i},\"cu\":{cuu},\"d0\":{d0u}}}"));
                    d0s1u.push(d0u); worst_cu = worst_cu.max(cuu);
                }
                let cu1 = invoke_ok(&m, &mut st, &ix1, "d0-slope-tree1");
                assert_eq!(get_acc(&st, &t1).data[25], 1, "D0 slope tree 1 sealed");
                let d01 = cu1 - 1_500 * extra(&p);
                println!("D0 slope tree 1 (seal) {name} payer#{i}: CU {cu1} D0 {d01}");
                cases.push(format!("{{\"kind\":\"slope-tree1-seal\",\"bundle\":\"{name}\",\"payer_index\":{i},\"cu\":{cu1},\"d0\":{d01}}}"));
                d0s1.push(d01); worst_cu = worst_cu.max(cu1);
            }
            let cu = invoke_ok(&m, &mut env.store, &ix, "d0-slope");
            let d0 = cu - 1_500 * extra(&p);
            let (s, q) = sq(&p);
            println!("D0 slope {name} payer#{i} session {s} stake {q} nullifier {nf_t}: CU {cu} D0 {d0}");
            cases.push(format!("{{\"kind\":\"slope\",\"bundle\":\"{name}\",\"payer_index\":{i},\"session_tries\":{s},\"stake_tries\":{q},\"nullifier_tries\":{nf_t},\"cu\":{cu},\"d0\":{d0}}}"));
            d0s.push(d0); worst_cu = worst_cu.max(cu);
        }
        assert!(d0s.iter().all(|d| *d == d0s[0]), "D0 SLOPE RESIDUAL {name}: {d0s:?}");
        assert!(d0s1.iter().all(|d| *d == d0s1[0]), "D0 SLOPE RESIDUAL tree 1 {name}: {d0s1:?}");
        println!("D0 slope tree 1 (seal) {name}: zero residual over {} payers, D0 {}", d0s1.len(), d0s1[0]);
        worst_d0 = worst_d0.max(d0s1[0]);
        if fee_wallet_mode() {
            assert!(!d0s1u.is_empty() && d0s1u.iter().all(|d| *d == d0s1u[0]), "D0 SLOPE RESIDUAL tree 1 under-rent {name}: {d0s1u:?}");
            println!("D0 slope tree 1 (seal, fee wallet under rent) {name}: zero residual over {} payers, D0 {}", d0s1u.len(), d0s1u[0]);
            worst_d0 = worst_d0.max(d0s1u[0]);
        }
        println!("D0 slope {name}: zero residual over {} payers, D0 {}", d0s.len(), d0s[0]);
        worst_d0 = worst_d0.max(d0s[0]);
        // 2. The matrix on payer #0's finalized store.
        let p0 = payer_of(0);
        let (env0, ix0) = prep(p0);
        let ex0 = extra(&p0);
        let session = ix0.accounts[5].pubkey;
        let run = |store: &[(Pubkey, Account)], ix: &Instruction| -> u64 {
            let ix = prepared(ix);
            let r = m.process_instruction(&ix, &subset(store, &ix));
            assert!(r.raw_result.is_ok(), "D0 case failed: {:?}", r.raw_result);
            r.compute_units_consumed
        };
        let mut rec = |kind: &str, detail: String, cu: u64, cases: &mut Vec<String>, worst_d0: &mut u64| {
            let d0 = cu - 1_500 * ex0;
            *worst_d0 = (*worst_d0).max(d0);
            cases.push(format!("{{\"kind\":\"{kind}\",\"bundle\":\"{name}\",{detail},\"cu\":{cu},\"d0\":{d0}}}"));
            d0
        };
        // 2a. change notes: overwrite the receipt's c_out (read by op 41 at META_OFF+114).
        let mut nd: Vec<u64> = vec![];
        let mut worst_note = (0u64, [0u8; 36]);
        for j in 0..notes {
            let (_, leaf) = pre_and_leaf(0x79, 100_000_000 + j * 13);
            let mut st = env0.store.clone();
            st.iter_mut().find(|(k, _)| *k == session).unwrap().1.data[META_OFF + 114..META_OFF + 150].copy_from_slice(&leaf);
            let cu = run(&st, &ix0);
            nd.push(rec("change-note", format!("\"amount\":{}", 100_000_000 + j * 13), cu, &mut cases, &mut worst_d0));
            if cu > worst_note.0 { worst_note = (cu, leaf); }
        }
        nd.sort();
        println!("D0 change notes {name}: {} notes, D0 min {} median {} max {}", nd.len(), nd[0], nd[nd.len() / 2], nd[nd.len() - 1]);
        // 2b. tree index (the notetree's next-leaf counter at offset 4).
        let mut idx: Vec<u32> = vec![0, 0x55555, 0xAAAAA];
        idx.extend((1..=20).map(|k| (1u32 << k) - 1));
        let mut idd = vec![];
        for x in idx {
            if x as u64 >= pool_stmt::notetree::TREE_CAPACITY as u64 { continue; }
            let mut st = env0.store.clone();
            let nt = &mut st.iter_mut().find(|(k, _)| *k == env0.notetree).unwrap().1.data;
            nt[4..8].copy_from_slice(&x.to_le_bytes());
            // V7 rollover: the last slot needs the standby flag; the payout there runs the seal branch.
            if x + 1 == pool_stmt::notetree::TREE_CAPACITY { nt[27] = 1; }
            let cu = run(&st, &ix0);
            idd.push((rec("tree-index", format!("\"index\":{x}"), cu, &mut cases, &mut worst_d0), x));
        }
        // 2b'. V7 rollover (tree-rollover.md test 10): the same payout appending into tree 1 (its address checked by
        // create_program_address with the stored bump), at leaf 0 and at its last leaf (the seal branch).
        {
            let cap = pool_stmt::notetree::TREE_CAPACITY;
            let (t1, b1) = Pubkey::find_program_address(&[b"notetree-r4", &1u32.to_le_bytes()], &program());
            let mut ix1 = ix0.clone();
            assert_eq!(ix1.accounts[12].pubkey, env0.notetree);
            ix1.accounts[12].pubkey = t1;
            for x in [0u32, 0xAAAAA, cap - 1] {
                let mut st = env0.store.clone();
                let mut acc = st.iter().find(|(k, _)| *k == env0.notetree).unwrap().1.clone();
                acc.data[4..8].copy_from_slice(&x.to_le_bytes());
                acc.data[20..24].copy_from_slice(&1u32.to_le_bytes());
                acc.data[26] = b1;
                acc.data[27] = (x + 1 == cap) as u8;
                st.push((t1, acc));
                st.iter_mut().find(|(k, _)| *k == env0.pool).unwrap().1.data[100..104].copy_from_slice(&1u32.to_le_bytes());
                let cu = run(&st, &ix1);
                let d0 = rec("tree-k", format!("\"tree\":1,\"index\":{x}"), cu, &mut cases, &mut worst_d0);
                println!("D0 tree 1 {name} index {x}: CU {cu} D0 {d0}");
                if x + 1 == cap {
                    // r29 L-2 combined worst: tree 1, last leaf (seal), the worst change note of 2a, and (fee-wallet route)
                    // the wallet set but empty (Rent read, Float fallback).
                    let mut sc = st.clone();
                    sc.iter_mut().find(|(k, _)| *k == session).unwrap().1.data[META_OFF + 114..META_OFF + 150].copy_from_slice(&worst_note.1);
                    if fee_wallet_mode() { sc.iter_mut().find(|(k, _)| *k == fee_wallet()).unwrap().1.lamports = 0; }
                    let cu = run(&sc, &ix1);
                    let d0 = rec("tree-k-combined", format!("\"tree\":1,\"index\":{x},\"worst_note\":true,\"wallet_under_rent\":{}", fee_wallet_mode()), cu, &mut cases, &mut worst_d0);
                    println!("D0 tree 1 combined (seal, worst change note{}) {name}: CU {cu} D0 {d0}", if fee_wallet_mode() { ", fee wallet under rent" } else { "" });
                }
            }
        }
        idd.sort();
        let worst_index = idd[idd.len() - 1].1;
        println!("D0 tree index {name}: min {:?} max {:?}", idd[0], idd[idd.len() - 1]);
        // 2e. payout kinds. Real: this relayed exit (capped), and a direct exit with the payer as the proof's recipient
        // (born full). Receipt-injected (the session's receipt fields set directly; proof binding of these fields is
        // tested elsewhere, this measures the program's branch cost): top-up, fee-only direct and relayed, direct exit,
        // and each exit in the other query mode.
        let float = env0.float;
        let inject = |f: &dyn Fn(&mut Vec<u8>), a9: Option<Pubkey>| {
            let mut st = env0.store.clone();
            f(&mut st.iter_mut().find(|(k, _)| *k == session).unwrap().1.data);
            let mut ix = ix0.clone();
            if let Some(k) = a9 { ix.accounts[9] = AccountMeta::new(k, false); }
            (st, ix)
        };
        let rd = |d: &[u8], o: usize| u64::from_le_bytes(d[o..o + 8].try_into().unwrap());
        let charged = rd(&env0.store.iter().find(|(k, _)| *k == session).unwrap().1.data, META_OFF + 160);
        let set_recipient = |d: &mut Vec<u8>, k: &Pubkey| d[META_OFF + 72..META_OFF + 104].copy_from_slice(k.as_ref());
        let set_amount = |d: &mut Vec<u8>, v: u64| d[META_OFF + 106..META_OFF + 114].copy_from_slice(&v.to_le_bytes());
        let kinds: Vec<(&str, (Vec<(Pubkey, Account)>, Instruction))> = vec![
            ("relayed-exit-capped", (env0.store.clone(), ix0.clone())),
            ("relayed-exit-full-injected", inject(&|d| d[META_OFF + 168 + 4] = 1, None)),
            ("direct-exit-capped-injected", inject(&|d| set_recipient(d, &p0), Some(p0))),
            ("direct-exit-full-injected", inject(&|d| { set_recipient(d, &p0); d[META_OFF + 168 + 4] = 1; }, Some(p0))),
            ("top-up-injected", inject(&|d| { set_recipient(d, &p0); d[META_OFF + 3] = 1; }, Some(p0))),
            ("fee-only-direct-injected", inject(&|d| { set_recipient(d, &float); set_amount(d, charged); }, Some(float))),
            ("fee-only-relayed-injected", inject(&|d| { set_recipient(d, &float); set_amount(d, charged + 40_000); }, Some(float))),
            ("fee-only-relayed-full-injected", inject(&|d| { set_recipient(d, &float); set_amount(d, charged + 40_000); d[META_OFF + 168 + 4] = 1; }, Some(float))),
        ];
        for (lab, (st, ix)) in &kinds {
            let cu = run(st, ix);
            let d0 = rec("payout-kind", format!("\"payout\":\"{lab}\""), cu, &mut cases, &mut worst_d0);
            println!("D0 payout {lab} {name}: CU {cu} D0 {d0}");
        }
        {
            // Real direct exit: the proof's recipient is the session payer, so the session is born full-path.
            let pr = b.recipient;
            let (mut env, ix) = prep(pr);
            let cu = invoke_ok(&m, &mut env.store, &ix, "d0-direct-real");
            let d0 = cu - 1_500 * extra(&pr);
            worst_d0 = worst_d0.max(d0); worst_cu = worst_cu.max(cu);
            let mode = env.store.iter().find(|(k, _)| *k == ix.accounts[5].pubkey).unwrap().1.data[META_OFF + 168 + 4];
            cases.push(format!("{{\"kind\":\"payout-kind\",\"bundle\":\"{name}\",\"payout\":\"direct-exit-real\",\"mode\":{mode},\"payer\":\"{pr}\",\"extra_tries\":{},\"cu\":{cu},\"d0\":{d0}}}", extra(&pr)));
            println!("D0 payout direct-exit-real (mode {mode}) {name}: CU {cu} D0 {d0}");
        }
        // 2c. nullifier funding: absent (as prepared), pre-funded to rent, part-funded.
        for (lab, l) in [("absent", 0u64), ("rent", rent33), ("part", rent33 / 2)] {
            let mut st = env0.store.clone();
            st.iter_mut().find(|(k, _)| *k == ix0.accounts[8].pubkey).unwrap().1.lamports = l;
            let cu = run(&st, &ix0);
            let d0 = rec("nullifier-funding", format!("\"state\":\"{lab}\",\"lamports\":{l}"), cu, &mut cases, &mut worst_d0);
            println!("D0 nullifier {lab} {name}: {d0}");
        }
        // 2d. transaction shape: 15 other signers before op 41 (16 distinct), and 8 other-program instructions.
        for (lab, nsig) in [("sdk-bound", 0usize), ("signers-16", 15usize), ("prefix-8", 8usize)] {
            let mut st = env0.store.clone();
            let mut chain = vec![];
            if lab == "sdk-bound" {
                // The SDK sends SetComputeUnitLimit + RequestHeapFrame (no accounts) in front of op 41 (budget.ts).
                // Mollusk here has no ComputeBudget builtin, so two instructions with two records each and no new
                // signer stand in for them: at least as much sysvar work as the SDK's shape.
                let sink = Pubkey::new_from_array([0xD6; 32]);
                ensure_acc(&mut st, sink, acct(vec![], Pubkey::default()));
                let mut d = vec![2, 0, 0, 0]; d.extend(1u64.to_le_bytes());
                for _ in 0..2 { chain.push(Instruction::new_with_bytes(env0.system, &d, vec![AccountMeta::new(p0, true), AccountMeta::new(sink, false)])); }
            }
            for i in 0..nsig {
                let s = Pubkey::new_from_array(hash(&[b"d0-signer".as_slice(), &[i as u8]].concat()));
                ensure_acc(&mut st, s, Account { lamports: 1_000_000_000, ..acct(vec![], Pubkey::default()) });
                let sink = Pubkey::new_from_array([0xD5; 32]);
                ensure_acc(&mut st, sink, acct(vec![], Pubkey::default()));
                let mut d = vec![2, 0, 0, 0]; d.extend(1u64.to_le_bytes());
                chain.push(Instruction::new_with_bytes(env0.system, &d, vec![AccountMeta::new(s, true), AccountMeta::new(sink, false)]));
            }
            // One transaction (one message, so the instructions sysvar lists every instruction and signer).
            let prefix = m.process_transaction_instructions(&chain, &chain_accounts(&st, &chain), None);
            assert!(prefix.raw_result.is_ok(), "D0 prefix {lab}: {:?}", prefix.raw_result);
            let mut full = chain.clone(); full.push(prepared(&ix0));
            let r = m.process_transaction_instructions(&full, &chain_accounts(&st, &full), None);
            assert!(r.raw_result.is_ok(), "D0 shape {lab}: {:?}", r.raw_result);
            let cu = r.compute_units_consumed - prefix.compute_units_consumed;
            let d0 = rec("tx-shape", format!("\"shape\":\"{lab}\""), cu, &mut cases, &mut worst_d0);
            println!("D0 tx shape {lab} {name}: {d0}");
        }
        // 2f. The worst of each dimension at once: top-up (the costliest kind), the worst change note, the worst
        // tree index, the nullifier absent, and 15 other signers in front (16 distinct).
        // r29 L-2: and the same on tree 1 at its last leaf (seal branch, create_program_address check) with (fee-wallet
        // route) the wallet set but empty (Rent read, Float fallback).
        for tree1 in [false, true] {
            let (mut st, mut ix) = inject(&|d| { set_recipient(d, &p0); d[META_OFF + 3] = 1; d[META_OFF + 114..META_OFF + 150].copy_from_slice(&worst_note.1); }, Some(p0));
            st.iter_mut().find(|(k, _)| *k == env0.notetree).unwrap().1.data[4..8].copy_from_slice(&worst_index.to_le_bytes());
            if tree1 {
                let cap = pool_stmt::notetree::TREE_CAPACITY;
                let (t1, b1) = Pubkey::find_program_address(&[b"notetree-r4", &1u32.to_le_bytes()], &program());
                let mut acc = st.iter().find(|(k, _)| *k == env0.notetree).unwrap().1.clone();
                acc.data[4..8].copy_from_slice(&(cap - 1).to_le_bytes());
                acc.data[20..24].copy_from_slice(&1u32.to_le_bytes());
                acc.data[26] = b1;
                acc.data[27] = 1;
                st.push((t1, acc));
                st.iter_mut().find(|(k, _)| *k == env0.pool).unwrap().1.data[100..104].copy_from_slice(&1u32.to_le_bytes());
                ix.accounts[12].pubkey = t1;
                if fee_wallet_mode() { st.iter_mut().find(|(k, _)| *k == fee_wallet()).unwrap().1.lamports = 0; }
            }
            let sink = Pubkey::new_from_array([0xD5; 32]);
            ensure_acc(&mut st, sink, acct(vec![], Pubkey::default()));
            let mut chain = vec![];
            for i in 0..15usize {
                let s = Pubkey::new_from_array(hash(&[b"d0-signer".as_slice(), &[i as u8]].concat()));
                ensure_acc(&mut st, s, Account { lamports: 1_000_000_000, ..acct(vec![], Pubkey::default()) });
                let mut d = vec![2, 0, 0, 0]; d.extend(1u64.to_le_bytes());
                chain.push(Instruction::new_with_bytes(env0.system, &d, vec![AccountMeta::new(s, true), AccountMeta::new(sink, false)]));
            }
            let prefix = m.process_transaction_instructions(&chain, &chain_accounts(&st, &chain), None);
            assert!(prefix.raw_result.is_ok(), "D0 combined prefix: {:?}", prefix.raw_result);
            let mut full = chain.clone(); full.push(prepared(&ix));
            let r = m.process_transaction_instructions(&full, &chain_accounts(&st, &full), None);
            assert!(r.raw_result.is_ok(), "D0 combined: {:?}", r.raw_result);
            let cu = r.compute_units_consumed - prefix.compute_units_consumed;
            if tree1 {
                let d0 = rec("combined-tree1", format!("\"payout\":\"top-up-injected\",\"tree\":1,\"index\":{},\"seal\":true,\"signers\":16,\"wallet_under_rent\":{}", pool_stmt::notetree::TREE_CAPACITY - 1, fee_wallet_mode()), cu, &mut cases, &mut worst_d0);
                println!("D0 combined worst tree 1 (top-up, worst note, last leaf/seal, 16 signers{}) {name}: CU {cu} D0 {d0}", if fee_wallet_mode() { ", fee wallet under rent" } else { "" });
            } else {
                let d0 = rec("combined", format!("\"payout\":\"top-up-injected\",\"index\":{worst_index},\"signers\":16"), cu, &mut cases, &mut worst_d0);
                println!("D0 combined worst (top-up, worst note, index {worst_index}, 16 signers) {name}: {d0}");
            }
        }
    }
    let fx: Vec<String> = fixed.iter().map(|(s, t)| format!("\"{s}\":{t}")).collect();
    fs::write(out, format!("{{\"elf_sha256\":\"{elf_sha}\",\"program\":\"{}\",\"fixed_seed_tries\":{{{}}},\"max_d0\":{worst_d0},\"worst_cu\":{worst_cu},\"cases\":[\n{}\n]}}\n", program(), fx.join(","), cases.join(",\n"))).unwrap();
    println!("D0 MAX {worst_d0} (gate {max_d0}); worst measured op 41 {worst_cu}, spare {}", 1_400_000i64 - worst_cu as i64);
    // r29 L-2: the extra PDA tries the SDK/relayer may admit (MAX_LIFECYCLE_PDA_EXTRA_TRIES), keeping 10,000 CU under the
    // 1.4M limit at the worst D0 measured here: (1,390,000 - D0 max) / 1,500, rounded down.
    let supported = (1_390_000u64.saturating_sub(worst_d0)) / 1_500;
    println!("MAX_LIFECYCLE_PDA_EXTRA_TRIES supported {supported} (D0 max {worst_d0}; at 40 tries {} CU, margin {})", worst_d0 + 60_000, 1_400_000i64 - (worst_d0 + 60_000) as i64);
    assert!(supported >= 40, "MAX_LIFECYCLE_PDA_EXTRA_TRIES 40 no longer fits: supported {supported}");
    if worst_d0 > max_d0 { println!("D0 GATE FAIL"); std::process::exit(1); }
    println!("D0 GATE PASS");
}
/// V7 rollover property test (tree-rollover.md section 12 "Property / random", 7.8). `ops` random operations on the PROD
/// ELF over trees of capacity 16: op 53 deposit, op 55 append, op 65 open, op 56 refund, and op 41 of two real
/// finalized sessions (two nullifiers). Each op's outcome must be the one the model predicts (a refusal is the named
/// error, and a refused instruction changes nothing). After every op: lamports are conserved over all accounts; pool
/// lamports minus tracked never move; the fee sink never loses; Pool.active, note_count and every touched tree's
/// next/state/standby match the model; each tree's ring holds the root over all of its model leaves (every note
/// spendable from its own tree); a sealed tree never changes again (tree 0's pending counter aside); each nullifier
/// pays once, whichever tree is active. At the end: every deposit is appended exactly once, pending, or refunded.
/// Usage: pool-harness rollover-random <prod-elf> <part-a> <ops> <seed>
pub fn rollover_random(so: &str, part_a_dir: &str, ops: u64, seed: u64) {
    const CAP: u32 = 16;
    let elf = fs::read(so).unwrap();
    let mut m = mollusk(&elf, 262144, 4_000_000);
    crate::set_rent(&mut m);
    m.sysvars.clock.slot = 100;
    m.sysvars.clock.unix_timestamp = 1_700_000_000;
    let deps_raw = fs::read(format!("{part_a_dir}/deposits-aebcd.bin")).unwrap();
    let deps: Vec<[u8; 36]> = deps_raw.chunks_exact(36).map(|c| c.try_into().unwrap()).collect();
    let specs: [(u8, u64); 5] = [(0x11, 1_000_000_000), (0x15, 800_000_000), (0x12, 400_000_000), (0x13, 300_000_000), (0x14, 200_000_000)];
    let mut env = Env::new(&m, 2_000_000_000, 1_000_000_000_000_000, 1_000_000_000);
    let t0 = env.notetree;
    env.store.iter_mut().find(|(k, _)| *k == t0).unwrap().1.data[36..40].copy_from_slice(&CAP.to_le_bytes());
    let who0 = Pubkey::new_from_array([0xA1; 32]);
    for k in 0..5 { env.deposit(&m, who0, specs[k].1, &pre_and_leaf(specs[k].0, specs[k].1).0, &deps[k], "rr-dep"); }
    // Two real sessions finalized (op 40) on tree 0; their op 41 runs at random later, against whichever tree is active.
    let mut sess = vec![];
    for (i, name) in ["a-exit", "e-exit"].iter().enumerate() {
        let b = load_bundle(&format!("{part_a_dir}/{name}"));
        let s = SessionHandle::new(&mut env, Pubkey::new_from_array([0xC1 + i as u8; 32]), &b);
        s.run_phase1_to_cache(&m, &mut env, &b, "rr");
        s.run_queries(&m, &mut env, &b, 0..42, "rr");
        invoke_ok(&m, &mut env.store, &s.lc_ix(&b, 40, None, true), "rr-finalize");
        sess.push((s, b, false));
    }
    let (pool, config, system) = (env.pool, env.config, env.system);
    let sink = if fee_wallet_mode() { fee_wallet() } else { env.float };
    let tkey = |k: u32| if k == 0 { t0 } else { Pubkey::find_program_address(&[b"notetree-r4", &k.to_le_bytes()], &program()).0 };
    let rent_wallet = Pubkey::new_from_array([0xE7; 32]);
    ensure_acc(&mut env.store, rent_wallet, Account { lamports: 1_000_000_000_000, ..acct(vec![], Pubkey::default()) });
    let users: Vec<Pubkey> = (0..8u8).map(|i| Pubkey::new_from_array([0xB0 + i; 32])).collect();
    for u in &users { ensure_acc(&mut env.store, *u, Account { lamports: 1_000_000_000_000, ..acct(vec![], Pubkey::default()) }); }
    let mut store = env.store;
    // Model.
    struct T { leaves: Vec<[u8; 36]>, standby: bool, sealed: Option<Vec<u8>> }
    let mut trees = vec![T { leaves: deps[..5].to_vec(), standby: false, sealed: None }];
    let mut active = 0u32;
    let mut pending: Vec<([u8; 36], Pubkey, u64)> = vec![];
    let (mut made, mut refunded) = (0usize, 0usize);
    let mut placed: Vec<[u8; 36]> = vec![];
    let total = |s: &[(Pubkey, Account)]| s.iter().map(|(_, a)| a.lamports as u128).sum::<u128>();
    let pdat = |s: &[(Pubkey, Account)]| get_acc(s, &pool).data.clone();
    let lam0 = total(&store);
    let gap0 = get_acc(&store, &pool).lamports as i128 - rd_u64(&pdat(&store), 92) as i128;
    let count0 = rd_u64(&pdat(&store), 84) - 5;
    let mut rng = seed | 1;
    let mut next = || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
    let mut counts = [0u64; 10];
    let ring_has = |nt: &[u8], root: &[u8]| {
        let head = rd_u32(nt, 8) as usize;
        let n = (rd_u32(nt, 12) as usize).min(ROOT_RING_LEN);
        (0..n).any(|i| { let slot = (head + ROOT_RING_LEN - i) % ROOT_RING_LEN; &nt[RING_OFF + slot * 36..RING_OFF + (slot + 1) * 36] == root })
    };
    let root_of = |leaves: &[[u8; 36]]| { let mut t = NoteTree::new(); for l in leaves { t.append_bytes(l).unwrap(); } encode_digest(&t.root()) };
    // Run one instruction; Ok merges, an error is compared with the expected custom code and changes nothing.
    let step = |m: &Mollusk, store: &mut Vec<(Pubkey, Account)>, ix: &Instruction, want: Option<u32>, label: &str| -> bool {
        let ix = prepared(ix);
        let mut sub = subset(store, &ix);
        let r = m.process_instruction(&ix, &sub);
        match want {
            None => {
                assert!(r.raw_result.is_ok(), "RR {label}: expected Ok, got {:?}", r.raw_result);
                for (k, a) in &mut sub { if let Some(u) = r.get_account(k) { *a = u.clone(); } }
                merge(store, sub);
                true
            }
            Some(c) => { assert_eq!(format!("{:?}", r.raw_result), format!("Err(Custom({c}))"), "RR {label}"); false }
        }
    };
    for n in 0..ops {
        let pick = next() % 100;
        let at = trees[active as usize].leaves.len() as u32;
        let standby = trees[active as usize].standby;
        let last_blocked = at + 1 == CAP && !standby;
        let at_key = tkey(active);
        let sink_before = get_acc(&store, &sink).lamports;
        let mut appended: Option<[u8; 36]> = None;
        if pick < 30 {
            // op 53: a new note (unique amount), self-paid.
            let who = users[(next() % 8) as usize];
            let amount = 10_000_000 + n * 1_000;
            let (pre, cm) = pre_and_leaf((n % 251) as u8, amount);
            let (pend, seen) = (crate::notes::pending_pda(&cm), crate::notes::seen_pda(&cm));
            let mut d = vec![53]; d.extend(amount.to_le_bytes()); d.extend_from_slice(&pre); d.extend_from_slice(&cm);
            let ix = Instruction::new_with_bytes(program(), &d, vec![AccountMeta::new(who, true), AccountMeta::new(pool, false),
                AccountMeta::new(t0, false), AccountMeta::new_readonly(config, false), AccountMeta::new_readonly(system, false),
                AccountMeta::new(pend, false), AccountMeta::new(seen, false)]);
            let tr = rd_u64(&pdat(&store), 92);
            step(&m, &mut store, &ix, None, "op53");
            assert_eq!(rd_u64(&pdat(&store), 92), tr + amount, "RR op53 tracked");
            pending.push((cm, who, amount)); made += 1; counts[0] += 1;
        } else if pick < 65 && !pending.is_empty() {
            // op 55: a random pending into the active tree (trailing when active > 0).
            let i = (next() % pending.len() as u64) as usize;
            let (cm, who, _) = pending[i];
            let mut metas = vec![AccountMeta::new(crate::notes::pending_pda(&cm), false), AccountMeta::new(pool, false),
                AccountMeta::new(t0, false), AccountMeta::new(who, false), AccountMeta::new(sink, false), AccountMeta::new_readonly(config, false),
                AccountMeta::new(env.float, false)];
            if active > 0 { metas.push(AccountMeta::new(at_key, false)); }
            let ix = Instruction::new_with_bytes(program(), &[55], metas);
            if step(&m, &mut store, &ix, last_blocked.then_some(194), "op55") { pending.remove(i); appended = Some(cm); counts[1] += 1; } else { counts[2] += 1; }
        } else if pick < 75 {
            // op 65: open the next tree; allowed iff no standby and 5 * next >= 3 * cap.
            let ok = !standby && 5 * at >= 3 * CAP;
            let ix = Instruction::new_with_bytes(program(), &[65], vec![AccountMeta::new(rent_wallet, true), AccountMeta::new_readonly(pool, false),
                AccountMeta::new(at_key, false), AccountMeta::new(tkey(active + 1), false), AccountMeta::new_readonly(system, false)]);
            if step(&m, &mut store, &ix, (!ok).then_some(200), "op65") {
                trees[active as usize].standby = true;
                trees.push(T { leaves: vec![], standby: false, sealed: None });
                counts[3] += 1;
            } else { counts[4] += 1; }
        } else if pick < 85 && !pending.is_empty() {
            // op 56: refund a random pending; allowed iff the active tree is at its last slot with no standby.
            let i = (next() % pending.len() as u64) as usize;
            let (cm, who, amount) = pending[i];
            let mut metas = vec![AccountMeta::new(crate::notes::pending_pda(&cm), false), AccountMeta::new(pool, false),
                AccountMeta::new(t0, false), AccountMeta::new(who, true)];
            if active > 0 { metas.push(AccountMeta::new_readonly(at_key, false)); }
            let ix = Instruction::new_with_bytes(program(), &[56], metas);
            let tr = rd_u64(&pdat(&store), 92);
            if step(&m, &mut store, &ix, (!last_blocked).then_some(176), "op56") {
                assert_eq!(rd_u64(&pdat(&store), 92), tr - amount, "RR op56 tracked");
                pending.remove(i); refunded += 1; counts[5] += 1;
            } else { counts[6] += 1; }
        } else if pick >= 85 {
            // op 41 of one of the two sessions, its tree account set to the active tree.
            let j = (next() % 2) as usize;
            let (s, b, paid) = &sess[j];
            let mut ix = s.lc_ix(b, 41, None, true);
            ix.accounts[12].pubkey = at_key;
            let before: Vec<(Pubkey, Account)> = subset(&store, &prepared(&ix));
            if *paid {
                // A resend after payment: whatever the result, no money and no tree moves.
                let pix = prepared(&ix);
                let r = m.process_instruction(&pix, &before);
                for k in [pool, b.recipient, at_key, sink] {
                    if let Some(u) = r.get_account(&k) { if r.raw_result.is_ok() { let o = get_acc(&before, &k); assert!(u.lamports == o.lamports && u.data == o.data, "RR double pay {j} {k}"); } }
                }
                counts[9] += 1;
            } else {
                let rec0 = get_acc(&store, &b.recipient).lamports;
                if step(&m, &mut store, &ix, last_blocked.then_some(194), "op41") {
                    assert!(get_acc(&store, &b.recipient).lamports > rec0, "RR op41 paid nothing");
                    appended = Some(b.c_out);
                    sess[j].2 = true;
                    counts[7] += 1;
                } else { counts[8] += 1; }
            }
        }
        // Model the append and the seal.
        if let Some(cm) = appended {
            placed.push(cm);
            let t = &mut trees[active as usize];
            t.leaves.push(cm);
            if t.leaves.len() as u32 == CAP {
                t.sealed = Some(get_acc(&store, &at_key).data.clone());
                active += 1;
                assert!(trees.len() > active as usize, "RR sealed without a standby");
            }
            assert_eq!(&pdat(&store)[48..84], &cm[..], "RR last commitment");
        }
        // Invariants.
        assert_eq!(total(&store), lam0, "RR lamports not conserved at op {n}");
        let pd = pdat(&store);
        assert_eq!(get_acc(&store, &pool).lamports as i128 - rd_u64(&pd, 92) as i128, gap0, "RR pool lamports - tracked moved at op {n}");
        assert!(get_acc(&store, &sink).lamports >= sink_before, "RR fee sink lost lamports");
        assert_eq!(rd_u32(&pd, 100), active, "RR Pool.active");
        assert_eq!(rd_u64(&pd, 84), count0 + 5 + placed.len() as u64, "RR note_count");
        assert_eq!(rd_u32(&get_acc(&store, &t0).data, 16) as usize, pending.len(), "RR pending counter");
        let lo = active.saturating_sub(1) as usize;
        for k in lo..trees.len() {
            let d = &get_acc(&store, &tkey(k as u32)).data;
            let t = &trees[k];
            assert_eq!((rd_u32(d, 4), d[25], d[27], rd_u32(d, 20), rd_u32(d, 36)), (t.leaves.len() as u32, t.sealed.is_some() as u8, t.standby as u8, k as u32, CAP), "RR tree {k} header at op {n}");
            assert!(ring_has(d, &root_of(&t.leaves)), "RR tree {k} ring lacks the root over its leaves at op {n}");
        }
    }
    // End: every tree, sealed ones frozen; every deposit accounted for exactly once.
    for (k, t) in trees.iter().enumerate() {
        let d = &get_acc(&store, &tkey(k as u32)).data;
        assert!(ring_has(d, &root_of(&t.leaves)), "RR end tree {k} root");
        if let Some(snap) = &t.sealed {
            let (mut a, mut b) = (snap.clone(), d.clone());
            if k == 0 { a[16..20].fill(0); b[16..20].fill(0); }
            assert!(a == b, "RR sealed tree {k} changed");
            assert_eq!(t.leaves.len() as u32, CAP);
        }
    }
    let mut all: Vec<[u8; 36]> = trees.iter().flat_map(|t| t.leaves.iter().cloned()).collect();
    let n_all = all.len();
    all.sort(); all.dedup();
    assert_eq!(all.len(), n_all, "RR a leaf in two places");
    let paid = sess.iter().filter(|x| x.2).count();
    assert_eq!(placed.len(), made - pending.len() - refunded + paid, "RR a deposit lost or doubled");
    println!("ROLLOVER RANDOM PASS seed {seed} ops {ops}: trees {} (sealed {}), active {active}, appended {}, pending {}, refunded {refunded}, sessions paid {paid}; op53 {} op55 ok {} blocked {} op65 ok {} refused {} op56 ok {} refused {} op41 ok {} blocked {} resend {}",
        trees.len(), trees.iter().filter(|t| t.sealed.is_some()).count(), placed.len(), pending.len(),
        counts[0], counts[1], counts[2], counts[3], counts[4], counts[5], counts[6], counts[7], counts[8], counts[9]);
}

fn chain_accounts(store: &[(Pubkey, Account)], ixs: &[Instruction]) -> Vec<(Pubkey, Account)> {
    let mut v: Vec<(Pubkey, Account)> = vec![];
    for ix in ixs { for (k, a) in subset(store, ix) { if !v.iter().any(|(x, _)| *x == k) { v.push((k, a)); } } }
    v
}
