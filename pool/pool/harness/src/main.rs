//! Mollusk runner for the M0 verifier. Feature set: the vault's mainnet fixture (read only).
//! Usage: pool-harness mono <so> <proof.postcard> <public.bin> [heap_bytes] [tamper_offset]
use mollusk_svm::{program::loader_keys::LOADER_V3, Mollusk};
use solana_account::Account;
use solana_instruction::{AccountMeta, Instruction};
use solana_pubkey::Pubkey;
use std::{fs, str::FromStr};

mod concurrency;
mod deposit_cu;
mod lifecycle;
mod notes;
const FEATURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../redacted-quantum-vault/test-fixtures/mainnet-features/active.txt");
fn pk(s: &str) -> Pubkey { Pubkey::from_str(s).unwrap() }
pub fn program() -> Pubkey { Pubkey::new_from_array([0x9e; 32]) }

/// r16: Rent schedule from POOL_RENT="<lamports_per_byte>x<threshold>" (threshold 1 or 2). Default 6960x1, the
/// Mollusk 0.17 default every earlier gate ran. Live devnet/mainnet on 2026-12-09: 2575x1.
pub fn rent_schedule() -> (u64, u64) {
    let s = std::env::var("POOL_RENT").unwrap_or_else(|_| "6960x1".into());
    let (l, t) = s.split_once('x').expect("POOL_RENT=<lamports_per_byte>x<1|2>");
    let (l, t): (u64, u64) = (l.parse().unwrap(), t.parse().unwrap());
    assert!(l > 0 && (t == 1 || t == 2), "POOL_RENT threshold must be 1 or 2");
    (l, t)
}
/// Independent rent formula for rent-derived test constants: (128 + bytes) * lamports_per_byte * threshold.
pub fn rent_formula(bytes: u64) -> u64 { let (l, t) = rent_schedule(); (128 + bytes) * l * t }
pub fn set_rent(m: &mut Mollusk) {
    let (l, t) = rent_schedule();
    m.sysvars.rent.lamports_per_byte = l;
    #[allow(deprecated)]
    { m.sysvars.rent.exemption_threshold = (t as f64).to_le_bytes(); }
    assert_eq!(m.sysvars.rent.minimum_balance(33), rent_formula(33));
    println!("RENT SCHEDULE {l} x {t}.0: rent(0)={} rent(33)={}", m.sysvars.rent.minimum_balance(0), m.sysvars.rent.minimum_balance(33));
}

/// Instructions sysvar account. Mollusk synthesizes it when the instruction lists it and the store does not.
pub fn ix_sysvar() -> Pubkey {
    Pubkey::from_str("Sysvar1nstructions1111111111111111111111111").unwrap()
}

/// Counted instructions must list the instructions sysvar. Deposits do not.
pub fn attach_sysvar(ix: &mut Instruction) {
    let Some(op) = ix.data.first().copied() else { return };
    let counted = matches!(op, 20 | 21 | 22 | 23 | 24 | 25 | 30..=37 | 39 | 40 | 41 | 42 | 43 | 45 | 46);
    if !counted { return; }
    let id = ix_sysvar();
    if ix.accounts.iter().any(|m| m.pubkey == id) { return; }
    ix.accounts.push(AccountMeta::new_readonly(id, false));
}

/// Canonical ProgramData PDA for this program under the upgradeable loader.
pub fn program_data_pda() -> Pubkey {
    Pubkey::find_program_address(&[program().as_ref()], &mollusk_svm::program::loader_keys::LOADER_V3).0
}

/// 45-byte `UpgradeableLoaderState::ProgramData` header: disc u32 = 3, slot 0, Some(authority).
pub fn program_data_account(authority: &Pubkey) -> Account {
    let mut data = vec![0u8; 45];
    data[0..4].copy_from_slice(&3u32.to_le_bytes());
    data[12] = 1;
    data[13..45].copy_from_slice(authority.as_ref());
    Account {
        lamports: 10_000_000,
        data,
        owner: mollusk_svm::program::loader_keys::LOADER_V3,
        executable: false,
        rent_epoch: u64::MAX,
    }
}

pub fn mollusk(so: &[u8], heap: u32, cu_limit: u64) -> Mollusk {
    let mut fs_ = agave_feature_set::FeatureSet::default();
    let text = fs::read_to_string(FEATURES).unwrap();
    let mut n = 0;
    for l in text.lines().filter(|l| !l.starts_with('#') && !l.is_empty()) {
        let mut w = l.split_whitespace();
        let id = pk(w.next().unwrap());
        let slot: u64 = w.next().unwrap().parse().unwrap();
        fs_.activate(&id, slot);
        n += 1;
    }
    eprintln!("feature set: {n} mainnet features from fixture");
    let mut m = Mollusk::default();
    m.compute_budget.heap_size = heap;
    m.compute_budget.compute_unit_limit = cu_limit;
    m.feature_set = fs_.runtime_features();
    m.program_cache = mollusk_svm::program::ProgramCache::new(&m.feature_set, &m.compute_budget, std::env::var("SBF_TRACE_DIR").is_ok());
    m.add_program_with_loader_and_elf(&program(), &LOADER_V3, so);
    m
}

fn acct(data: Vec<u8>, owner: Pubkey) -> Account {
    Account { lamports: 1_000_000_000, data, owner, executable: false, rent_epoch: u64::MAX }
}

fn main() {
    solana_logger::setup_with_default("solana_runtime::message_processor=debug");
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "lifecycle"=>lifecycle::run(&a[2],&a[3],&a[4]),
        "concurrency"=>concurrency::run(&a[2],&a[3]),
        "d0-matrix"=>concurrency::d0_matrix(&a[2],&a[3],a[4].parse().unwrap(),a[5].parse().unwrap(),a[6].parse().unwrap(),&a[7]),
        "rollover-random"=>concurrency::rollover_random(&a[2],&a[3],a[4].parse().unwrap(),a[5].parse().unwrap()),
        "cu-envelope"=>concurrency::envelope(&a[2],&a[3],a[4].parse().unwrap(),&a[5]),
        "deposit-cu" => deposit_cu::run(&a[2]),
        "deposit-pres" => notes::print_pres(),
        "deposit-leaf" => {
            let seed = u8::from_str_radix(a[2].trim_start_matches("0x"), 16).unwrap();
            let amount: u64 = a[3].parse().unwrap();
            notes::print_leaf(seed, amount);
        }
        "notetree-replay" => {
            // Args: <hex_cm_0> <hex_cm_1> ... -> prints hex root of sequential NoteTree append
            let mut tree = pool_stmt::notetree::NoteTree::new();
            for h in &a[2..] {
                assert_eq!(h.len(), 72, "commitment must be 36 bytes (72 hex chars)");
                let mut cm = [0u8; 36];
                for i in 0..36 {
                    cm[i] = u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap();
                }
                tree.append_bytes(&cm).unwrap();
            }
            let root = pool_stmt::notetree::encode_digest(&tree.root());
            for b in &root {
                print!("{:02x}", b);
            }
            println!();
        }
        "notetree-cu" => {
            let so = fs::read(&a[2]).unwrap();
            let m = mollusk(&so, 262144, 1_400_000);
            let key = Pubkey::new_unique();
            let acc = acct(vec![0u8; 1024], program());
            let ix1 = Instruction::new_with_bytes(program(), &[4], vec![AccountMeta::new(key, false)]);
            let r1 = m.process_instruction(&ix1, &[(key, acc.clone())]);
            println!("notetree-cu permute_kb24 (1 perm): {:?} CU {}", r1.raw_result, r1.compute_units_consumed);
            let mut d5 = vec![5u8];
            d5.extend(0u32.to_le_bytes());
            d5.extend([1u8; 36]);
            let ix2 = Instruction::new_with_bytes(program(), &d5, vec![AccountMeta::new(key, false)]);
            let r2 = m.process_instruction(&ix2, &[(key, acc.clone())]);
            println!("notetree-cu frontier_append idx=0 (20 perms): {:?} CU {}", r2.raw_result, r2.compute_units_consumed);
            let mut d5b = vec![5u8];
            d5b.extend(0xFFFFFu32.to_le_bytes());
            d5b.extend([1u8; 36]);
            let ix3 = Instruction::new_with_bytes(program(), &d5b, vec![AccountMeta::new(key, false)]);
            let r3 = m.process_instruction(&ix3, &[(key, acc)]);
            println!("notetree-cu frontier_append idx=max (20 perms): {:?} CU {}", r3.raw_result, r3.compute_units_consumed);
        }
        // Production ELF (no `monolith` feature): lab ops 0, 1, 2, 3 are rejected
        // with the existing unknown-op error, InvalidInstructionData.
        "prod-rejects-monolith" => {
            let so = fs::read(&a[2]).unwrap();
            let m = mollusk(&so, 262144, 200_000);
            let key = Pubkey::new_unique();
            let acc = acct(vec![0u8; 16], program());
            for op in [0u8, 1, 2, 3] {
                let ix = Instruction::new_with_bytes(program(), &[op], vec![AccountMeta::new_readonly(key, false)]);
                let r = m.process_instruction(&ix, &[(key, acc.clone())]);
                let got = format!("{:?}", r.raw_result);
                println!("prod-rejects-monolith op {op}: {got} CU {}", r.compute_units_consumed);
                assert_eq!(got, "Err(InvalidInstructionData)", "op {op} should be rejected on a production ELF");
            }
        }
        "mono" => {
            let so = fs::read(&a[2]).unwrap();
            let proof = fs::read(&a[3]).unwrap();
            let pubv = fs::read(&a[4]).unwrap();
            let heap: u32 = a.get(5).map(|s| s.parse().unwrap()).unwrap_or(256 * 1024);
            let mut data = ((pubv.len() / 8) as u32).to_le_bytes().to_vec();
            data.extend_from_slice(&pubv);
            let off = data.len();
            data.extend_from_slice(&proof);
            if let Some(t) = a.get(6) { let t: usize = t.parse().unwrap(); data[off + t] ^= 0x01; eprintln!("tampered proof byte {t}"); }
            let m = mollusk(&so, heap, std::env::var("CU").map(|v| v.parse().unwrap()).unwrap_or(1_000_000_000));
            let key = Pubkey::new_unique();
            let scratch = Pubkey::new_unique();
            let op: u8 = std::env::var("OP").map(|v| v.parse().unwrap()).unwrap_or(0);
            let ix = Instruction::new_with_bytes(program(), &[op], vec![AccountMeta::new_readonly(key, false), AccountMeta::new(scratch, false)]);
            let r = m.process_instruction(&ix, &[(key, acct(data, program())), (scratch, acct(vec![0u8; 10 << 20], program()))]);
            println!("mono: result {:?}, CU {}, heap {heap}", r.raw_result, r.compute_units_consumed);
        }
        "setup" => {
            let so=fs::read(&a[2]).unwrap();let dir=&a[3];
            let m=mollusk(&so,262144,std::env::var("QUERY_CU").map(|s|s.parse().unwrap()).unwrap_or(1_400_000));
            let ik=Pubkey::new_unique();let sk=Pubkey::new_unique();let ok=Pubkey::new_unique();
            let input=acct(fs::read(format!("{dir}/setup-input.bin")).unwrap(),program());
            let mut state=acct(vec![0;16384],program());let mut output=acct(vec![0;12800],program());
            let mut total=0;
            for stage in 0..7 {
                let ix=Instruction::new_with_bytes(program(),&[30+stage],vec![AccountMeta::new_readonly(ik,false),AccountMeta::new(sk,false),AccountMeta::new(ok,false)]);
                let accounts=vec![(ik,input.clone()),(sk,state.clone()),(ok,output.clone())];
                let r=m.process_instruction(&ix,&accounts);
                println!("SETUP stage {stage}: {:?} CU {} heap 262144",r.raw_result,r.compute_units_consumed);
                assert!(r.raw_result.is_ok(),"setup stage {stage}");total+=r.compute_units_consumed;
                state=r.get_account(&sk).unwrap().clone();output=r.get_account(&ok).unwrap().clone();
                let retry=m.process_instruction(&ix,&[(ik,input.clone()),(sk,state.clone()),(ok,output.clone())]);
                assert!(retry.raw_result.is_ok(),"setup resend failed");
                assert_eq!(retry.get_account(&sk).unwrap().data,state.data,"setup resend changed progress");
                assert_eq!(retry.get_account(&ok).unwrap().data,output.data,"setup resend changed output");
                if stage==6 {
                    let mut wrong=accounts.clone();wrong[2].1.data.clear();
                    assert_eq!(format!("{:?}",m.process_instruction(&ix,&wrong).raw_result),"Err(InvalidAccountData)","setup output length guard missing");
                }
                if stage==0 {
                    let mut short=accounts.clone();short[1].1.data.clear();
                    assert_eq!(format!("{:?}",m.process_instruction(&ix,&short).raw_result),"Err(InvalidAccountData)","setup progress length guard missing");
                    let mut wrong=accounts.clone();wrong[1].1.owner=Pubkey::new_unique();
                    assert_eq!(format!("{:?}",m.process_instruction(&ix,&wrong).raw_result),"Err(InvalidAccountData)","setup access guard missing");
                    let mut readonly=ix.clone();readonly.accounts[2].is_writable=false;
                    assert_eq!(format!("{:?}",m.process_instruction(&readonly,&accounts).raw_result),"Err(InvalidAccountData)","setup access guard missing");
                }
            }
            assert_eq!(output.data,fs::read(format!("{dir}/stream-setup.bin")).unwrap(),"setup output differs from host");
            println!("SETUP SUMMARY 7 accepted, output identical to full host setup; total CU {total}");
        }
        "queries" | "cached" | "packed" => {
            let so=fs::read(&a[2]).unwrap(); let dir=&a[3];
            let mut state=vec![0u8;896]; state.extend(fs::read(format!("{dir}/stream-setup.bin")).unwrap());
            let m=mollusk(&so,262144,std::env::var("QUERY_CU").map(|s|s.parse().unwrap()).unwrap_or(1_400_000));
            let key=Pubkey::new_unique(); let buffer=Pubkey::new_unique();
            let cached=a[1]!="queries";let cache_key=Pubkey::new_unique();
            let mut cache_account=acct(vec![0;73736],program());
            let mut session=acct(state,program());
            let mut max=0; let mut total=0;
            for q in 0..28u8 {
                let payload=fs::read(format!("{dir}/query-{q:02}.bin")).unwrap();
                let ix=Instruction::new_with_bytes(program(),&[if a[1]=="packed" {22} else if cached {21} else {20},q],if cached {vec![AccountMeta::new(key,false),AccountMeta::new_readonly(buffer,false),AccountMeta::new(cache_key,false)]} else {vec![AccountMeta::new(key,false),AccountMeta::new_readonly(buffer,false)]});
                let accounts=vec![(key,session.clone()),(buffer,acct(payload.clone(),program())),(cache_key,cache_account.clone())];
                let r=m.process_instruction(&ix,&accounts);
                println!("QUERY {q} result {:?} CU {} query_buffer_bytes {} session_bytes {}",r.raw_result,r.compute_units_consumed,payload.len(),session.data.len());
                assert!(r.raw_result.is_ok(),"query {q}");
                max=max.max(r.compute_units_consumed); total+=r.compute_units_consumed;
                session=r.get_account(&key).unwrap().clone();
                if cached {cache_account=r.get_account(&cache_key).unwrap().clone();}
                let retry=m.process_instruction(&ix,&[(key,session.clone()),(buffer,acct(payload.clone(),program())),(cache_key,cache_account.clone())]);
                assert!(retry.raw_result.is_ok()); assert_eq!(session.data,retry.get_account(&key).unwrap().data);
                if cached {assert_eq!(cache_account.data,retry.get_account(&cache_key).unwrap().data);}
                println!("RESEND {q} CU {} unchanged true",retry.compute_units_consumed);
                let mut conflict=payload.clone(); conflict[50]^=1;
                let rejected=m.process_instruction(&ix,&[(key,session.clone()),(buffer,acct(conflict,program())),(cache_key,cache_account.clone())]);
                assert!(rejected.raw_result.is_err()); assert_eq!(session.data,rejected.get_account(&key).unwrap().data);
                if q==0 {
                    for off in [50,2000,payload.len()-20] {
                        let mut bad=payload.clone();bad[off]^=1;
                        let r=m.process_instruction(&ix,&[(key,accounts[0].1.clone()),(buffer,acct(bad,program())),(cache_key,accounts[2].1.clone())]);
                        println!("TAMPER offset {off} result {:?} CU {}",r.raw_result,r.compute_units_consumed);
                        assert!(r.raw_result.is_err());assert_eq!(accounts[0].1.data,r.get_account(&key).unwrap().data);
                        if cached {assert_eq!(accounts[2].1.data,r.get_account(&cache_key).unwrap().data);}
                    }
                    if cached {
                        let mut wrong=accounts.clone();wrong[2].1.owner=Pubkey::new_unique();
                        assert_eq!(format!("{:?}",m.process_instruction(&ix,&wrong).raw_result),"Err(Custom(20))","cache access guard missing");
                        let mut readonly_cache=ix.clone();readonly_cache.accounts[2].is_writable=false;
                        assert_eq!(format!("{:?}",m.process_instruction(&readonly_cache,&accounts).raw_result),"Err(Custom(20))","cache access guard missing");
                    }
                    let mut wrong_owner=accounts[0].1.clone();wrong_owner.owner=Pubkey::new_unique();
                    assert_eq!(format!("{:?}",m.process_instruction(&ix,&[(key,wrong_owner),(buffer,acct(payload.clone(),program())),(cache_key,accounts[2].1.clone())]).raw_result),"Err(InvalidAccountData)");
                    let mut readonly=ix.clone();readonly.accounts[0].is_writable=false;
                    assert_eq!(format!("{:?}",m.process_instruction(&readonly,&accounts).raw_result),"Err(InvalidAccountData)");
                    let mut bad_q=ix.clone();bad_q.data=vec![20,28];
                    assert_eq!(format!("{:?}",m.process_instruction(&bad_q,&accounts).raw_result),"Err(InvalidInstructionData)");
                    let mut short=accounts.clone();short[0].1.data.clear();
                    assert_eq!(format!("{:?}",m.process_instruction(&ix,&short).raw_result),"Err(InvalidAccountData)");
                }
            }
            println!("QUERY SUMMARY 28 passed, 28 resends unchanged, 28 conflicts rejected, 3 proof tampers rejected; max CU {max}, total CU {total}");
        }
        _ => panic!("mode"),
    }
}
