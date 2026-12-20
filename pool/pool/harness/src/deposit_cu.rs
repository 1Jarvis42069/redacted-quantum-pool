//! One init + one bound deposit. Prints the deposit's compute units.
use super::*;
use pool_stmt::notetree::commit_note_bytes;

pub fn run(so: &str) {
    let mut m = mollusk(&fs::read(so).unwrap(), 262144, 1_400_000);
    crate::set_rent(&mut m);
    let payer = Pubkey::new_from_array([0x61; 32]);
    let gov = Pubkey::new_from_array([0x77; 32]);
    let pool = Pubkey::find_program_address(&[b"pool-r4"], &program()).0;
    let notetree = Pubkey::find_program_address(&[b"notetree-r4"], &program()).0;
    let config = Pubkey::find_program_address(&[b"config-r4"], &program()).0;
    let float = Pubkey::find_program_address(&[b"float-r4"], &program()).0;
    let system_acc = mollusk_svm::program::keyed_account_for_system_program();
    let system = system_acc.0;
    let mut store = vec![
        (payer, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }),
        (config, Account { lamports: 1, ..Account::default() }),
        (float, Account { lamports: 1, ..Account::default() }),
        (pool, Account { lamports: 1, ..Account::default() }),
        (notetree, Account { lamports: 1, ..Account::default() }),
        system_acc,
    ];
    let mut d47 = vec![47];
    d47.extend(gov.as_ref());
    d47.extend(900_000_000u64.to_le_bytes());
    d47.extend(2_000_000_000u64.to_le_bytes());
    let ix47 = Instruction::new_with_bytes(
        program(),
        &d47,
        vec![
            AccountMeta::new(payer, true),
            AccountMeta::new(config, false),
            AccountMeta::new(float, false),
            AccountMeta::new_readonly(system, false),
            AccountMeta::new_readonly(program_data_pda(), false),
        ],
    );
    store.push((program_data_pda(), program_data_account(&payer)));
    let r47 = m.process_instruction(&ix47, &store);
    assert!(r47.raw_result.is_ok(), "init config {:?}", r47.raw_result);
    for (k, acc) in &mut store {
        if let Some(updated) = r47.get_account(k) {
            *acc = updated.clone();
        }
    }
    let mut d54 = vec![54];
    d54.extend(500_000_000u64.to_le_bytes());
    let ix54 = Instruction::new_with_bytes(
        program(),
        &d54,
        vec![
            AccountMeta::new(payer, true),
            AccountMeta::new(pool, false),
            AccountMeta::new(notetree, false),
            AccountMeta::new_readonly(system, false),
            AccountMeta::new_readonly(program_data_pda(), false),
        ],
    );
    let r54 = m.process_instruction(&ix54, &store);
    assert!(r54.raw_result.is_ok(), "init pool {:?}", r54.raw_result);
    for (k, acc) in &mut store {
        if let Some(updated) = r54.get_account(k) {
            *acc = updated.clone();
        }
    }
    let pre = [7u8; 36];
    let amount = 1_000_000_000u64;
    let leaf = commit_note_bytes(&pre, amount).unwrap();
    let pend = crate::notes::pending_pda(&leaf);
    let seen = crate::notes::seen_pda(&leaf);
    store.push((pend, Account { lamports: 1, ..Account::default() }));
    store.push((seen, Account { lamports: 1, ..Account::default() }));
    let mut d53 = vec![53];
    d53.extend(amount.to_le_bytes());
    d53.extend_from_slice(&pre);
    d53.extend_from_slice(&leaf);
    let ix53 = Instruction::new_with_bytes(
        program(),
        &d53,
        vec![
            AccountMeta::new(payer, true),
            AccountMeta::new(pool, false),
            AccountMeta::new(notetree, false),
            AccountMeta::new_readonly(config, false),
            AccountMeta::new_readonly(system, false),
            AccountMeta::new(pend, false),
            AccountMeta::new(seen, false),
        ],
    );
    let r = m.process_instruction(&ix53, &store);
    println!(
        "DEPOSIT_CU step=bind result={:?} cu={} limit=1400000 spare={}",
        r.raw_result,
        r.compute_units_consumed,
        1_400_000u64.saturating_sub(r.compute_units_consumed)
    );
    assert!(r.raw_result.is_ok(), "deposit bind {:?}", r.raw_result);
    assert!(r.compute_units_consumed + 40_000 < 1_400_000, "bind step margin");
    for (k, acc) in &mut store {
        if let Some(updated) = r.get_account(k) {
            *acc = updated.clone();
        }
    }
    let ix55 = Instruction::new_with_bytes(
        program(),
        &[55],
        vec![
            AccountMeta::new(pend, false),
            AccountMeta::new(pool, false),
            AccountMeta::new(notetree, false),
            AccountMeta::new(payer, false),
            // P3a: the self-paid append credits the escrowed fee to the float (V7 7.7: the fee sink, then Config).
            AccountMeta::new(float, false),
            AccountMeta::new_readonly(config, false),
            AccountMeta::new(float, false),
        ],
    );
    let r2 = m.process_instruction(&ix55, &store);
    println!(
        "DEPOSIT_CU step=append result={:?} cu={} limit=1400000 spare={}",
        r2.raw_result,
        r2.compute_units_consumed,
        1_400_000u64.saturating_sub(r2.compute_units_consumed)
    );
    assert!(r2.raw_result.is_ok(), "deposit append {:?}", r2.raw_result);
    assert!(r2.compute_units_consumed + 40_000 < 1_400_000, "append step margin");
}
