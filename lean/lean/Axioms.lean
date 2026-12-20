import LeanPool
open LeanPool
-- invariant
#print axioms reach_inv
#print axioms reach_star
-- (a)
#print axioms a_paid_nodup
#print axioms a_log_only_payout
#print axioms a_pool_debit
-- (b)
#print axioms b_conservation
#print axioms b_pool_ledger
#print axioms b_flow_ops
-- (c)
#print axioms c_payout_pinned
#print axioms c_ring_is_history
-- (d)
#print axioms d_float_covers_reserve
#print axioms d_gov_keeps_reserve
#print axioms d_migrate_only_idle
-- (e)
#print axioms e_float_debit
#print axioms e_contrib_debit
-- (f)
#print axioms f_deposit_bind
#print axioms f_deposit_once
#print axioms f_append_bound
#print axioms f_leaf_sources
-- (g) fee rule
#print axioms g_exit_split
#print axioms g_exit_cost_ok
#print axioms a2_relayed_recipient_rent
#print axioms g_contrib_bounded
#print axioms g_dep_append_split
#print axioms g_dep_cancel_split
#print axioms kDep_le_ceiling
-- G fixes
#print axioms g1_reclaim_guard
#print axioms g2_close_bound
#print axioms g3_counters
#print axioms g3_donate_inert
#print axioms g3_reclaim_fires
#print axioms g4_withdraw_timelocked
#print axioms g6_payout_no_pda
#print axioms g7_surplus_swept
-- move slot
#print axioms move_schedule_needs_free
#print axioms move_never_overwritten
-- fixes at 8a96b14
#print axioms g8_close_fires
#print axioms g8_donation_left_in_place
#print axioms g8_release_list
#print axioms g8_release_all
#print axioms g8_no_lock
#print axioms g9_reclaim_stake_back
#print axioms g9_close_stake_back
#print axioms g9_unpaid_forfeits
#print axioms g9_reused_digest_reclaim
#print axioms g9_reused_digest_close
#print axioms g9_paid_gets_stake
#print axioms g9_tombstone_kept
#print axioms kDep_exact
#print axioms g10_each_unit_paid
#print axioms g10_append_k_exact
#print axioms g10_cancel_k_exact
#print axioms g12_exit_sig_bounds
#print axioms g12_relayer_net
-- fixes at 8a99bc2 and 64aefd4 (G14 at birth, G16, G17)
#print axioms sess_step
#print axioms sess_persist
#print axioms g17_birth_sets_late
#print axioms g17_declared_fixed
#print axioms g17_attach_declared
#print axioms g17_attach_refuses_other_nf
#print axioms g17_bound_is_declared
#print axioms g14_late_forfeits
#print axioms g14_late_removal
#print axioms g14_born_late_no_stake
#print axioms g17_owner_reclaim
#print axioms g17_owner_close
#print axioms g17_attach_ignores_tombstones
#print axioms g17_owner_attach_then_reclaim
#print axioms g17_removal_returns_stake
#print axioms g17_paid_during_setup
#print axioms g14_attach_first_keeps_stake
-- fixes at 9e5f26c (G18, G19)
#print axioms g18_unattached_forfeits
#print axioms g18_unattached_removal
#print axioms g18_never_attached_no_stake
#print axioms g19_outcome_fixed
#print axioms g19_no_wrong_hash_forfeit
#print axioms g16_resend_ok
#print axioms g16_resend_after_donation
#print axioms g16_program_owned_refused
#print axioms g16_program_owned_unreachable
-- open / by design / new findings
#print axioms g11_g13_overpay_bound
#print axioms g11_g13_rust_cap
#print axioms design_exit_k_clipped
#print axioms g18_birth_any_nullifier
#print axioms g20_attached_hold_free
#print axioms g21_unattached_hold
#print axioms g21_rust_timeout
-- refuse-at-birth alternative
#print axioms alt_reach
#print axioms born_sets_late
#print axioms alt_never_late
#print axioms alt_of_no_birth
#print axioms no_birth_of_removal
#print axioms alt_g17_owner_attach_then_reclaim
#print axioms alt_fresh_birth
-- non-vacuity
#print axioms init0_ok
#print axioms deposit_fires
#print axioms relay_deposit_fires
-- freeze-r2 fee rule
#print axioms exit_split
#print axioms g_exit_payable
-- economics: the relayer's stake (Economics.lean)
#print axioms e_reclaim_fate
#print axioms e_close_fate
#print axioms e_stake_fate
#print axioms e_forfeit_iff
#print axioms e_f1_unpaid_attached
#print axioms e_recorded_back
#print axioms e_unrecorded_forfeits
#print axioms e_recorded_step
#print axioms e_recorded_forever
#print axioms d3_birth_not_late
#print axioms e_unfinished_forfeits
#print axioms e_record_fires
#print axioms e_recorded_removed_back
#print axioms e_owned_finalize_fires
#print axioms e_toggle_closed
#print axioms e_honest_payout_fires
-- V7 B2 entry-only pause (Pause.lean, Economics.lean)
#print axioms v7_pause_inert
#print axioms v7_paused_only_by_setPause
#print axioms v7_paused_no_entry
#print axioms v7_pause_record_inert
#print axioms pause_ok
#print axioms v7_bit_only_paused_payout
#print axioms v7_refused_no_payout
#print axioms e_pause_back_only
#print axioms e_pause_back_is_bit
#print axioms e_pause_back
#print axioms e_pause_removed_back
#print axioms e_pause_not_late
#print axioms e_pause_step
#print axioms e_pause_forever
#print axioms e_pause_closed
-- V7 rollover (c0551f4) and fee destination (5e178b9)
#print axioms reach_treeOrd
#print axioms t_sealed_step
#print axioms t_ring_sealed
#print axioms t_cap
#print axioms t_append_blocked
#print axioms t_last_slot_append_noop
#print axioms t_last_slot_payout_inert
#print axioms t_order_new
#print axioms t_ids_prefix
#print axioms t_order_active
#print axioms t_frozen
#print axioms t_final_root
#print axioms t_fee_float_matches_contrib
#print axioms t_fee_only_gov
#print axioms t_tombstone_kept
#print axioms t_nf_once_across_trees
#print axioms t_refund_needs_last_slot
#print axioms t_refund_blocks_append
#print axioms t_open_enabled
#print axioms t_small_cap_stuck
#print axioms fee_dest_key
#print axioms t_fee_dest_never_pda
#print axioms t_fee_dest_not_float
#print axioms step_leaves
#print axioms t_sealed_iff_full
#print axioms t_note_count
#print axioms t_deposit_fate
#print axioms t_nobody_stuck
#print axioms t_append_only_active
#print axioms t_open_payer_only
#print axioms t_tree_persists
#print axioms t_open_once
#print axioms t_spend_from_sealed
#print axioms t_setfee_inert
#print axioms feeSink_ok
#print axioms feeSink_wallet
#print axioms t_fee_credit_plain
#print axioms t_fee_never_blocks
#print axioms t_append_never_blocked_by_wallet
#print axioms t_fee_sink_unique
