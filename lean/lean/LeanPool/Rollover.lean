import LeanPool.Economics
/-!
# V7 tree rollover (c0551f4) and fee destination (5e178b9), at c9128a8

The pool keeps note trees `0, 1, 2, …` (`State.trees`), one of them active (`State.active`). Op 55 and op 41
append into the active tree only (`canPush`), seal it at its capacity and move `active` forward by one;
op 65 opens tree `active + 1` from 60% fill; op 43 checks the session's root against the ring of the note's own
tree (any valid tree, :1914/:1954), and op 40 takes any valid tree account with no root check (the root was
pinned at op 43, :2317-2324); op 56 refunds only
when the active tree is at its last slot with no standby. Op 66 (governance) sets the fee wallet; op 55 and
op 41 send the deposit/payout fee to that wallet or to the Float (`feeSink`: both fall back to the Float when the
wallet is no longer a plain System account or would stay under rent, c9128a8); op 66 accepts only an on-curve,
plain wallet, never a PDA.

Results:
* T-RING  `t_sealed_step`, `t_ring_sealed`: a sealed tree, its root ring included, never changes again.
* T-CAP   `t_cap`, `t_append_blocked`, `t_last_slot_append_noop`, `t_last_slot_payout_inert`.
* T-ORDER `t_order_new`, `t_ids_prefix`, `t_order_active`.
* T-FROZEN `t_frozen`, `t_final_root`.
* T-FEE   `t_fee_float_matches_contrib`, `t_fee_only_gov`, `t_fee_dest_never_pda`, `t_fee_dest_not_float` (lamport conservation with the fee wallet is
  `b_conservation`, which covers every step and any account list).
* Nullifiers across trees: `t_tombstone_kept`, `t_nf_once_across_trees`.
* Op 56: `t_refund_needs_last_slot`, `t_refund_blocks_append`. Liveness: `t_open_enabled`, `t_small_cap_stuck`.
* r29 reviewer (F-2, F-3, theorems 2-8): `t_sealed_iff_full` (sealed ⇔ len = cap, 0 < capacity), `t_note_count`,
  `t_deposit_fate`, `t_nobody_stuck` (over `Reach`, payer funding), `t_append_only_active`, `t_open_payer_only`,
  `t_tree_persists`/`t_open_once`, `t_spend_from_sealed`, `t_setfee_inert`.
* r29 F-1 / pool L-3 (c9128a8): the sink is a function of state, `feeSink` (Model); `fee_dest_key` now concludes
  only `P.onCurve` (static); `t_fee_credit_plain`, `t_fee_never_blocks`, `t_append_never_blocked_by_wallet`,
  `t_fee_sink_unique`.
-/
namespace LeanPool

variable {P : Params}

@[simp] theorem push_cap (t : Tree) (l : Leaf) : (t.push P l).cap = t.cap := rfl
@[simp] theorem push_standby (t : Tree) (l : Leaf) : (t.push P l).standby = t.standby := rfl
@[simp] theorem push_leaves (t : Tree) (l : Leaf) : (t.push P l).leaves = l :: t.leaves := rfl
@[simp] theorem push_sealed (t : Tree) (l : Leaf) :
    (t.push P l).sealed = decide (t.leaves.length + 1 = t.cap) := rfl

/-- Every step changes the tree map and `active` in one of three ways: not at all; one append into the active
tree (ops 55 and 41); or op 65 opening tree `active + 1`. -/
theorem step_trees (h : Step P s op s') :
    (s'.trees = s.trees ∧ s'.active = s.active) ∨
    (∃ t l, s.trees s.active = some t ∧ canPush t ∧ s'.trees = upd s.trees s.active (some (t.push P l)) ∧
       s'.active = nextActive s.active t ∧ (op = .append ∨ op = .payout)) ∨
    (∃ t, s.trees s.active = some t ∧ t.sealed = false ∧ mayOpen t ∧ s.trees (s.active + 1) = none ∧
       s'.trees = upd (upd s.trees (s.active + 1) (some (freshTree P t.cap))) s.active
         (some { t with standby := true }) ∧
       s'.active = s.active ∧ op = .openTree) := by
  cases h with
  | append leaf _ _ _ _ _ t ht => exact Or.inr (Or.inl ⟨t, leaf, ht.1, ht.2, rfl, rfl, Or.inl rfl⟩)
  | appendRelay leaf _ _ _ _ _ _ _ _ _ t ht => exact Or.inr (Or.inl ⟨t, leaf, ht.1, ht.2, rfl, rfl, Or.inl rfl⟩)
  | payoutExit _ _ st _ _ _ _ _ _ _ _ _ _ _ t ht =>
      exact Or.inr (Or.inl ⟨t, st.cOut, ht.1, ht.2, rfl, rfl, Or.inr rfl⟩)
  | payoutTopup _ _ st _ _ _ _ _ _ _ _ _ t ht =>
      exact Or.inr (Or.inl ⟨t, st.cOut, ht.1, ht.2, rfl, rfl, Or.inr rfl⟩)
  | openTree _ t _ ht hns hmay hnew => exact Or.inr (Or.inr ⟨t, ht, hns, hmay, hnew, rfl, rfl, rfl⟩)
  | _ => exact Or.inl ⟨rfl, rfl⟩

/-! ## T-RING: a sealed tree never changes -/

/-- One step leaves a sealed tree exactly as it was (leaves, root ring, flags, capacity). -/
theorem t_sealed_step (h : Step P s op s') (hk : s.trees k = some t) (hsl : t.sealed = true) :
    s'.trees k = some t := by
  rcases step_trees h with ⟨e, -⟩ | ⟨t0, l, h0, hc, e, -, -⟩ | ⟨t0, h0, hns, -, hnew, e, -, -⟩
  · rw [e]; exact hk
  · have hne : k ≠ s.active := by
      rintro rfl; rw [h0] at hk; cases hk; obtain ⟨h1, -, -⟩ := hc; rw [h1] at hsl; cases hsl
    rw [e, upd_other _ _ _ _ hne]; exact hk
  · have h1 : k ≠ s.active := by rintro rfl; rw [h0] at hk; cases hk; rw [hns] at hsl; cases hsl
    have h2 : k ≠ s.active + 1 := by rintro rfl; rw [hnew] at hk; cases hk
    rw [e, upd_other _ _ _ _ h1, upd_other _ _ _ _ h2]; exact hk

/-- T-RING: after any number of steps a sealed tree is the same tree, so its root ring never changes. -/
theorem t_ring_sealed (hs : Star P s s') (hk : s.trees k = some t) (hsl : t.sealed = true) :
    s'.trees k = some t := by
  induction hs with
  | refl => exact hk
  | step _ _ _ _ h _ ih => exact ih (t_sealed_step h hk hsl)

/-! ## The tree-order invariant -/

/-- The shape of the tree map: trees below `active` exist and are sealed; the active tree exists and is open;
its standby flag says exactly whether tree `active + 1` exists, which is then empty, open and without standby;
nothing above `active + 1` exists; every tree has the pool's capacity and at most that many leaves. -/
structure TreeOrd (P : Params) (tr : Nat → Option Tree) (a : Nat) : Prop where
  act   : ∃ t, tr a = some t ∧ t.sealed = false
  below : ∀ k, k < a → ∃ t, tr k = some t ∧ t.sealed = true
  above : ∀ k, a + 1 < k → tr k = none
  next  : ∀ t, tr (a + 1) = some t → t.leaves = [] ∧ t.sealed = false ∧ t.standby = false
  stby  : ∀ t, tr a = some t → (t.standby = true ↔ (tr (a + 1)).isSome = true)
  cap   : ∀ k t, tr k = some t → t.cap = P.capacity ∧ t.leaves.length ≤ t.cap

theorem treeOrd_init (h : Init P s) : TreeOrd P s.trees s.active := by
  rw [h.active]
  have h1 : s.trees 1 = none := h.trees 1 (by decide)
  refine ⟨⟨_, h.tree0, rfl⟩, fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => h.trees k (by omega),
    fun t ht => (by rw [h1] at ht; cases ht), fun t ht => ?_, fun k t ht => ?_⟩
  · rw [h.tree0] at ht; cases ht; simp [h1, freshTree]
  · by_cases k0 : k = 0
    · subst k0; rw [h.tree0] at ht; cases ht; simp [freshTree]
    · rw [h.trees k k0] at ht; cases ht

theorem treeOrd_step (hT : TreeOrd P s.trees s.active) (h : Step P s op s') : TreeOrd P s'.trees s'.active := by
  rcases step_trees h with ⟨e, ea⟩ | ⟨t, l, h0, hc, e, ea, -⟩ | ⟨t, h0, hns, hmay, hnew, e, ea, -⟩
  · rw [e, ea]; exact hT
  · obtain ⟨hns, hlt, hlast⟩ := hc
    have capk : ∀ k t2, upd s.trees s.active (some (t.push P l)) k = some t2 →
        t2.cap = P.capacity ∧ t2.leaves.length ≤ t2.cap := by
      intro k t2 h2
      by_cases hk : k = s.active
      · subst hk; rw [upd_same] at h2; cases h2
        have := hT.cap _ t h0; simp; omega
      · rw [upd_other _ _ _ _ hk] at h2; exact hT.cap k t2 h2
    rw [e, ea]
    by_cases hf : t.leaves.length + 1 = t.cap
    · have ha : nextActive s.active t = s.active + 1 := by simp [nextActive, hf]
      rw [ha]
      obtain ⟨t', ht'⟩ : ∃ t', s.trees (s.active + 1) = some t' := by
        have := (hT.stby t h0).1 (hlast hf)
        cases e2 : s.trees (s.active + 1) with
        | none => rw [e2] at this; cases this
        | some t' => exact ⟨t', rfl⟩
      have hn := hT.next t' ht'
      have n1 : s.active + 1 ≠ s.active := by omega
      have n2 : s.active + 1 + 1 ≠ s.active := by omega
      have a2 : s.trees (s.active + 1 + 1) = none := hT.above _ (by omega)
      refine ⟨⟨t', by rw [upd_other _ _ _ _ n1]; exact ht', hn.2.1⟩, fun k hk => ?_, fun k hk => ?_,
        fun t2 h2 => ?_, fun t2 h2 => ?_, capk⟩
      · by_cases hka : k = s.active
        · subst hka; exact ⟨_, upd_same _ _ _, by simp [hf]⟩
        · rw [upd_other _ _ _ _ hka]; exact hT.below k (by omega)
      · rw [upd_other _ _ _ _ (by omega)]; exact hT.above k (by omega)
      · rw [upd_other _ _ _ _ n2, a2] at h2; cases h2
      · rw [upd_other _ _ _ _ n1, ht'] at h2; cases h2
        rw [upd_other _ _ _ _ n2, a2]; simp [hn.2.2]
    · have ha : nextActive s.active t = s.active := by simp [nextActive, hf]
      rw [ha]
      have n1 : s.active + 1 ≠ s.active := by omega
      refine ⟨⟨_, upd_same _ _ _, by simp [hf]⟩, fun k hk => ?_, fun k hk => ?_, fun t2 h2 => ?_,
        fun t2 h2 => ?_, capk⟩
      · rw [upd_other _ _ _ _ (by omega)]; exact hT.below k hk
      · rw [upd_other _ _ _ _ (by omega)]; exact hT.above k hk
      · rw [upd_other _ _ _ _ n1] at h2; exact hT.next t2 h2
      · rw [upd_same] at h2; cases h2; rw [upd_other _ _ _ _ n1]; simpa using hT.stby t h0
  · rw [e, ea]
    have n1 : s.active + 1 ≠ s.active := by omega
    have hc0 := hT.cap _ t h0
    refine ⟨⟨_, upd_same _ _ _, hns⟩, fun k hk => ?_, fun k hk => ?_, fun t2 h2 => ?_, fun t2 h2 => ?_,
      fun k t2 h2 => ?_⟩
    · rw [upd_other _ _ _ _ (by omega), upd_other _ _ _ _ (by omega)]; exact hT.below k hk
    · rw [upd_other _ _ _ _ (by omega), upd_other _ _ _ _ (by omega)]; exact hT.above k hk
    · rw [upd_other _ _ _ _ n1, upd_same] at h2; cases h2; exact ⟨rfl, rfl, rfl⟩
    · rw [upd_same] at h2; cases h2; rw [upd_other _ _ _ _ n1, upd_same]; simp
    · by_cases hk : k = s.active
      · subst hk; rw [upd_same] at h2; cases h2; exact hc0
      · rw [upd_other _ _ _ _ hk] at h2
        by_cases hk1 : k = s.active + 1
        · subst hk1; rw [upd_same] at h2; cases h2; simp [freshTree, hc0.1]
        · rw [upd_other _ _ _ _ hk1] at h2; exact hT.cap k t2 h2

theorem reach_treeOrd (h : Reach P s) : TreeOrd P s.trees s.active := by
  induction h with
  | init s hs => exact treeOrd_init hs
  | step s s' op _ hst ih => exact treeOrd_step ih hst

/-! ## T-CAP: no tree holds more than its capacity; the last slot without a standby changes nothing -/

theorem t_cap (h : Reach P s) (hk : s.trees k = some t) :
    t.leaves.length ≤ P.capacity ∧ t.cap = P.capacity := by
  have := (reach_treeOrd h).cap k t hk; omega

/-- When the active tree cannot take a leaf (sealed, full, or at its last slot with no standby:
`G_NOT_ACTIVE_TREE`/`G_TREE_FULL`/`G_NEXT_TREE_MISSING`), op 55 changes nothing. -/
theorem t_append_blocked (ht : s.trees s.active = some t) (hno : ¬ canPush t) (h : Step P s .append s') :
    s' = s := by
  cases h with
  | append _ _ _ _ _ _ t0 ht0 => obtain ⟨e, hc⟩ := ht0; rw [e] at ht; cases ht; exact absurd hc hno
  | appendRelay _ _ _ _ _ _ _ _ _ _ t0 ht0 => obtain ⟨e, hc⟩ := ht0; rw [e] at ht; cases ht; exact absurd hc hno
  | idle => rfl

theorem last_slot_no_push (hl : t.leaves.length + 1 = t.cap) (hsb : t.standby = false) : ¬ canPush t := by
  intro hc; obtain ⟨-, -, h3⟩ := hc; rw [h3 hl] at hsb; cases hsb

/-- T-CAP, `NEXT_TREE_MISSING` (194): an append at the last slot while no standby tree exists changes nothing. -/
theorem t_last_slot_append_noop (ht : s.trees s.active = some t) (hl : t.leaves.length + 1 = t.cap)
    (hsb : t.standby = false) (h : Step P s .append s') : s' = s :=
  t_append_blocked ht (last_slot_no_push hl hsb) h

/-- The same guard on op 41: when the active tree cannot take the change leaf, a payout moves no lamports,
appends nothing, writes no tombstone and leaves `tracked` alone (only the record-only branches remain,
which change a session bit). -/
theorem t_last_slot_payout_inert (ht : s.trees s.active = some t) (hno : ¬ canPush t)
    (h : Step P s .payout s') :
    s'.bal = s.bal ∧ s'.trees = s.trees ∧ s'.active = s.active ∧ s'.leaves = s.leaves ∧
      s'.nullifiers = s.nullifiers ∧ s'.tracked = s.tracked ∧ s'.paidLog = s.paidLog := by
  cases h with
  | payoutExit _ _ _ _ _ _ _ _ _ _ _ _ _ _ t0 ht0 =>
      obtain ⟨e, hc⟩ := ht0; rw [e] at ht; cases ht; exact absurd hc hno
  | payoutTopup _ _ _ _ _ _ _ _ _ _ _ _ t0 ht0 =>
      obtain ⟨e, hc⟩ := ht0; rw [e] at ht; cases ht; exact absurd hc hno
  | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## T-ORDER: ids open in order, `active` moves forward by one at a seal -/

/-- A tree id that did not exist appears only through op 65, and it is `active + 1`, empty. -/
theorem t_order_new (h : Step P s op s') (hn : s.trees k = none) (hs : (s'.trees k).isSome = true) :
    op = .openTree ∧ k = s.active + 1 ∧ ∃ t', s'.trees k = some t' ∧ t'.leaves = [] := by
  rcases step_trees h with ⟨e, -⟩ | ⟨t0, l, h0, -, e, -, -⟩ | ⟨t0, h0, -, -, -, e, -, hop⟩
  · rw [e, hn] at hs; cases hs
  · have hne : k ≠ s.active := by rintro rfl; rw [h0] at hn; cases hn
    rw [e, upd_other _ _ _ _ hne, hn] at hs; cases hs
  · have hne : k ≠ s.active := by rintro rfl; rw [h0] at hn; cases hn
    by_cases hk : k = s.active + 1
    · subst hk; exact ⟨hop, rfl, _, by rw [e, upd_other _ _ _ _ hne, upd_same], rfl⟩
    · rw [e, upd_other _ _ _ _ hne, upd_other _ _ _ _ hk, hn] at hs; cases hs

/-- The existing ids are always an initial segment `0 … n`. -/
theorem t_ids_prefix (h : Reach P s) (hk : (s.trees k).isSome = true) (hjk : j ≤ k) :
    (s.trees j).isSome = true := by
  have hT := reach_treeOrd h
  by_cases hka : s.active + 1 < k
  · rw [hT.above k hka] at hk; cases hk
  · by_cases hja : j < s.active
    · obtain ⟨t, e, -⟩ := hT.below j hja; simp [e]
    · by_cases hje : j = s.active
      · subst hje; obtain ⟨t, e, -⟩ := hT.act; simp [e]
      · have : j = k := by omega
        subst this; exact hk

/-- `active` stays, or moves to `active + 1` at an op 55 / op 41 append that fills and seals the old tree. -/
theorem t_order_active (h : Step P s op s') :
    s'.active = s.active ∨
      (s'.active = s.active + 1 ∧ (op = .append ∨ op = .payout) ∧
        ∃ t, s'.trees s.active = some t ∧ t.sealed = true ∧ t.leaves.length = t.cap) := by
  rcases step_trees h with ⟨-, ea⟩ | ⟨t, l, -, -, e, ea, hop⟩ | ⟨-, -, -, -, -, -, ea, -⟩
  · exact Or.inl ea
  · by_cases hf : t.leaves.length + 1 = t.cap
    · exact Or.inr ⟨by rw [ea]; simp [nextActive, hf], hop, _, by rw [e, upd_same], by simp [hf], by simp [hf]⟩
    · exact Or.inl (by rw [ea]; simp [nextActive, hf])
  · exact Or.inl ea

/-! ## T-FROZEN: notes in a sealed tree stay spendable -/

/-- A root in a sealed tree's ring stays in that tree's ring forever, so the op 40 / op 43 root check
(`∃ t, trees k = some t ∧ root ∈ t.ring`, `Step.openSession`'s `hring`) keeps passing for it. -/
theorem t_frozen (hs : Star P s s') (hk : s.trees k = some t) (hsl : t.sealed = true) (hr : root ∈ t.ring) :
    ∃ t', s'.trees k = some t' ∧ root ∈ t'.ring :=
  ⟨t, t_ring_sealed hs hk hsl, hr⟩

/-- Every tree's ring holds the root of all its leaves (the final root, for a sealed tree). -/
theorem t_final_root (hP : 0 < P.ringLen) (h : Reach P s) (hk : s.trees k = some t) :
    P.rootOf t.leaves ∈ t.ring := by
  rw [(c_ring_is_history hP h hk).1]
  obtain ⟨n, hn⟩ : ∃ n, P.ringLen = n + 1 := ⟨P.ringLen - 1, by omega⟩
  rw [hn]; generalize t.leaves = ls; cases ls <;> simp [history]

/-! ## T-FEE -/

/-- Ops 55 and 41: the Float gains exactly what the contribution counter gains. A fee sent to the fee wallet
moves neither; a fee sent to the Float (no fee wallet, or the under-rent fallback both ops have since a181cd7)
moves both by the fee. -/
theorem t_fee_float_matches_contrib (h : Step P s op s') (hop : op = .append ∨ op = .payout) :
    s'.bal .float = s.bal .float + ((s'.contrib - s.contrib : Nat) : Int) ∧ s.contrib ≤ s'.contrib := by
  rcases hop with rfl | rfl
  · cases h with
    | append _ _ _ _ _ _ _ _ sink hsink =>
        rcases feeOk41_cases hsink with rfl | ⟨w, _, rfl⟩ <;> simp [feeC]
    | appendRelay _ _ _ _ _ _ _ _ _ _ _ _ sink hsink =>
        rcases feeOk41_cases hsink with rfl | ⟨w, _, rfl⟩ <;> simp [feeC]
    | idle => simp
  · cases h with
    | payoutExit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sink hsink =>
        rcases feeOk41_cases hsink with rfl | ⟨w, _, rfl⟩ <;> simp [feeC]
    | payoutTopup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sink hsink =>
        rcases feeOk41_cases hsink with rfl | ⟨w, _, rfl⟩ <;> simp [feeC]
    | _ => simp

/-- Only op 66, a governance op, changes the fee wallet, and only to an on-curve address that is a plain System
account at that moment (`fee_wallet_ok`). -/
theorem t_fee_only_gov (h : Step P s op s') (hne : s'.feeDest ≠ s.feeDest) :
    op = .setFeeDest ∧ isGov op = true ∧ ∀ w, s'.feeDest = some w → P.onCurve w ∧ s.plain w = true := by
  cases h with
  | setFeeDest _ _ _ hok => exact ⟨rfl, rfl, hok⟩
  | _ => exact absurd rfl hne

/-- F-1 restated: in every reachable state the fee wallet, when set, is on the curve. Only this static half is
an invariant; whether it is still a plain System account is account state (`plain`), which its key holder can
change at any time (`Step.replumb`) and which the credit re-reads (`t_fee_credit_plain`). -/
theorem fee_dest_key (h : Reach P s) : ∀ w, s.feeDest = some w → P.onCurve w := by
  induction h with
  | init s hs => intro w hw; rw [hs.fee] at hw; cases hw
  | step s s' op _ hst ih =>
      intro w hw
      by_cases e : s'.feeDest = s.feeDest
      · rw [e] at hw; exact ih w hw
      · exact ((t_fee_only_gov hst e).2.2 w hw).1

/-- G-R1 fixed (a181cd7): no pool PDA (Float, pool, session, stake, cache, nullifier, pending, seen, any note tree)
is ever the fee wallet, so op 41 and op 55 never credit a fee to a program-derived account except the Float as
the counted Float sink. -/
theorem t_fee_dest_never_pda (h : Reach P s) (hw : s.feeDest = some w) (a : Acct) (ha : isPda a) :
    w ≠ P.pdaAddr a := by
  rintro rfl; exact P.pdaNotKey a ha (fee_dest_key h _ hw)

/-- Corollary: the fee wallet is never the Float's address. -/
theorem t_fee_dest_not_float (h : Reach P s) (hw : s.feeDest = some w) : w ≠ P.floatAddr := by
  rw [← P.floatPda]; exact t_fee_dest_never_pda h hw .float (fun _ e => by cases e)

/-! ## Nullifiers across trees -/

/-- A tombstone, once written, never changes or goes away. The tombstone PDA (`[b"nullifier", pool, nfhash]`)
and `State.nullifiers` have no tree component, so this holds whatever tree a session's root came from. -/
theorem t_tombstone_kept (h : Step P s op s') (hn : s.nullifiers nf = some o) : s'.nullifiers nf = some o := by
  cases h with
  | payoutExit _ _ st _ _ _ _ _ hnf =>
      have : nf ≠ st.nf := by rintro rfl; rw [hnf] at hn; cases hn
      exact (upd_other _ _ _ _ this).trans hn
  | payoutTopup _ _ st _ _ _ _ _ hnf =>
      have : nf ≠ st.nf := by rintro rfl; rw [hnf] at hn; cases hn
      exact (upd_other _ _ _ _ this).trans hn
  | _ => exact hn

/-- No nullifier pays twice, across all trees: the paid log has no repeat. -/
theorem t_nf_once_across_trees (hP : 0 < P.ringLen) (h : Reach P s) : s.paidLog.Nodup :=
  a_paid_nodup hP h

/-! ## Op 56 and liveness -/

/-- Op 56 does something only in the state where op 55 cannot append (`refund_open`). -/
theorem t_refund_needs_last_slot (h : Step P s .refund s') : s' = s ∨ refundOpen s := by
  cases h with
  | refund _ _ _ _ hfull => exact Or.inr hfull
  | refundRelay _ _ _ _ _ _ hfull => exact Or.inr hfull
  | idle => exact Or.inl rfl

theorem t_refund_blocks_append (hr : refundOpen s) (h : Step P s .append s') : s' = s := by
  obtain ⟨t, ht, hsb, hl⟩ := hr
  exact t_last_slot_append_noop ht hl hsb h

/-- At the last slot with no standby and capacity ≥ 3, any payer that holds the rent shortfall can run op 65,
after which the active tree can take the leaf again. (Over `Reach`: `t_nobody_stuck`.) -/
theorem t_open_enabled (ht : s.trees s.active = some t) (hns : t.sealed = false) (hsb : t.standby = false)
    (hl : t.leaves.length + 1 = t.cap) (h3 : 3 ≤ t.cap) (hnew : s.trees (s.active + 1) = none) (payer : Addr)
    (short : Nat) (hfund : (short : Int) ≤ s.bal (.wallet payer)) :
    ∃ s', Step P s .openTree s' ∧ ∃ t', s'.trees s'.active = some t' ∧ canPush t' := by
  have hmay : mayOpen t := by unfold mayOpen; exact ⟨hsb, by omega⟩
  refine ⟨_, Step.openTree s payer t short ht hns hmay hnew hfund, { t with standby := true }, by simp [upd], ?_⟩
  unfold canPush; exact ⟨hns, by simp; omega, fun _ => rfl⟩

/-- With capacity 1 or 2 the 60% rule cannot hold at the last slot, so op 65 never opens a standby there and
appends stop (test configurations only; the Rust capacity is 2^20). -/
theorem t_small_cap_stuck (hc : t.cap ≤ 2) (hl : t.leaves.length + 1 = t.cap) : ¬ mayOpen t := by
  intro hm; obtain ⟨-, h⟩ := hm; omega

/-! ## r29 reviewer additions: seal ⇔ full, note count, nobody stuck, deposit fate, op 65 / op 66 frames -/

/-- Every step's effect on the tree map, `active` and the global leaf list. -/
theorem step_leaves (h : Step P s op s') :
    (s'.leaves = s.leaves ∧ s'.trees = s.trees ∧ s'.active = s.active) ∨
    (∃ t l, s.trees s.active = some t ∧ canPush t ∧ s'.trees = upd s.trees s.active (some (t.push P l)) ∧
       s'.active = nextActive s.active t ∧ s'.leaves = l :: s.leaves) ∨
    (∃ t, s.trees s.active = some t ∧
       s'.trees = upd (upd s.trees (s.active + 1) (some (freshTree P t.cap))) s.active
         (some { t with standby := true }) ∧
       s'.active = s.active ∧ s'.leaves = s.leaves) := by
  cases h with
  | append leaf _ _ _ _ _ t ht => exact Or.inr (Or.inl ⟨t, leaf, ht.1, ht.2, rfl, rfl, rfl⟩)
  | appendRelay leaf _ _ _ _ _ _ _ _ _ t ht => exact Or.inr (Or.inl ⟨t, leaf, ht.1, ht.2, rfl, rfl, rfl⟩)
  | payoutExit _ _ st _ _ _ _ _ _ _ _ _ _ _ t ht => exact Or.inr (Or.inl ⟨t, st.cOut, ht.1, ht.2, rfl, rfl, rfl⟩)
  | payoutTopup _ _ st _ _ _ _ _ _ _ _ _ t ht => exact Or.inr (Or.inl ⟨t, st.cOut, ht.1, ht.2, rfl, rfl, rfl⟩)
  | openTree _ t _ ht => exact Or.inr (Or.inr ⟨t, ht, rfl, rfl, rfl⟩)
  | _ => exact Or.inl ⟨rfl, rfl, rfl⟩

/-- F-3: a tree is sealed exactly when it is full. -/
def SealFull (tr : Nat → Option Tree) : Prop :=
  ∀ k t, tr k = some t → (t.sealed = true ↔ t.leaves.length = t.cap)

theorem sealFull_step (hc : 0 < P.capacity) (hT : TreeOrd P s.trees s.active) (hS : SealFull s.trees)
    (h : Step P s op s') : SealFull s'.trees := by
  rcases step_trees h with ⟨e, -⟩ | ⟨t, l, -, -, e, -, -⟩ | ⟨t, h0, -, -, -, e, -, -⟩
  · rw [e]; exact hS
  · rw [e]; intro k t2 h2
    by_cases hk : k = s.active
    · subst hk; rw [upd_same] at h2; cases h2; simp
    · rw [upd_other _ _ _ _ hk] at h2; exact hS k t2 h2
  · rw [e]; intro k t2 h2
    by_cases hk : k = s.active
    · subst hk; rw [upd_same] at h2; cases h2; exact hS _ t h0
    · rw [upd_other _ _ _ _ hk] at h2
      by_cases hk1 : k = s.active + 1
      · subst hk1; rw [upd_same] at h2; cases h2
        have := (hT.cap _ t h0).1; simp [freshTree]; omega
      · rw [upd_other _ _ _ _ hk1] at h2; exact hS k t2 h2

/-- F-3 (`TreeOrd.full`): with a nonzero capacity, in every reachable state a tree is sealed iff it holds
exactly `cap` notes. -/
theorem t_sealed_iff_full (hc : 0 < P.capacity) (h : Reach P s) : SealFull s.trees := by
  induction h with
  | init s hs =>
      intro k t hk
      by_cases k0 : k = 0
      · subst k0; rw [hs.tree0] at hk; cases hk; simp [freshTree]; omega
      · rw [hs.trees k k0] at hk; cases hk
  | step s s' op hr hst ih => exact sealFull_step hc (reach_treeOrd hr) ih hst

/-- F-3 corollary: Pool `note_count` (here `leaves.length`, every append over all trees) is `active · capacity`
plus the active tree's fill. -/
theorem t_note_count (h : Reach P s) :
    ∃ t, s.trees s.active = some t ∧ s.leaves.length = s.active * P.capacity + t.leaves.length := by
  induction h with
  | init s hs => exact ⟨_, hs.active ▸ hs.tree0, by simp [hs.leaves, hs.active, freshTree]⟩
  | step s s' op hr hst ih =>
      have hT := reach_treeOrd hr
      obtain ⟨tA, hA, hn⟩ := ih
      rcases step_leaves hst with ⟨el, e, ea⟩ | ⟨t, l, h0, hcp, e, ea, el⟩ | ⟨t, h0, e, ea, el⟩
      · exact ⟨tA, by rw [e, ea]; exact hA, by rw [el, ea]; exact hn⟩
      · rw [hA] at h0; cases h0
        obtain ⟨-, -, hlast⟩ := hcp
        have hcap := (hT.cap _ tA hA).1
        by_cases hf : tA.leaves.length + 1 = tA.cap
        · have ha : nextActive s.active tA = s.active + 1 := by simp [nextActive, hf]
          obtain ⟨t', ht'⟩ : ∃ t', s.trees (s.active + 1) = some t' := by
            have := (hT.stby tA hA).1 (hlast hf)
            cases e2 : s.trees (s.active + 1) with
            | none => rw [e2] at this; cases this
            | some t' => exact ⟨t', rfl⟩
          have hnx := (hT.next t' ht').1
          refine ⟨t', by rw [e, ea, ha, upd_other _ _ _ _ (by omega)]; exact ht', ?_⟩
          rw [el, ea, ha, hnx, Nat.succ_mul]; simp; omega
        · have ha : nextActive s.active tA = s.active := by simp [nextActive, hf]
          exact ⟨_, by rw [e, ea, ha, upd_same], by rw [el, ea, ha]; simp; omega⟩
      · rw [hA] at h0; cases h0
        exact ⟨_, by rw [e, ea, upd_same], by rw [el, ea]; exact hn⟩

/-- Deposit fate (theorem 7): in every reachable state exactly one of op 55's tree guard (append) and op 56's
`refund_open` (refund) holds, so a pending deposit is never left with neither door. -/
theorem t_deposit_fate (hc : 0 < P.capacity) (h : Reach P s) :
    (∃ t, s.trees s.active = some t ∧ canPush t) ↔ ¬ refundOpen s := by
  have hT := reach_treeOrd h
  have hS := t_sealed_iff_full hc h
  constructor
  · rintro ⟨t, h0, hcp⟩ ⟨t', h1, hsb, hl⟩
    rw [h0] at h1; cases h1; exact last_slot_no_push hl hsb hcp
  · intro hno
    obtain ⟨t, h0, hns⟩ := hT.act
    have hle := (hT.cap _ t h0).2
    have hne : t.leaves.length ≠ t.cap := fun e => by rw [(hS _ t h0).2 e] at hns; cases hns
    refine ⟨t, h0, hns, by omega, fun hl => ?_⟩
    cases hsb : t.standby
    · exact absurd ⟨t, h0, hsb, hl⟩ hno
    · rfl

/-- F-2 / theorem 2 (nobody stuck, over `Reach`): with capacity ≥ 3, either the active tree takes the next
leaf, or the state is `refund_open` and any payer holding the rent shortfall can run op 65, after which it does. -/
theorem t_nobody_stuck (h3 : 3 ≤ P.capacity) (h : Reach P s) :
    (∃ t, s.trees s.active = some t ∧ canPush t) ∨
    (refundOpen s ∧ ∀ (payer : Addr) (short : Nat), (short : Int) ≤ s.bal (.wallet payer) →
      ∃ s', Step P s .openTree s' ∧ ∃ t', s'.trees s'.active = some t' ∧ canPush t') := by
  by_cases hr : refundOpen s
  · refine Or.inr ⟨hr, fun payer short hfund => ?_⟩
    obtain ⟨t, h0, hsb, hl⟩ := hr
    have hT := reach_treeOrd h
    obtain ⟨t0, h1, hns⟩ := hT.act
    rw [h0] at h1; cases h1
    have hcap := (hT.cap _ t h0).1
    have hnew : s.trees (s.active + 1) = none := by
      have := hT.stby t h0; rw [hsb] at this
      cases e : s.trees (s.active + 1) with
      | none => rfl
      | some _ => rw [e] at this; simp at this
    exact t_open_enabled h0 hns hsb hl (by omega) hnew payer short hfund
  · exact Or.inl ((t_deposit_fate (by omega) h).2 hr)

/-- Theorem 3: ops 55 and 41 change no tree other than the active one. -/
theorem t_append_only_active (h : Step P s op s') (hop : op = .append ∨ op = .payout) (hk : k ≠ s.active) :
    s'.trees k = s.trees k := by
  rcases step_trees h with ⟨e, -⟩ | ⟨t, l, -, -, e, -, -⟩ | ⟨-, -, -, -, -, -, -, hop3⟩
  · rw [e]
  · rw [e, upd_other _ _ _ _ hk]
  · subst hop3; rcases hop with h1 | h1 <;> cases h1

/-- Theorem 4: op 65 takes lamports from its payer only (at most what the payer holds), and changes no pool
balance counter, leaf, tombstone or fee setting. -/
theorem t_open_payer_only (h : Step P s .openTree s') :
    s' = s ∨ ∃ payer short, (short : Int) ≤ s.bal (.wallet payer) ∧
      s'.bal (.wallet payer) = s.bal (.wallet payer) - short ∧
      (∀ a, a ≠ .wallet payer → s.bal a ≤ s'.bal a) ∧
      s'.contrib = s.contrib ∧ s'.tracked = s.tracked ∧ s'.leaves = s.leaves ∧
      s'.nullifiers = s.nullifiers ∧ s'.feeDest = s.feeDest := by
  cases h with
  | openTree payer t short _ _ _ _ hfund =>
      refine Or.inr ⟨payer, short, hfund, by simp <;> omega, fun a ha => ?_, rfl, rfl, rfl, rfl, rfl⟩
      exact applyAll_mono _ _ a (by intro x hx; simp at hx; subst hx; exact Ne.symm ha)
  | idle => exact Or.inl rfl

/-- Theorem 5 (open once): a tree, once it exists, exists forever and only gains leaves; a later op 65 only sets
the standby flag on it (when it is the active tree) and never re-creates it. -/
theorem t_tree_persists (hs : Star P s s') (hk : s.trees k = some t) :
    ∃ t', s'.trees k = some t' ∧ t.leaves <:+ t'.leaves := by
  induction hs generalizing t with
  | refl => exact ⟨t, hk, List.suffix_refl _⟩
  | step _ _ _ _ h _ ih =>
      obtain ⟨t1, h1, s1⟩ := trees_grow h hk
      obtain ⟨t2, h2, s2⟩ := ih h1
      exact ⟨t2, h2, s1.trans s2⟩

theorem t_open_once (hs : Star P s s1) (hk : s.trees k = some t) (h : Step P s1 .openTree s2) :
    s2.trees k = s1.trees k ∨
      (k = s1.active ∧ ∃ t1, s1.trees k = some t1 ∧ s2.trees k = some { t1 with standby := true }) := by
  obtain ⟨t1, h1, -⟩ := t_tree_persists hs hk
  rcases step_trees h with ⟨e, -⟩ | ⟨-, -, -, -, -, -, hop⟩ | ⟨t0, h0, -, -, hnew, e, -, -⟩
  · exact Or.inl (by rw [e])
  · rcases hop with h' | h' <;> cases h'
  · have n1 : k ≠ s1.active + 1 := by rintro rfl; rw [hnew] at h1; cases h1
    by_cases ka : k = s1.active
    · subst ka; rw [h0] at h1; cases h1
      exact Or.inr ⟨rfl, _, h0, by rw [e, upd_same]⟩
    · exact Or.inl (by rw [e, upd_other _ _ _ _ ka, upd_other _ _ _ _ n1])

/-- Theorem 6 (spend from a sealed tree): a session whose note came from a sealed tree can still be paid under
the conditions of `e_honest_payout_fires`; the payout's change leaf goes to the active tree and the sealed tree
stays exactly as it was. -/
theorem t_spend_from_sealed (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some x)
    (hst : x.stmt = some st) (hk : kindOf P sid.payer st.topup st.recipient = .relayed ∨
      kindOf P sid.payer st.topup st.recipient = .direct)
    (hfin : x.finalized = true) (hn : s.nullifiers st.nf = none) (ht : s.slot ≤ x.born + x.deadline)
    (hmax : st.amount ≤ s.maxPub) (hown : s.progOwned st.recipient = false) (r : Nat) (hrr : r ≤ P.rent33)
    (t : Tree) (htree : s.trees s.active = some t ∧ canPush t) (htr : st.amount ≤ s.tracked)
    (hz : s.trees x.tree = some tz) (hzs : tz.sealed = true) :
    ∃ s', Step P s .payout s' ∧ (∃ x', s'.sessions sid = some x' ∧ x'.paid = true) ∧
      s'.trees x.tree = some tz := by
  obtain ⟨s', hstep, x', hx', hpaid, -⟩ :=
    e_honest_payout_fires hP hr hs hst hk hfin hn ht hmax hown r hrr t htree htr
  exact ⟨s', hstep, ⟨x', hx', hpaid⟩, t_sealed_step hstep hz hzs⟩

/-- Theorem 8: op 66 writes the fee setting and nothing else. -/
theorem t_setfee_inert (h : Step P s .setFeeDest s') : ∃ d, s' = { s with feeDest := d } := by
  cases h with
  | setFeeDest _ d => exact ⟨d, rfl⟩
  | idle => exact ⟨s.feeDest, rfl⟩

/-! ## r29 reviewer F-1 / pool L-3 (600b2df): the fee wallet is re-checked at every credit -/

theorem feeSink_wallet {b : Acct → Int} {fee : Nat} (h : feeSink P s b fee = .wallet w) :
    s.feeDest = some w ∧ (fee = 0 ∨ (s.plain w = true ∧ (P.rent0 : Int) ≤ b (.wallet w) + fee)) := by
  unfold feeSink at h
  cases e : s.feeDest with
  | none => rw [e] at h; cases h
  | some w' =>
      rw [e] at h
      by_cases c : fee = 0 ∨ (s.plain w' = true ∧ (P.rent0 : Int) ≤ b (.wallet w') + fee)
      · simp [c] at h; subst h; exact ⟨rfl, c⟩
      · simp [c] at h

/-- `t_fee_credit_plain`: the four fee-crediting constructors (op 55 self and relayed, op 41 exit and top-up) take
their sink from `feeSink` (`hdet`), so whenever one credits a nonzero fee to a wallet, that wallet is the configured
fee wallet, it is a plain System account in that state, and it ends at or above the empty-account rent
(`wallet_cannot_take` is false). A wallet whose key holder re-created it as program-owned or data-holding gets
nothing; the fee goes to the Float. -/
theorem t_fee_credit_plain {b : Acct → Int} {fee : Nat} (hw : feeSink P s b fee = .wallet w) (hf : 0 < fee) :
    s.feeDest = some w ∧ s.plain w = true ∧ (P.rent0 : Int) ≤ b (.wallet w) + fee := by
  obtain ⟨h1, h2 | h2⟩ := feeSink_wallet hw
  · omega
  · exact ⟨h1, h2⟩

/-- `t_fee_never_blocks`: the fee wallet's state never refuses op 55 or op 41. For every fee wallet setting,
`plain` map and balance, the fee sink is defined and is the wallet or the Float (so the constructors' sink
hypotheses always hold for `sink := feeSink …`); in particular `e_honest_payout_fires` needs nothing about the fee
wallet. Refusal 198 (`G_FEE_DEST`) remains only for a caller who passes the wrong account or a read-only one,
which the model leaves to the caller (the honest account list always satisfies it). -/
theorem t_fee_never_blocks (s : State) (b : Acct → Int) (fee : Nat) :
    ∃ sink, sink = feeSink P s b fee ∧ feeOk41 s sink ∧ (sink = .float ∨ ∃ w, s.feeDest = some w ∧ sink = .wallet w) :=
  ⟨_, rfl, feeSink_ok P s b fee, feeOk41_cases (feeSink_ok P s b fee) |>.imp id (fun ⟨w, h1, h2⟩ => ⟨w, h1, h2⟩)⟩

/-- An op 55 append exists whatever the fee wallet's state (same guards as before c9128a8, none on the wallet). -/
theorem t_append_never_blocked_by_wallet (hp : s.pendings leaf = some p) (hself : p.relayer = none)
    (hc : 0 < s.pendingCount) (hesc : p.charged = 0 ∨ (p.charged : Int) ≤ s.bal (.pendAcct leaf))
    (htree : s.trees s.active = some t ∧ canPush t) : ∃ s', Step P s .append s' :=
  ⟨_, Step.append s leaf p hp hself hc hesc t htree _ (feeSink_ok _ _ _ _) rfl⟩

/-- Fee sink unique (theorem 9): in a given state, the sink of a credit is determined by the balance it reads and
the fee; two runs of op 55 / op 41 from the same state and amounts pay the same account. -/
theorem t_fee_sink_unique (h1 : k1 = feeSink P s b fee) (h2 : k2 = feeSink P s b fee) : k1 = k2 := by
  rw [h1, h2]

end LeanPool
