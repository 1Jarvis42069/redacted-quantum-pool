import LeanPool.Theorems
/-!
# Findings at reviewer-poolfix 9e5f26c

G8, G9, G10, G12, G14, G16, G17, G18 and G19 are fixed; their fix theorems are in Theorems.lean (`g8_*`, `g9_*`,
`g10_*`, `g12_*`, `g14_*`, `g16_*`, `g17_*`, `g18_*`, `g19_*`). The 64aefd4 witnesses `g18_no_input_stake_back`,
`g19_wrong_hash_after_deadline` and `g19_declared_hash_returns` are replaced by their negations there
(`g18_never_attached_no_stake`, `g19_no_wrong_hash_forfeit`, `g19_outcome_fixed`). This file keeps what is
still open or bounded by design: G11/G13 (the depositor's overpay is bounded), the withdrawal cap clip (by
design), `g18_birth_any_nullifier` (birth still accepts any declared hash, now harmless for the stake), the
float-hold findings at 9e5f26c (G20: attached copies of one note hold float and get their stakes back; G21:
an unattached session holds float until its deadline for exactly one stake), and the refuse-at-birth
alternative (`Alt*`). REFINEMENT.md gives the file:line, the numbers and a severity for each.
-/
namespace LeanPool

variable {P : Params}

/-! ## G11/G13: the depositor's overpay is bounded (the program cannot see the fee payer) -/

/-- G11/G13 bound. On every relayed op 55 or op 56 the relayer gets the seen rent plus exactly 5,000 per
counted signature unit, and the count is at most `MAX_DEPOSIT_TX`. So whatever the real fee payer of the
transactions was, the depositor pays the relayer at most `baseFee · MAX_DEPOSIT_TX` over the seen rent
(plus the pending account's own rent and anything donated to it, which the relayer funded or anyone gave). -/
theorem g11_g13_overpay_bound (hP4 : 4 ≤ P.maxDepTx) (hi : Inv P s) (h : Step P s op s')
    (hop : op = .append ∨ op = .refund) (hp : s.pendings l = some p) (hrl : p.relayer = some rl)
    (hfire : s'.pendings l = none) (hfd : s.feeDest ≠ some rl) :
    ∃ u, u ≤ P.maxDepTx ∧ P.baseFee * u ≤ P.baseFee * P.maxDepTx ∧
      s'.bal (.wallet rl) = s.bal (.wallet rl) + ((P.rent33 + P.baseFee * u : Nat) : Int) +
        (s.bal (.pendAcct l) - p.charged - p.budget).toNat := by
  rcases hop with rfl | rfl
  · obtain ⟨u, hu, -, hrl', -⟩ := g10_append_k_exact hi h hp hrl hfire
    exact ⟨u, hu, Nat.mul_le_mul_left _ hu, hrl' hfd⟩
  · obtain ⟨u, hu, -, hrl', -⟩ := g10_cancel_k_exact hP4 hi h hp hrl hfire
    exact ⟨u, by omega, Nat.mul_le_mul_left _ (by omega), hrl'⟩

/-- With the Rust constants the G11/G13 overpay cap is 20,000 lamports per deposit (4 units). -/
theorem g11_g13_rust_cap (commit : Pre → Nat → Leaf) (rootOf : List Leaf → Root) (verify : Stmt → Prop) (fa : Addr) :
    (rustParams commit rootOf verify fa).baseFee * (rustParams commit rootOf verify fa).maxDepTx = 20_000 := by
  have h1 : (rustParams commit rootOf verify fa).baseFee = 5_000 := rfl
  have h2 : (rustParams commit rootOf verify fa).maxDepTx = 4 := rfl
  rw [h1, h2]

/-! ## Withdrawal K stops counting at the suite's cap (by design) -/

/-- By design (`CAP_TX_T192 = 384`, `CAP_TX_T128 = 272`). Once the counted transactions plus the close reach
the cap, another counted transaction adds nothing to K. The fix theorem `g12_exit_sig_bounds` proves K is
exact below the cap and always covers the close. -/
theorem design_exit_k_clipped (P : Params) (sess : Session) (hc : sess.cap ≤ sess.txc + P.closeSigs) :
    exitSig P { sess with txc := sess.txc + 1 } = exitSig P sess := by
  unfold exitSig
  simp only
  rw [Nat.min_eq_right (by omega), Nat.min_eq_right hc]

/-! ## G18 context: birth still accepts any declared nullifier -/

/-- G18 context (lifecycle.rs 1333, 1463-1468). Op 43 reads the declared nullifier only to set the late bit:
nothing ties it to an input until op 39. Whatever birth fired, the same birth with any other declared hash fires
too, with the same balances, reservation and fronting, provided that hash is not already paid (r3 D3: birth
refuses a paid one, `G_BORN_PAID`). At 64aefd4 this let a no-input session get its stake
back; since e78165b an unattached session never does (`g18_never_attached_no_stake`), so the hold costs the
stake (G21 below). -/
theorem g18_birth_any_nullifier (h : Step P s .openSession s1) (hs : s.sessions sid = none)
    (hs1 : s1.sessions sid = some x1) (n : Nf) (hn : s.nullifiers n = none) :
    ∃ s1', Step P s .openSession s1' ∧
      s1'.sessions sid = some { x1 with dNf := n, late := (s.nullifiers n).isSome } ∧
      s1'.bal = s1.bal ∧ s1'.reserved = s1.reserved ∧ s1'.outstanding = s1.outstanding := by
  cases h with
  | openSession sid' root short rest dTop dRecip dAmount cap txc0 dNf kT tT hstake hnone hring hcapc hcost hpay
      hadmit hafter _ hpause =>
      by_cases e : sid' = sid
      · subst e
        simp only [upd_same, Option.some.injEq] at hs1
        subst hs1
        exact ⟨_, Step.openSession s sid' root short rest dTop dRecip dAmount cap txc0 n kT tT hstake hnone hring
          hcapc hcost hpay hadmit hafter hn hpause, upd_same _ _ _, rfl, rfl, rfl⟩
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs1
  | idle => rw [hs] at hs1; cases hs1

/-! ## G20 (new at 9e5f26c): attached copies of one note hold float, and every loser gets its stake back -/

/-- G20 (lifecycle.rs 1871-1879, 1895). Any number of sessions (one per payer key) can attach the same public
input and proof, so they all bind one nullifier. None of them is late if all were born before the payout. While
they wait, each holds `promise` of the float's reservation. Once one of them pays, every other one is a lost
race: anyone's op 45 releases its reservation and returns its whole stake. In program lamports the hold cost the
loser nothing; it paid only the transaction fees of its setup (not modelled). -/
theorem g20_attached_hold_free (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some y)
    (ha : y.stmt.isSome = true) (hl : y.late = false) (hpd : s.nullifiers y.dNf = some o) (hne : o ≠ sid)
    (g : Addr) :
    ∃ s', Step P s (.reclaim g) s' ∧ s'.sessions sid = none ∧ s'.reserved = s.reserved - y.promise ∧
      s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) + (s.bal (.stake sid)).toNat := by
  have hc := g3_counters hP hr hs
  have hb : stakeBack s sid y y.dNf = true := by simp [stakeBack, hpd, hne, hl, ha]
  exact ⟨_, Step.reclaim s sid y g y.dNf hs (Or.inl ⟨ha, rfl, o, hpd, hne⟩) hc.2 hc.1 rfl,
    by simp, rfl, by simp [reclaimBack, hb]⟩

/-! ## G21 (new at 9e5f26c): an unattached session holds float until its deadline, for one stake -/

/-- G21 (lifecycle.rs 1871-1884). An unattached session, born late or not, whatever its declared nullifier and
whoever paid it: (1) before its deadline nobody but its payer can remove it (Custom 181); (2) after the deadline
anyone can, and the reclaim releases its whole promise and fronting (`g3_reclaim_fires`); (3) every removal
forfeits its stake to the float (`g18_unattached_removal`). So a griefer holds `promise` of the float's
reservation until its own deadline (snapshotted at birth, at most `DEADLINE_MAX_SLOTS` = 9,000 with the Rust
constants, P2) and pays exactly one stake for it. -/
theorem g21_unattached_hold (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some y)
    (hna : y.stmt = none) :
    (∀ g s', g ≠ sid.payer → s.slot ≤ y.born + y.deadline → Step P s (.reclaim g) s' → s'.sessions sid ≠ none) ∧
    (y.born + y.deadline < s.slot → ∀ g, ∃ s', Step P s (.reclaim g) s' ∧ s'.sessions sid = none ∧
      s'.reserved = s.reserved - y.promise ∧ s'.outstanding = s.outstanding - recTot y) ∧
    (∀ op s', Step P s op s' → s'.sessions sid = none →
      s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer)) := by
  refine ⟨fun g s' hg ht h => ?_, fun ht g => ?_, fun op s' h hgone => (g18_unattached_removal (reach_inv hP hr) h hs hna hgone).2⟩
  · rcases sess_step h hs with ⟨x', hs', -⟩ | ⟨hgone, -⟩
    · rw [hs']; simp
    · obtain ⟨⟨g', hop, hw⟩, -⟩ := g18_unattached_removal (reach_inv hP hr) h hs hna hgone
      cases hop
      rcases hw with hw | hw
      · exact absurd hw hg
      · omega
  · obtain ⟨s', h1, h2, h3, h4, -⟩ := g3_reclaim_fires hP hr hs ht g
    exact ⟨s', h1, h2, h3, h4⟩

/-- With the Rust constants the G21 hold lasts at most 9,000 slots (`DEADLINE_MAX_SLOTS`, about one hour) and,
since freeze-r2 (P2), at least 750 (`DEADLINE_MIN_SLOTS`): every reachable session's deadline lies in
[750, 9000]. -/
theorem g21_rust_timeout (commit : Pre → Nat → Leaf) (rootOf : List Leaf → Root) (verify : Stmt → Prop) (fa : Addr)
    (hP : 0 < (rustParams commit rootOf verify fa).ringLen)
    (hr : Reach (rustParams commit rootOf verify fa) s) (hs : s.sessions sid = some y) :
    750 ≤ y.deadline ∧ y.deadline ≤ 9_000 :=
  (reach_inv hP hr |>.sessOk sid y hs).2.2.1

/-! ## The refuse-at-birth alternative (BRIEF8 Q2, BRIEF9 Q2): op 43 refuses a paid declared nullifier -/

/-- The proposed alternative: a step is allowed only if every session it creates declares a nullifier that has
no tombstone yet (op 43 would refuse status 2 at a[8] instead of setting the late byte). Every other step is
unchanged. -/
def AltStep (P : Params) (s : State) (op : Op) (s' : State) : Prop :=
  Step P s op s' ∧ ∀ i x, s.sessions i = none → s'.sessions i = some x → s.nullifiers x.dNf = none

inductive AltReach (P : Params) : State → Prop where
  | init (s : State) (h : Init P s) : AltReach P s
  | step (s s' : State) (op : Op) (hr : AltReach P s) (h : AltStep P s op s') : AltReach P s'

/-- Every state the alternative reaches is reachable by the current program, so every safety theorem proved over
`Reach` (G9, G14, G17, G18, G19, (a) to (g)) holds for the alternative unchanged. -/
theorem alt_reach (h : AltReach P s) : Reach P s := by
  induction h with
  | init s h => exact Reach.init s h
  | step s s' op _ h ih => exact Reach.step s s' op ih h.1

/-- Only op 43 birth creates a session record, and it sets `late` from the declared nullifier's tombstone. -/
theorem born_sets_late (h : Step P s op s') (hs : s.sessions i = none) (hs' : s'.sessions i = some x) :
    x.late = (s.nullifiers x.dNf).isSome := by
  cases h with
  | openSession sid' =>
      by_cases e : sid' = i
      · subst e; simp only [upd_same, Option.some.injEq] at hs'; subst hs'; rfl
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | drawRole sid' sess _ _ hs1 =>
      by_cases e : sid' = i
      · subst e; rw [hs] at hs1; cases hs1
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | attach sid' sess _ hs1 =>
      by_cases e : sid' = i
      · subst e; rw [hs] at hs1; cases hs1
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | finalize sid' sess _ hs1 =>
      by_cases e : sid' = i
      · subst e; rw [hs] at hs1; cases hs1
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | noteTx sid' sess _ hs1 =>
      by_cases e : sid' = i
      · subst e; rw [hs] at hs1; cases hs1
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | payoutRecord sid' sess _ hs1 =>
      by_cases e : sid' = i
      · subst e; rw [hs] at hs1; cases hs1
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | payoutPauseRecord sid' sess _ hs1 =>
      by_cases e : sid' = i
      · subst e; rw [hs] at hs1; cases hs1
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | payoutExit sid' sess _ _ hs1 =>
      by_cases e : sid' = i
      · subst e; rw [hs] at hs1; cases hs1
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | payoutTopup sid' sess _ _ hs1 =>
      by_cases e : sid' = i
      · subst e; rw [hs] at hs1; cases hs1
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | close sid' =>
      by_cases e : sid' = i
      · subst e; simp at hs'
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | reclaim sid' =>
      by_cases e : sid' = i
      · subst e; simp at hs'
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | _ => exact absurd (hs.symm.trans hs') (by simp)

/-- Under the alternative no session is ever late: G14's late-born copier cannot exist, so the late byte, the
`!late` test in op 45 and the `late ||` test in op 42 are dead code. -/
theorem alt_never_late (h : AltReach P s) : ∀ i x, s.sessions i = some x → x.late = false := by
  induction h with
  | init s h => intro i x hx; rw [h.sess i] at hx; cases hx
  | step s s' op _ h ih =>
      intro i x hx
      cases hi : s.sessions i with
      | none => rw [born_sets_late h.1 hi hx, h.2 i x hi hx]; rfl
      | some y =>
        rcases sess_step h.1 hi with ⟨x', hs', hl, -⟩ | ⟨hgone, -⟩
        · rw [hs'] at hx; cases hx; rw [hl]; exact ih i y hi
        · rw [hgone] at hx; cases hx

/-- A step that creates no session is allowed by the alternative. Op 39, op 42 and op 45 create none, so every
existence theorem built from them (the G17 owner path, `g3_reclaim_fires`) carries over. -/
theorem alt_of_no_birth (h : Step P s op s') (hnb : ∀ i, s.sessions i = none → s'.sessions i = none) :
    AltStep P s op s' :=
  ⟨h, fun i x hi hx => by rw [hnb i hi] at hx; cases hx⟩

theorem no_birth_of_removal (h : Step P s op s') (hop : op = .attach ∨ op = .close ∨ ∃ g, op = .reclaim g) :
    ∀ i, s.sessions i = none → s'.sessions i = none := by
  intro i hi
  cases hx : s'.sessions i with
  | none => rfl
  | some x =>
    have := born_sets_late h hi hx
    cases h with
    | openSession => rcases hop with h | h | ⟨g, h⟩ <;> cases h
    | idle => rw [hi] at hx; cases hx
    | attach sid' sess _ hs1 =>
        by_cases e : sid' = i
        · subst e; rw [hi] at hs1; cases hs1
        · simp [upd_other _ _ _ _ (Ne.symm e), hi] at hx
    | close sid' =>
        by_cases e : sid' = i
        · subst e; simp at hx
        · simp [upd_other _ _ _ _ (Ne.symm e), hi] at hx
    | reclaim sid' =>
        by_cases e : sid' = i
        · subst e; simp at hx
        · simp [upd_other _ _ _ _ (Ne.symm e), hi] at hx
    | _ => rcases hop with h | h | ⟨g, h⟩ <;> cases h

/-- The G17 owner path under the alternative: born before the payout (so the alternative allowed its birth), it
attaches after the payout and anyone's op 45 returns the whole stake, all by alternative steps. -/
theorem alt_g17_owner_attach_then_reclaim (hP : 0 < P.ringLen) (hr : AltReach P s2)
    (hs : s2.sessions sid = some x2) (hna : x2.stmt = none) (hpd : s2.nullifiers x2.dNf = some o) (hne : o ≠ sid)
    (h : Step P s2 .attach s3) (hs3 : s3.sessions sid = some x3) (hst : x3.stmt = some st) (g : Addr) :
    AltStep P s2 .attach s3 ∧ ∃ s4, AltStep P s3 (.reclaim g) s4 ∧ s4.sessions sid = none ∧
      s4.bal (.wallet sid.payer) = s3.bal (.wallet sid.payer) + (s3.bal (.stake sid)).toNat := by
  have hl := alt_never_late hr sid x2 hs
  obtain ⟨-, -, -, hrec, -⟩ := g17_owner_attach_then_reclaim hP (alt_reach hr) hs hna hl hpd hne h hs3 hst
  obtain ⟨s4, h4, h4a, h4b⟩ := hrec g
  exact ⟨alt_of_no_birth h (no_birth_of_removal h (Or.inl rfl)),
    s4, alt_of_no_birth h4 (no_birth_of_removal h4 (Or.inr (Or.inr ⟨g, rfl⟩))), h4a, h4b⟩

/-- The alternative does not touch G20 or G21: both use sessions born before the payout (a fresh declared
nullifier), which the alternative allows. Any birth whose declared nullifier has no tombstone is an alternative
step, so the G21 hold (`g21_unattached_hold`) and the G20 copies (`g20_attached_hold_free`) are reachable under
it exactly as now. -/
theorem alt_fresh_birth (h : Step P s .openSession s') (hs : s.sessions sid = none)
    (hs' : s'.sessions sid = some x) (hfresh : s.nullifiers x.dNf = none) : AltStep P s .openSession s' := by
  refine ⟨h, fun i y hi hy => ?_⟩
  cases h with
  | openSession sid' =>
      by_cases e : sid' = i
      · subst e
        by_cases e2 : sid' = sid
        · subst e2; rw [hs'] at hy; cases hy; exact hfresh
        · simp [upd_other _ _ _ _ (Ne.symm e2), hs] at hs'
      · simp [upd_other _ _ _ _ (Ne.symm e), hi] at hy
  | idle => rw [hi] at hy; cases hy

/-! ## Non-vacuity: the invariant is satisfiable and the interesting steps can fire -/

/-- A concrete initial state for any parameters. -/
def init0 (P : Params) (gov : Addr) : State where
  bal := fun a => match a with
    | .pool => P.poolRent
    | .float => P.floorF
    | _ => 0
  reserved := 0
  outstanding := 0
  contrib := 0
  tracked := 0
  leaves := []
  trees := fun k => if k = 0 then some (freshTree P P.capacity) else none
  active := 0
  feeDest := none
  pendingCount := 0
  pendings := fun _ => none
  seen := fun _ => none
  nullifiers := fun _ => none
  sessions := fun _ => none
  stakes := fun _ => false
  gov := gov
  valueCap := 1_000_000_000_000
  maxPub := 1_000_000_000_000
  cfgContrib := min 100_000 P.maxContrib
  pendContrib := none
  cfgDeadline := P.dlMax
  pendDeadline := none
  plain := fun _ => true
  progOwned := fun _ => false
  paused := false
  move := none
  now := 1_700_000_000
  slot := 100
  paidLog := []
  depLog := []
  gIn := 0
  gOut := 0
  gift := 0

theorem init0_ok (P : Params) (gov : Addr) (hdl : P.dlMin ≤ P.dlMax) : Init P (init0 P gov) where
  pool := rfl
  float := rfl
  res := rfl
  out := rfl
  contr := rfl
  trk := rfl
  leaves := rfl
  tree0 := rfl
  trees := fun k hk => by simp [init0, hk]
  active := rfl
  fee := rfl
  pend := rfl
  pends := fun _ => rfl
  seen := fun _ => rfl
  nulls := fun _ => rfl
  sess := fun _ => rfl
  move := rfl
  cfg := Nat.min_le_right _ _
  pcfg := rfl
  dl := ⟨hdl, Nat.le_refl _⟩
  pdl := rfl
  zero := fun _ => ⟨rfl, rfl, rfl⟩
  zeroP := fun _ => rfl
  paid := rfl
  dep := rfl
  gin := rfl
  gout := rfl
  gift := rfl
  paused := rfl

/-- With the Rust constants, a fresh 0.5 SOL self-paid deposit is a real step from the initial state. -/
theorem deposit_fires (commit : Pre → Nat → Leaf) (rootOf : List Leaf → Root) (verify : Stmt → Prop) (fa : Addr)
    (gov payer : Addr) (pre : Pre) :
    ∃ s', Step (rustParams commit rootOf verify fa) (init0 (rustParams commit rootOf verify fa) gov) .deposit s' ∧
      s'.bal .pool = (init0 (rustParams commit rootOf verify fa) gov).bal .pool + 500_000_000 :=
  ⟨_, Step.depositSelf _ payer pre 500_000_000 (commit pre 500_000_000) 0 0
      (by omega) rfl rfl rfl (by simp [init0])
      (by simp only [init0]; omega)
      (by simp only [rustParams]; omega) rfl, by simp [init0]⟩

/-- With the Rust constants, a relayed 0.5 SOL deposit fires too and stores a relayed pending record. -/
theorem relay_deposit_fires (commit : Pre → Nat → Leaf) (rootOf : List Leaf → Root) (verify : Stmt → Prop) (fa : Addr)
    (gov payer relayer : Addr) (pre : Pre) (hne : relayer ≠ payer) :
    ∃ s', Step (rustParams commit rootOf verify fa) (init0 (rustParams commit rootOf verify fa) gov) .deposit s' ∧
      ∃ p, s'.pendings (commit pre 500_000_000) = some p ∧ p.relayer = some relayer :=
  ⟨_, Step.depositRelay _ payer relayer pre 500_000_000 (commit pre 500_000_000) 0 0 2
      hne (by omega) (Nat.zero_le _) (by omega) rfl rfl rfl (by simp [init0])
      (by simp only [init0]; omega)
      (by simp only [rustParams]; omega) rfl, _, upd_same _ _ _, rfl⟩

end LeanPool
