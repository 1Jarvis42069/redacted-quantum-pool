import LeanPool.Theorems
/-!
# V7 B2: the entry-only pause (pool 1a6b3a6)

Governance writes Config [180] with op 57 (pause) and op 58 (unpause): `Step.setPaused`. While paused, three
doors are shut: op 53 admitting a deposit (`depositSelf`, `depositRelay`), op 43 creating a top-up session
(`openSession` with `dTop`), and op 41 paying a top-up (`payoutTopup`). A top-up born before the pause that reaches
op 41 while paused takes `payoutPauseRecord`: it moves nothing and sets the session's `pauseRefused` bit, after
which no op 41 on that session pays (every payout step needs the bit clear) and op 45 returns the stake
(`pauseBack`, Economics.lean). Exits, appends, refunds, closes and reclaims do not read the byte.

* `v7_pause_inert`: ops 57/58 change the pause byte and nothing else; no lamports move.
* `v7_paused_only_by_setPause`: no other step changes the byte.
* `v7_paused_no_entry`: while paused, no step puts value into the pool (`gIn` unchanged, `tracked` never grows).
* `v7_pause_record_inert`: the pause record moves no lamports and spends no note.
* `pause_ok` (invariant `PauseOK`): a session carrying the bit is finalized, never paid, and attached as a top-up.
* `v7_bit_only_paused_payout`: the bit is only ever set by op 41 on a finalized top-up while the pool is paused.
-/
namespace LeanPool

variable {P : Params}

/-- Ops 57/58 (and their refusals, `idle`) change the pause byte and nothing else. -/
theorem v7_pause_inert (h : Step P s .setPause s') : s'.bal = s.bal ∧ s' = { s with paused := s'.paused } := by
  cases h with
  | setPaused => exact ⟨rfl, rfl⟩
  | idle => exact ⟨rfl, rfl⟩

/-- Only ops 57/58 change the pause byte. -/
theorem v7_paused_only_by_setPause (h : Step P s op s') (hne : s'.paused ≠ s.paused) : op = .setPause := by
  cases h <;> first | rfl | exact absurd rfl hne

/-- While the pool is paused no step brings value in: the deposit and top-up ledger `gIn` does not move and the
pool's tracked total does not grow. Exits and refunds still take value out. -/
theorem v7_paused_no_entry (hp : s.paused = true) (h : Step P s op s') :
    s'.gIn = s.gIn ∧ s'.tracked ≤ s.tracked := by
  cases h <;> first
    | exact ⟨rfl, Nat.le_refl _⟩
    | exact ⟨rfl, Nat.sub_le _ _⟩
    | (rename_i hopen; rw [hp] at hopen; cases hopen)
    | (rename_i hopen _ _; rw [hp] at hopen; cases hopen)
    | (rename_i hopen _ _ _; rw [hp] at hopen; cases hopen)

/-- The pause record (op 41 on a top-up while paused) moves no lamports, spends no note, appends nothing and
leaves the pool's books as they were; only the session's bit changes. -/
theorem v7_pause_record_inert (hs : s.sessions sid = some x) (hst : x.stmt = some st) (hfin : x.finalized = true)
    (htop : st.topup = true) (ht : s.slot ≤ x.born + x.deadline) (hmax : st.amount ≤ s.maxPub)
    (hrcp : st.recipient = sid.payer) (hpay : 0 < st.amount + x.charged) (hpr : x.pauseRefused = false)
    (hpsd : s.paused = true) (hnp : s.nullifiers st.nf ≠ some sid) :
    ∃ s', Step P s .payout s' ∧ s'.bal = s.bal ∧ s'.nullifiers = s.nullifiers ∧ s'.leaves = s.leaves ∧
      s'.tracked = s.tracked ∧ s'.reserved = s.reserved ∧ s'.outstanding = s.outstanding ∧
      s'.sessions sid = some { x with pauseRefused := true } :=
  ⟨_, Step.payoutPauseRecord s sid x st hs hst hfin htop ht hmax hrcp hpay hpr hpsd hnp,
    rfl, rfl, rfl, rfl, rfl, rfl, upd_same _ _ _⟩

/-- A session carrying the pause record finalized, never paid, and is an attached top-up. -/
def PauseOK (s : State) : Prop :=
  ∀ i x, s.sessions i = some x → x.pauseRefused = true →
    x.finalized = true ∧ x.paid = false ∧ ∃ st, x.stmt = some st ∧ st.topup = true

theorem pauseOk_step (hi : Inv P s) (H : PauseOK s) (h : Step P s op s') : PauseOK s' := by
  cases h with
  | openSession sid => exact upd_some_forall H (fun hp => by simp at hp)
  | drawRole sid sess toPhase1 _ hs => cases toPhase1 <;> exact upd_some_forall H (H sid sess hs)
  | attach sid sess st hs hna =>
      refine upd_some_forall H (fun hp => ?_)
      obtain ⟨-, -, st', hst', -⟩ := H sid sess hs hp
      rw [hna] at hst'; cases hst'
  | finalize sid sess st hs =>
      exact upd_some_forall H (fun hp => let ⟨_, b, c⟩ := H sid sess hs hp; ⟨rfl, b, c⟩)
  | noteTx sid sess k hs => exact upd_some_forall H (H sid sess hs)
  | payoutRecord sid sess _ hs => exact upd_some_forall H (H sid sess hs)
  | payoutPauseRecord sid sess st hs hst hfin htop _ _ _ _ _ _ hnp =>
      refine upd_some_forall H (fun _ => ⟨hfin, ?_, st, hst, htop⟩)
      cases ep : sess.paid
      · rfl
      · exact absurd (((hi.paidOk sid sess hs).2 st hst).2 ep).2 hnp
  | payoutExit sid sess st r hs hst hfin htop hnf ht hmax hpay hr hfee hslot hcap hpool htr hpos hown hpr =>
      exact upd_some_forall H (fun hp => by simp [hpr] at hp)
  | payoutTopup sid sess st r hs hst hfin htop hnf ht hmax hrcp hslot hcap hvcap hpay hown hpr =>
      exact upd_some_forall H (fun hp => by simp [hpr] at hp)
  | close => exact upd_none_forall H
  | reclaim => exact upd_none_forall H
  | _ => exact H

/-- `PauseOK` holds in every reachable state. -/
theorem pause_ok (hP : 0 < P.ringLen) (hr : Reach P s) : PauseOK s := by
  induction hr with
  | init s h => intro i x hx; rw [h.sess i] at hx; cases hx
  | step s s' op hr h ih => exact pauseOk_step (reach_inv hP hr) ih h

/-- The bit is set only by op 41 on a finalized, attached top-up while the pool is paused: whenever a step turns
a session that did not carry the bit (or did not exist) into one that does, it is that step. -/
theorem v7_bit_only_paused_payout (h : Step P s op s') (hs : ∀ x, s.sessions sid = some x → x.pauseRefused = false)
    (hs' : s'.sessions sid = some x') (hb : x'.pauseRefused = true) :
    op = .payout ∧ s.paused = true ∧ ∃ x st, s.sessions sid = some x ∧ x.stmt = some st ∧ x.finalized = true ∧
      st.topup = true := by
  have keep : ∀ (k : SessId) (v : Option Session), k ≠ sid → upd s.sessions k v sid = s.sessions sid :=
    fun k v e => upd_other _ _ _ _ (Ne.symm e)
  have old : s.sessions sid = some x' → False := fun h0 => by rw [hs x' h0] at hb; cases hb
  cases h with
  | openSession sid' =>
      by_cases e : sid' = sid
      · subst e; simp only [upd_same, Option.some.injEq] at hs'; subst hs'; simp at hb
      · dsimp only at hs'; rw [keep _ _ e] at hs'; exact (old hs').elim
  | drawRole sid' sess toPhase1 _ hs1 =>
      by_cases e : sid' = sid
      · subst e; have := hs sess hs1
        cases toPhase1 <;> (simp only [upd_same, Option.some.injEq] at hs'; subst hs'; simp [this] at hb)
      · dsimp only at hs'; rw [keep _ _ e] at hs'; exact (old hs').elim
  | attach sid' sess _ hs1 =>
      by_cases e : sid' = sid
      · subst e; have := hs sess hs1; simp only [upd_same, Option.some.injEq] at hs'; subst hs'; simp [this] at hb
      · dsimp only at hs'; rw [keep _ _ e] at hs'; exact (old hs').elim
  | finalize sid' sess _ hs1 =>
      by_cases e : sid' = sid
      · subst e; have := hs sess hs1; simp only [upd_same, Option.some.injEq] at hs'; subst hs'; simp [this] at hb
      · dsimp only at hs'; rw [keep _ _ e] at hs'; exact (old hs').elim
  | noteTx sid' sess _ hs1 =>
      by_cases e : sid' = sid
      · subst e; have := hs sess hs1; simp only [upd_same, Option.some.injEq] at hs'; subst hs'; simp [this] at hb
      · dsimp only at hs'; rw [keep _ _ e] at hs'; exact (old hs').elim
  | payoutRecord sid' sess _ hs1 =>
      by_cases e : sid' = sid
      · subst e; have := hs sess hs1; simp only [upd_same, Option.some.injEq] at hs'; subst hs'; simp [this] at hb
      · dsimp only at hs'; rw [keep _ _ e] at hs'; exact (old hs').elim
  | payoutPauseRecord sid' sess st hs1 hst hfin htop _ _ _ _ _ hpsd =>
      by_cases e : sid' = sid
      · subst e; exact ⟨rfl, hpsd, sess, st, hs1, hst, hfin, htop⟩
      · dsimp only at hs'; rw [keep _ _ e] at hs'; exact (old hs').elim
  | payoutExit sid' sess _ _ hs1 =>
      by_cases e : sid' = sid
      · subst e; have := hs sess hs1; simp only [upd_same, Option.some.injEq] at hs'; subst hs'; simp [this] at hb
      · dsimp only at hs'; rw [keep _ _ e] at hs'; exact (old hs').elim
  | payoutTopup sid' sess _ _ hs1 =>
      by_cases e : sid' = sid
      · subst e; have := hs sess hs1; simp only [upd_same, Option.some.injEq] at hs'; subst hs'; simp [this] at hb
      · dsimp only at hs'; rw [keep _ _ e] at hs'; exact (old hs').elim
  | close sid' =>
      by_cases e : sid' = sid
      · subst e; simp at hs'
      · dsimp only at hs'; rw [keep _ _ e] at hs'; exact (old hs').elim
  | reclaim sid' =>
      by_cases e : sid' = sid
      · subst e; simp at hs'
      · dsimp only at hs'; rw [keep _ _ e] at hs'; exact (old hs').elim
  | _ => exact (old hs').elim

/-- After the record, no op 41 touches the session again, paused or not: every payout step needs the bit clear
(`G_PAUSE_REFUSED`, Custom 197), so a payout step leaves the session as it was. -/
theorem v7_refused_no_payout (h : Step P s .payout s') (hs : s.sessions sid = some x) (hp : x.pauseRefused = true) :
    s'.sessions sid = s.sessions sid := by
  cases h with
  | payoutExit sid' sess _ _ hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpr
  | payoutTopup sid' sess _ _ hs1 _ _ _ _ _ _ _ _ _ _ _ _ hpr _
  | payoutRecord sid' sess _ hs1 _ _ _ _ _ hpr _
  | payoutPauseRecord sid' sess _ hs1 _ _ _ _ _ _ _ hpr _ _ =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs1; cases hs1; rw [hp] at hpr; cases hpr
      · exact upd_other _ _ _ _ (Ne.symm e)
  | idle => rfl

end LeanPool
