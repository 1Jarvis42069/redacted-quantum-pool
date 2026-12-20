import LeanPool.Pause
/-!
# The relayer's stake: exactly when it is forfeited, and the F-1 fix (r3 D1)

The stake is the session's query buffer (role 5), paid by the session payer (the relayer, for a relayed exit).
Two steps can remove a session and decide where the stake goes: op 42 close (`closeForfeit`) and op 45 reclaim
(`reclaimBack` = `stakeBack`, `ownedBack` or, since V7 B2, `pauseBack`). Rust: `stake_fate` for both.

`fateBack` states the rule once, in terms of the session alone: the stake comes back iff this session paid its
note, or it attached, was not born late, and another session paid that note (a lost race), or (r3 D1) it
finalized and op 41 recorded that its recipient was owned by the pool program, or (V7 B2) it finalized and op 41
recorded that a pause refused its top-up payout. Every other removal sends it to the float. The theorems below prove that close and reclaim both implement exactly this rule in every reachable
state.

r2 reviewer-B F-1 was: after admission the recipient's key holder assigns its account to the pool program; op 40 and
op 41 then refused that recipient forever, the session could never pay, and the reclaim sent the stake to the
float (`e_f1_counterexample` at 1156c96). The first r3 fix (e58efbe) returned the stake when op 45 saw the
recipient owned by the program, which a recipient that is a pool PDA could undo by going back to System before
the relayer's op 45 (the toggle). Now op 41 does not fail on such a recipient: it pays nothing and sets the
session's unpayable bit (`Step.payoutRecord`, `e_record_fires`), and op 45 returns the stake on that bit
(`e_recorded_back`). The bit is permanent (`e_recorded_step`, `e_recorded_forever`), so `unassign` after the
record changes nothing: `e_toggle_closed` runs assign, record, unassign, deadline, reclaim and ends with the
stake in the payer's wallet. `e_owned_finalize_fires` shows the payer can still finalize after the assign. What
still forfeits is spelled out by `e_forfeit_iff` and `e_unfinished_forfeits`: a session that did not finalize, or
finalized and neither paid nor recorded, before it was removed.
-/
namespace LeanPool

variable {P : Params}

/-- The rule before r3 D1 (still the whole rule for op 42, and for op 45 when `ownedBack` is false). -/
def fateBack0 (s : State) (sid : SessId) (x : Session) : Bool :=
  x.paid || (x.stmt.isSome && !x.late &&
    match s.nullifiers x.dNf with
    | some o => !decide (o = sid)
    | none => false)

/-- The stake goes back to the session payer (`true`) or to the float (`false`). -/
def fateBack (P : Params) (s : State) (sid : SessId) (x : Session) : Bool :=
  fateBack0 s sid x || ownedBack P s x || pauseBack x

/-- Op 45 without the r3 D1 branch: `stakeBack` at the declared hash is `fateBack0`. -/
theorem e_reclaim_fate0 (hi : Inv P s) (hs : s.sessions sid = some x) :
    stakeBack s sid x x.dNf = fateBack0 s sid x := by
  cases hst : x.stmt with
  | none =>
      have hp := ((hi.paidOk sid x hs).1 hst).2
      simp [stakeBack, fateBack0, hst, hp]
      split <;> simp
  | some st =>
      have hd := ((hi.sessOk sid x hs).2.2.2.1 st hst).2.2.2
      have hpk := (hi.paidOk sid x hs).2 st hst
      cases hn : s.nullifiers x.dNf with
      | none =>
          have hp : x.paid = false := by
            cases e : x.paid
            · rfl
            · have := (hpk.2 e).2; rw [hd, hn] at this; cases this
          simp [stakeBack, fateBack0, hn, hp]
      | some o =>
          by_cases e : o = sid
          · subst e
            have hiff : x.finalized = x.paid := by
              cases hf : x.finalized <;> cases hp : x.paid
              · rfl
              · have := (hpk.2 hp).1; rw [hf] at this; cases this
              · have := hpk.1 hf (by rw [hd, hn]); rw [hp] at this; cases this
              · rfl
            simp [stakeBack, fateBack0, hn, hst, hiff]
          · have hp : x.paid = false := by
              cases ep : x.paid
              · rfl
              · have := (hpk.2 ep).2; rw [hd, hn] at this; cases this; exact absurd rfl e
            simp [stakeBack, fateBack0, hn, hst, e, hp]

/-- E1 (op 45). In every reachable state, reclaim (which accepts only the declared hash, G19) sends the stake
back exactly when `fateBack` holds. -/
theorem e_reclaim_fate (hi : Inv P s) (hs : s.sessions sid = some x) :
    reclaimBack P s sid x x.dNf = fateBack P s sid x := by
  simp [reclaimBack, fateBack, e_reclaim_fate0 hi hs]

/-- Op 42 against the rule before r3 D1. -/
theorem e_close_fate0 (hi : Inv P s) (hs : s.sessions sid = some x) (hst : x.stmt = some st)
    (hpd : s.nullifiers st.nf = some o) : closeForfeit sid x o = !fateBack0 s sid x := by
  have hd := ((hi.sessOk sid x hs).2.2.2.1 st hst).2.2.2
  have hpk := (hi.paidOk sid x hs).2 st hst
  have hn : s.nullifiers x.dNf = some o := hd ▸ hpd
  by_cases e : o = sid
  · subst e
    have hiff : x.finalized = x.paid := by
      cases hf : x.finalized <;> cases hp : x.paid
      · rfl
      · have := (hpk.2 hp).1; rw [hf] at this; cases this
      · have := hpk.1 hf hpd; rw [hp] at this; cases this
      · rfl
    have hl : x.late = true → x.finalized = false := fun h => ((hi.lateOk o x hs).1 h).1
    cases hlt : x.late <;> cases hp : x.paid <;> simp_all [closeForfeit, fateBack0]
  · have hp : x.paid = false := by
      cases ep : x.paid
      · rfl
      · have := (hpk.2 ep).2; rw [hpd] at this; cases this; exact absurd rfl e
    simp [closeForfeit, fateBack0, hn, hst, e, hp]

/-- E1 (op 42). Close runs only on an attached session whose note has a tombstone; it sends the stake back
exactly when `fateBack` holds. Op 42 does not read the recipient or the pause bit: with a tombstone present, a
finalized session already gets its stake back under the old rule, so the r3 D1 and V7 B2 branches add nothing. -/
theorem e_close_fate (hi : Inv P s) (hs : s.sessions sid = some x) (hst : x.stmt = some st)
    (hpd : s.nullifiers st.nf = some o) : closeForfeit sid x o = !fateBack P s sid x := by
  have h0 := e_close_fate0 hi hs hst hpd
  cases hob : (ownedBack P s x || pauseBack x)
  · simp only [Bool.or_eq_false_iff] at hob
    simp [fateBack, hob, h0]
  · have hf : x.finalized = true := by
      cases e : x.finalized
      · simp [ownedBack, pauseBack, e] at hob
      · rfl
    have hl : x.late = false := by
      cases e : x.late
      · rfl
      · have := ((hi.lateOk sid x hs).1 e).1; rw [hf] at this; cases this
    have hc : closeForfeit sid x o = false := by
      simp [closeForfeit, hl, hf]
    simp only [fateBack, Bool.or_assoc, hob, Bool.or_true, hc, Bool.not_true]

/-- E1, step form. Whatever step removes a live session (only op 42 and op 45 can), the payer's wallet gains
the whole stake balance when `fateBack0` holds and nothing otherwise; the float gains the stake otherwise. -/
theorem e_stake_fate (hi : Inv P s) (h : Step P s op s') (hs : s.sessions sid = some x)
    (hgone : s'.sessions sid = none) :
    s'.bal (.wallet sid.payer) =
        s.bal (.wallet sid.payer) + (if fateBack P s sid x then ((s.bal (.stake sid)).toNat : Int) else 0) ∧
      s'.bal .float = s.bal .float + (s.bal (.sessRent sid)).toNat + swAmt x.p1Open (s.bal (.phase1 sid)) +
        swAmt x.cacheOpen (s.bal (.cache sid)) +
        (if fateBack P s sid x then 0 else ((s.bal (.stake sid)).toNat : Int)) := by
  rcases sess_step h hs with ⟨x', hs', -⟩ | ⟨-, hop⟩
  · simp [hs'] at hgone
  · cases h with
    | close sid' sess st o hs' hst hpd =>
        by_cases e : sid' = sid
        · subst e; rw [hs] at hs'; cases hs'
          have hc := e_close_fate hi hs hst hpd
          cases hf : fateBack P s sid' x <;> simp [hc, hf] <;> omega
        · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hgone
    | reclaim sid' sess signer nfh hs' _ _ _ hbind =>
        by_cases e : sid' = sid
        · subst e; rw [hs] at hs'; cases hs'
          have hc := e_reclaim_fate hi hs
          rw [← hbind] at hc
          cases hf : fateBack P s sid' x <;> simp [hc, hf] <;> omega
        · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hgone
    | idle => simp [hs] at hgone
    | _ => simp at hop

/-- E1, the forfeit cases spelled out: the stake goes to the float iff the session (i) never attached, or (ii)
attached but was born late, or (iii) attached, not late, did not pay, and no other session paid its note. In
case (iii) that covers F-1: the relayed payout failed for any reason (recipient refused, deadline passed,
tree full) and nobody else spent the note. -/
theorem e_forfeit_iff0 (hi : Inv P s) (hs : s.sessions sid = some x) :
    fateBack0 s sid x = false ↔
      (x.stmt = none ∨ x.late = true ∨
        (x.paid = false ∧ ∀ o, s.nullifiers x.dNf = some o → o = sid)) := by
  cases hst : x.stmt with
  | none =>
      have hp := ((hi.paidOk sid x hs).1 hst).2
      simp [fateBack0, hst, hp]
  | some st =>
      cases hl : x.late with
      | true =>
          have hf := ((hi.lateOk sid x hs).1 hl).1
          have hp : x.paid = false := by
            cases ep : x.paid
            · rfl
            · have := (((hi.paidOk sid x hs).2 st hst).2 ep).1; rw [hf] at this; cases this
          simp [fateBack0, hst, hl, hp]
      | false =>
          cases hn : s.nullifiers x.dNf with
          | none => cases hp : x.paid <;> simp [fateBack0, hst, hl, hn, hp]
          | some o => by_cases e : o = sid <;> cases hp : x.paid <;> simp [fateBack0, hst, hl, hn, hp, e]

/-- E1 after r3 D1 and V7 B2: the stake goes to the float iff one of the three cases above holds **and** the
session is not a finalized one that carries op 41's unpayable record **and** not a finalized one that carries op
41's pause record. -/
theorem e_forfeit_iff (hi : Inv P s) (hs : s.sessions sid = some x) :
    fateBack P s sid x = false ↔
      ((x.stmt = none ∨ x.late = true ∨
        (x.paid = false ∧ ∀ o, s.nullifiers x.dNf = some o → o = sid)) ∧ ownedBack P s x = false ∧
        pauseBack x = false) := by
  simp only [fateBack, Bool.or_eq_false_iff, e_forfeit_iff0 hi hs, and_assoc]

/-- An attached session whose note has no tombstone, and that is not covered by r3 D1 or V7 B2 (`ownedBack` and
`pauseBack` false: it did not finalize, or op 41 recorded nothing), forfeits: it cannot be closed (op 42 needs the
tombstone), and a reclaim sends the stake to the float, leaving the payer's wallet unchanged. -/
theorem e_f1_unpaid_attached (hi : Inv P s) (hs : s.sessions sid = some x) (hn : s.nullifiers x.dNf = none)
    (hno : ownedBack P s x = false) (hnp : pauseBack x = false) :
    fateBack P s sid x = false ∧ (∀ s', ¬ (Step P s .close s' ∧ s'.sessions sid = none)) ∧
      ∀ op s', Step P s op s' → s'.sessions sid = none →
        s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) := by
  have hfb : fateBack P s sid x = false :=
    (e_forfeit_iff hi hs).2 ⟨(by
      cases hst : x.stmt with
      | none => exact Or.inl rfl
      | some st =>
          refine Or.inr (Or.inr ⟨?_, fun o h => by rw [hn] at h; cases h⟩)
          cases ep : x.paid
          · rfl
          · have := (((hi.paidOk sid x hs).2 st hst).2 ep).2
            rw [((hi.sessOk sid x hs).2.2.2.1 st hst).2.2.2, hn] at this; cases this), hno, hnp⟩
  refine ⟨hfb, fun s' ⟨h, hgone⟩ => ?_, fun op s' h hgone => by
    have := (e_stake_fate hi h hs hgone).1; simp [hfb] at this; exact this⟩
  cases h with
  | close sid' sess st o hs' hst hpd =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'
        rw [((hi.sessOk sid' x hs).2.2.2.1 st hst).2.2.2, hn] at hpd; cases hpd
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hgone
  | idle => simp [hs] at hgone

/-- What still forfeits after r3 D1: a session that never finalized and whose note nobody paid. The payer did
not finish (op 40) before the session was removed. -/
theorem e_unfinished_forfeits (hi : Inv P s) (hs : s.sessions sid = some x) (hn : s.nullifiers x.dNf = none)
    (hf : x.finalized = false) :
    ∀ op s', Step P s op s' → s'.sessions sid = none →
      s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) :=
  (e_f1_unpaid_attached hi hs hn (by simp [ownedBack, hf]) (by simp [pauseBack, hf])).2.2

/-- The reverse toggle gains nothing. A session without either record whose note nobody paid forfeits, finalized
or not and whoever owns its recipient when it is removed: op 45 does not read the owner (nor the pause byte). -/
theorem e_unrecorded_forfeits (hi : Inv P s) (hs : s.sessions sid = some x) (hn : s.nullifiers x.dNf = none)
    (hu : x.unpayable = false) (hpr : x.pauseRefused = false) :
    ∀ op s', Step P s op s' → s'.sessions sid = none →
      s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) :=
  (e_f1_unpaid_attached hi hs hn (by simp [ownedBack, hu]) (by simp [pauseBack, hpr])).2.2

/-- r3 D1, the rule. A finalized session on which op 41 recorded an unpayable recipient gets its stake back.
Nothing about the present state is read: not the recipient's owner, not the tombstone. -/
theorem e_recorded_back (P : Params) (s : State) (sid : SessId) (hfin : x.finalized = true)
    (hu : x.unpayable = true) : fateBack P s sid x = true := by
  simp [fateBack, ownedBack, hfin, hu]

/-- r3 D1, step form. Whatever step removes such a session (op 42 or op 45, any caller, before or after the
deadline, whoever owns the recipient by then), the payer's wallet gains the whole stake balance. -/
theorem e_recorded_removed_back (hi : Inv P s) (h : Step P s op s') (hs : s.sessions sid = some x)
    (hfin : x.finalized = true) (hu : x.unpayable = true) (hgone : s'.sessions sid = none) :
    s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) + ((s.bal (.stake sid)).toNat : Int) := by
  have := (e_stake_fate hi h hs hgone).1
  rw [e_recorded_back P s sid hfin hu] at this
  simpa using this

/-- The record is permanent. No step clears a session's finalized flag or its unpayable bit: the session keeps
both until the step that removes it. In particular `unassign` (the recipient goes back to System) changes
neither. -/
theorem e_recorded_step (h : Step P s op s') (hs : s.sessions sid = some x)
    (hf : x.finalized = true) (hu : x.unpayable = true) :
    s'.sessions sid = none ∨ ∃ x', s'.sessions sid = some x' ∧ x'.finalized = true ∧ x'.unpayable = true := by
  have keep : ∀ (k : SessId) (v : Option Session), k ≠ sid →
      ∃ x', upd s.sessions k v sid = some x' ∧ x'.finalized = true ∧ x'.unpayable = true :=
    fun k v e => ⟨x, by rw [upd_other _ _ _ _ (Ne.symm e), hs], hf, hu⟩
  cases h with
  | openSession sid' _ _ _ _ _ _ _ _ _ _ _ _ hnone =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hnone; cases hnone
      · exact Or.inr (keep _ _ e)
  | drawRole sid' sess toPhase1 _ hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'
        cases toPhase1 <;> exact Or.inr ⟨_, upd_same _ _ _, hf, hu⟩
      · exact Or.inr (keep _ _ e)
  | attach sid' sess st' hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, hf, hu⟩
      · exact Or.inr (keep _ _ e)
  | finalize sid' sess st' hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, rfl, hu⟩
      · exact Or.inr (keep _ _ e)
  | noteTx sid' sess k hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, hf, hu⟩
      · exact Or.inr (keep _ _ e)
  | payoutRecord sid' sess st' hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, hf, rfl⟩
      · exact Or.inr (keep _ _ e)
  | payoutPauseRecord sid' sess st' hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, hf, hu⟩
      · exact Or.inr (keep _ _ e)
  | payoutExit sid' sess st' r hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, hf, hu⟩
      · exact Or.inr (keep _ _ e)
  | payoutTopup sid' sess st' r hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, hf, hu⟩
      · exact Or.inr (keep _ _ e)
  | close sid' =>
      by_cases e : sid' = sid
      · subst e; exact Or.inl (upd_same _ _ _)
      · exact Or.inr (keep _ _ e)
  | reclaim sid' =>
      by_cases e : sid' = sid
      · subst e; exact Or.inl (upd_same _ _ _)
      · exact Or.inr (keep _ _ e)
  | _ => exact Or.inr ⟨x, hs, hf, hu⟩

/-- r3 D1, along every execution. Take a finalized session carrying the record. On every path, through any
number of `assign` and `unassign` steps on its recipient, it stays live, finalized and recorded until the one
step (op 42 or op 45) that removes it, and that step pays the whole stake balance to the payer. -/
theorem e_recorded_forever (hP : 0 < P.ringLen) (hst2 : Star P s s2) : ∀ x, Reach P s → s.sessions sid = some x →
    x.finalized = true → x.unpayable = true →
    (∃ x', s2.sessions sid = some x' ∧ x'.finalized = true ∧ x'.unpayable = true) ∨
      ∃ a b op, Reach P a ∧ Step P a op b ∧ b.sessions sid = none ∧
        b.bal (.wallet sid.payer) = a.bal (.wallet sid.payer) + ((a.bal (.stake sid)).toNat : Int) := by
  induction hst2 with
  | refl s => intro x _ hs hf hu; exact Or.inl ⟨x, hs, hf, hu⟩
  | step a b c op h _ ih =>
      intro x hr hs hf hu
      rcases e_recorded_step h hs hf hu with hgone | ⟨x', hs', hf', hu'⟩
      · exact Or.inr ⟨a, b, op, hr, h, hgone, e_recorded_removed_back (reach_inv hP hr) h hs hf hu hgone⟩
      · exact ih x' (Reach.step _ _ _ hr h) hs' hf' hu'

/-- r3 D1: the relayer's own step makes the record. A finalized, attached, non-fee-only session inside its
deadline whose recipient the pool program owns: op 41 succeeds, moves no lamports, spends no note, and leaves
the session finalized with the unpayable bit set. V7 B2: provided op 41 has not already recorded a pause refusal
on it (`G_PAUSE_REFUSED`; that session gets its stake back through `pauseBack`) and, for a top-up, the pool is not
paused (op 41 then takes the pause record first). No other party can make this step fail. -/
theorem e_record_fires (hs : s.sessions sid = some x) (hst : x.stmt = some st) (hfin : x.finalized = true)
    (ht : s.slot ≤ x.born + x.deadline) (hk : kindOf P sid.payer st.topup st.recipient ≠ .feeOnly)
    (hown : s.progOwned st.recipient = true) (hpr : x.pauseRefused = false)
    (hnp : st.topup = true → s.paused = false) :
    ∃ s', Step P s .payout s' ∧ ∃ x', s'.sessions sid = some x' ∧ x'.stmt = some st ∧ x'.finalized = true ∧
      x'.unpayable = true ∧ s'.bal = s.bal ∧ s'.nullifiers = s.nullifiers ∧ s'.progOwned = s.progOwned ∧
      s'.slot = s.slot :=
  ⟨_, Step.payoutRecord s sid x st hs hst hfin ht hk hown hpr hnp, _, upd_same _ _ _, hst, hfin, rfl, rfl, rfl, rfl,
    rfl⟩

/-- r3 D1: the payer can still finish. An attached exit session inside its deadline, whose note is unpaid, can
be finalized whoever owns the recipient (op 40 no longer reads the owner), and it stays attached. -/
theorem e_owned_finalize_fires (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some x)
    (hst : x.stmt = some st) (htop : st.topup = false) (hn : s.nullifiers st.nf = none)
    (ht : s.slot ≤ x.born + x.deadline) (hmax : st.amount ≤ s.maxPub) :
    ∃ s', Step P s .finalize s' ∧ ∃ x', s'.sessions sid = some x' ∧ x'.stmt = some st ∧ x'.finalized = true ∧
      x'.paid = x.paid ∧ s'.progOwned = s.progOwned ∧ s'.nullifiers = s.nullifiers ∧ s'.bal = s.bal := by
  have hi := reach_inv hP hr
  have hpay := g_exit_payable hi hs hst htop
  have hk : kindOf P sid.payer st.topup st.recipient ≠ .topUp := by
    unfold kindOf; rw [htop]
    by_cases e1 : st.recipient = P.floatAddr
    · simp [e1]
    · by_cases e2 : st.recipient = sid.payer
      · rw [if_neg (by simp), if_neg e1, if_pos e2]; simp
      · rw [if_neg (by simp), if_neg e1, if_neg e2]; simp
  exact ⟨_, Step.finalize s sid x st hs hst ht hn hmax (by simp only [payable, hk, ite_false]; exact hpay)
      (fun h => by rw [htop] at h; cases h),
    _, upd_same _ _ _, hst, rfl, rfl, rfl, rfl, rfl⟩

/-- F-1 and its toggle variant closed (r3 D1). For a finalized, non-fee-only session inside its deadline: the
recipient's key holder makes the account pool-owned, the relayer's op 41 records it, the key holder hands the
account back to System (so an owner read at reclaim time would see nothing), the clock passes the deadline, and
anyone reclaims. The session is gone and the payer's (relayer's) wallet holds the whole stake balance again.
V7 B2 adds the two preconditions of `e_record_fires` (`hpr`, `hnp`).
With `e_owned_finalize_fires`, a relayer whose session attached in time reaches the finalized state by its own
step; `e_recorded_forever` covers every other interleaving after the record. -/
theorem e_toggle_closed (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some x)
    (hst : x.stmt = some st) (hfin : x.finalized = true) (ht : s.slot ≤ x.born + x.deadline)
    (hk : kindOf P sid.payer st.topup st.recipient ≠ .feeOnly) (hpr : x.pauseRefused = false)
    (hnp : st.topup = true → s.paused = false) (g : Addr) :
    ∃ s1 s2 s3 s4 s5, Step P s .assign s1 ∧ Step P s1 .payout s2 ∧ Step P s2 .assign s3 ∧ Step P s3 .tick s4 ∧
      Step P s4 (.reclaim g) s5 ∧
      s1.progOwned st.recipient = true ∧ s3.progOwned st.recipient = false ∧ s5.sessions sid = none ∧
      s5.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) + ((s.bal (.stake sid)).toNat : Int) := by
  have hi := reach_inv hP hr
  let s1 : State := { s with progOwned := upd s.progOwned st.recipient true }
  have h1 : Step P s .assign s1 := Step.assign s _
  have hs1 : s1.sessions sid = some x := hs
  have hown1 : s1.progOwned st.recipient = true := by simp [s1, upd]
  let x2 : Session := { x with unpayable := true }
  let s2 : State := { s1 with sessions := upd s1.sessions sid (some x2) }
  have h2 : Step P s1 .payout s2 := Step.payoutRecord s1 sid x st hs1 hst hfin ht hk hown1 hpr hnp
  let s3 : State := { s2 with progOwned := upd s2.progOwned st.recipient false }
  have h3 : Step P s2 .assign s3 := Step.unassign s2 _
  let s4 : State := { s3 with slot := s3.slot + P.dlMax + 1 }
  have h4 : Step P s3 .tick s4 := Step.tick s3 s3.now _ (Int.le_refl _) (by omega)
  have hr4 : Reach P s4 :=
    Reach.step _ _ _ (Reach.step _ _ _ (Reach.step _ _ _ (Reach.step _ _ _ hr h1) h2) h3) h4
  have hs4 : s4.sessions sid = some x2 := upd_same _ _ _
  have hlate : x2.born + x2.deadline < s4.slot := by
    have := hi.bornOk sid x hs
    have := (hi.sessOk sid x hs).2.2.1.2
    show x.born + x.deadline < s.slot + P.dlMax + 1
    omega
  obtain ⟨s5, h5, hgone, -⟩ := g3_reclaim_fires hP hr4 hs4 hlate g
  have hw := e_recorded_removed_back (reach_inv hP hr4) h5 hs4 hfin rfl hgone
  exact ⟨s1, s2, s3, s4, s5, h1, h2, h3, h4, h5, hown1, by simp [s3, upd], hgone, hw⟩

/-- The other side: what the relayer controls is enough while the recipient is not owned. A finalized,
attached, relayed or direct session inside its deadline, whose note is unpaid, can always be paid once the
active tree can take the change leaf and the pool tracks the amount (both outside the relayer's control:
`tracked ≥ amount` is STARK soundness; room is the V7 rollover rule `canPush`, kept by anyone calling op 65);
the fee goes to `feeSink` (the wallet or the Float, whatever state the fee wallet is in: never a refusal, c9128a8). After that payout the stake comes back on op 42 and op 45. -/
theorem e_honest_payout_fires (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some x)
    (hst : x.stmt = some st) (hk : kindOf P sid.payer st.topup st.recipient = .relayed ∨
      kindOf P sid.payer st.topup st.recipient = .direct)
    (hfin : x.finalized = true) (hn : s.nullifiers st.nf = none) (ht : s.slot ≤ x.born + x.deadline)
    (hmax : st.amount ≤ s.maxPub) (hown : s.progOwned st.recipient = false) (r : Nat) (hrr : r ≤ P.rent33)
    (t : Tree) (htree : s.trees s.active = some t ∧ canPush t) (htr : st.amount ≤ s.tracked) :
    ∃ s', Step P s .payout s' ∧ ∃ x', s'.sessions sid = some x' ∧ x'.paid = true ∧ fateBack P s' sid x' = true := by
  have hi := reach_inv hP hr
  have htop : st.topup = false := by
    rcases hk with h | h <;> (cases e : st.topup <;> simp [kindOf, e] at h ⊢)
  obtain ⟨hpos, hpay⟩ := g_exit_payable hi hs hst htop
  have hfee : kindOf P sid.payer st.topup st.recipient = .relayed → kExit P sid x st r + x.charged ≤ st.amount :=
    fun h => g_exit_cost_ok hi hs hst h hrr
  have hpool : (P.poolRent : Int) + st.amount ≤ s.bal .pool := by
    have := hi.ledger; have := hi.giftNN; omega
  -- V7 B2: an exit session never carries the pause record (`pause_ok`: only top-ups do), so `G_PAUSE_REFUSED`
  -- cannot refuse it, and the payout reads no pause byte.
  have hpr : x.pauseRefused = false := by
    cases e : x.pauseRefused
    · rfl
    · obtain ⟨-, -, st', hst', htop'⟩ := pause_ok hP hr sid x hs e
      rw [hst] at hst'; cases hst'; rw [htop] at htop'; cases htop'
  refine ⟨_, Step.payoutExit s sid x st r hs hst hfin htop hn ht hmax hpay hrr hfee t htree hpool htr hpos
    (fun _ => hown) hpr _ (feeSink_ok _ _ _ _) rfl, _, upd_same _ _ _, rfl, by simp [fateBack, fateBack0]⟩

/-! ## V7 B2: a top-up payout refused by the pause returns the stake

The coordinator's 12-10 rule ("users must not pay for our pause"): op 41 on a top-up while paused records
`pauseRefused` instead of paying (`Step.payoutPauseRecord`), and op 45 returns the stake on that record
(`pauseBack`). The theorems below are the r3 D1 set restated for the pause bit, plus the two limits the record
cannot cross: it never undoes a late-birth forfeit and it is never set on a session that paid. -/

/-- The rule: the stake comes back through the pause branch exactly when the session finalized and carries the
record. In every reachable state the record implies finalized (`pause_ok`), so there the branch is the bit. -/
theorem e_pause_back_only (P : Params) (s : State) (sid : SessId) (x : Session) :
    fateBack P s sid x = true ↔
      fateBack0 s sid x = true ∨ ownedBack P s x = true ∨ (x.finalized = true ∧ x.pauseRefused = true) := by
  simp [fateBack, pauseBack, Bool.or_eq_true, or_assoc]

theorem e_pause_back_is_bit (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some x) :
    pauseBack x = x.pauseRefused := by
  cases e : x.pauseRefused
  · simp [pauseBack, e]
  · simp [pauseBack, e, (pause_ok hP hr sid x hs e).1]

/-- A finalized session carrying the pause record gets its stake back, whatever the state: tombstone, pause byte
or recipient owner. -/
theorem e_pause_back (P : Params) (s : State) (sid : SessId) (hfin : x.finalized = true)
    (hp : x.pauseRefused = true) : fateBack P s sid x = true := by
  simp [fateBack, pauseBack, hfin, hp]

/-- Step form: whatever step removes such a session (op 42 or op 45, any caller, paused or not), the payer's
wallet gains the whole stake balance. -/
theorem e_pause_removed_back (hi : Inv P s) (h : Step P s op s') (hs : s.sessions sid = some x)
    (hfin : x.finalized = true) (hp : x.pauseRefused = true) (hgone : s'.sessions sid = none) :
    s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) + ((s.bal (.stake sid)).toNat : Int) := by
  have := (e_stake_fate hi h hs hgone).1
  rw [e_pause_back P s sid hfin hp] at this
  simpa using this

/-- The record cannot undo a forfeit: a session carrying it is not late (it finalized, and op 40 never finalizes
a late session) and never paid (op 41 leaves a session that paid alone, V7-B2-L1). -/
theorem e_pause_not_late (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some x)
    (hp : x.pauseRefused = true) : x.late = false ∧ x.paid = false := by
  obtain ⟨hf, hpaid, -⟩ := pause_ok hP hr sid x hs hp
  refine ⟨?_, hpaid⟩
  cases e : x.late
  · rfl
  · have := (((reach_inv hP hr).lateOk sid x hs).1 e).1; rw [hf] at this; cases this

/-- The record is permanent: no step clears it (or the finalized flag) while the session lives. Unpausing changes
nothing. -/
theorem e_pause_step (h : Step P s op s') (hs : s.sessions sid = some x)
    (hf : x.finalized = true) (hp : x.pauseRefused = true) :
    s'.sessions sid = none ∨ ∃ x', s'.sessions sid = some x' ∧ x'.finalized = true ∧ x'.pauseRefused = true := by
  have keep : ∀ (k : SessId) (v : Option Session), k ≠ sid →
      ∃ x', upd s.sessions k v sid = some x' ∧ x'.finalized = true ∧ x'.pauseRefused = true :=
    fun k v e => ⟨x, by rw [upd_other _ _ _ _ (Ne.symm e), hs], hf, hp⟩
  cases h with
  | openSession sid' _ _ _ _ _ _ _ _ _ _ _ _ hnone =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hnone; cases hnone
      · exact Or.inr (keep _ _ e)
  | drawRole sid' sess toPhase1 _ hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'
        cases toPhase1 <;> exact Or.inr ⟨_, upd_same _ _ _, hf, hp⟩
      · exact Or.inr (keep _ _ e)
  | attach sid' sess st' hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, hf, hp⟩
      · exact Or.inr (keep _ _ e)
  | finalize sid' sess st' hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, rfl, hp⟩
      · exact Or.inr (keep _ _ e)
  | noteTx sid' sess k hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, hf, hp⟩
      · exact Or.inr (keep _ _ e)
  | payoutRecord sid' sess st' hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, hf, hp⟩
      · exact Or.inr (keep _ _ e)
  | payoutPauseRecord sid' sess st' hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, hf, rfl⟩
      · exact Or.inr (keep _ _ e)
  | payoutExit sid' sess st' r hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, hf, hp⟩
      · exact Or.inr (keep _ _ e)
  | payoutTopup sid' sess st' r hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inr ⟨_, upd_same _ _ _, hf, hp⟩
      · exact Or.inr (keep _ _ e)
  | close sid' =>
      by_cases e : sid' = sid
      · subst e; exact Or.inl (upd_same _ _ _)
      · exact Or.inr (keep _ _ e)
  | reclaim sid' =>
      by_cases e : sid' = sid
      · subst e; exact Or.inl (upd_same _ _ _)
      · exact Or.inr (keep _ _ e)
  | _ => exact Or.inr ⟨x, hs, hf, hp⟩

/-- Along every execution (any number of pause, unpause, op 41 retries, ticks): a session carrying the record
stays live, finalized, recorded and unpaid until the one step that removes it, and that step pays the whole stake
balance to the payer. -/
theorem e_pause_forever (hP : 0 < P.ringLen) (hst2 : Star P s s2) : ∀ x, Reach P s → s.sessions sid = some x →
    x.pauseRefused = true →
    (∃ x', s2.sessions sid = some x' ∧ x'.finalized = true ∧ x'.pauseRefused = true ∧ x'.paid = false) ∨
      ∃ a b op, Reach P a ∧ Step P a op b ∧ b.sessions sid = none ∧
        b.bal (.wallet sid.payer) = a.bal (.wallet sid.payer) + ((a.bal (.stake sid)).toNat : Int) := by
  induction hst2 with
  | refl s =>
      intro x hr hs hp
      obtain ⟨hf, hpaid, -⟩ := pause_ok hP hr sid x hs hp
      exact Or.inl ⟨x, hs, hf, hp, hpaid⟩
  | step a b c op h _ ih =>
      intro x hr hs hp
      have hf := (pause_ok hP hr sid x hs hp).1
      rcases e_pause_step h hs hf hp with hgone | ⟨x', hs', -, hp'⟩
      · exact Or.inr ⟨a, b, op, hr, h, hgone, e_pause_removed_back (reach_inv hP hr) h hs hf hp hgone⟩
      · exact ih x' (Reach.step _ _ _ hr h) hs' hp'

/-- The whole V7 B2 path, end to end. A finalized top-up session inside its deadline whose note it has not paid:
governance pauses, the payer's op 41 records the refusal, governance unpauses, the clock passes the deadline, and
anyone reclaims. The session is gone and the payer's wallet holds the whole stake balance again. -/
theorem e_pause_closed (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some x)
    (hst : x.stmt = some st) (hfin : x.finalized = true) (htop : st.topup = true)
    (ht : s.slot ≤ x.born + x.deadline) (hmax : st.amount ≤ s.maxPub) (hpr : x.pauseRefused = false)
    (hnp : s.nullifiers st.nf ≠ some sid) (g : Addr) :
    ∃ s1 s2 s3 s4 s5, Step P s .setPause s1 ∧ Step P s1 .payout s2 ∧ Step P s2 .setPause s3 ∧
      Step P s3 .tick s4 ∧ Step P s4 (.reclaim g) s5 ∧
      s1.paused = true ∧ s3.paused = false ∧ s5.sessions sid = none ∧
      s5.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) + ((s.bal (.stake sid)).toNat : Int) := by
  have hi := reach_inv hP hr
  obtain ⟨-, hcost, -, hdecl, -⟩ := hi.sessOk sid x hs
  have hd := hdecl st hst
  have hrcp : st.recipient = sid.payer := by
    have hb := hcost; unfold birthOk kindOf at hb; rw [← hd.1, htop] at hb; simp at hb; rw [hd.2.1]; exact hb.1
  have hpay : 0 < st.amount + x.charged := by
    have hb := hcost; unfold birthOk kindOf at hb; rw [← hd.1, htop] at hb; simp at hb; rw [hd.2.2.1]; exact hb.2
  let s1 : State := { s with paused := true }
  have h1 : Step P s .setPause s1 := Step.setPaused s s.gov true rfl
  let x2 : Session := { x with pauseRefused := true }
  let s2 : State := { s1 with sessions := upd s1.sessions sid (some x2) }
  have h2 : Step P s1 .payout s2 :=
    Step.payoutPauseRecord s1 sid x st hs hst hfin htop ht hmax hrcp hpay hpr rfl hnp
  let s3 : State := { s2 with paused := false }
  have h3 : Step P s2 .setPause s3 := Step.setPaused s2 s2.gov false rfl
  let s4 : State := { s3 with slot := s3.slot + P.dlMax + 1 }
  have h4 : Step P s3 .tick s4 := Step.tick s3 s3.now _ (Int.le_refl _) (by omega)
  have hr4 : Reach P s4 :=
    Reach.step _ _ _ (Reach.step _ _ _ (Reach.step _ _ _ (Reach.step _ _ _ hr h1) h2) h3) h4
  have hs4 : s4.sessions sid = some x2 := upd_same _ _ _
  have hlate : x2.born + x2.deadline < s4.slot := by
    have := hi.bornOk sid x hs
    have := (hi.sessOk sid x hs).2.2.1.2
    show x.born + x.deadline < s.slot + P.dlMax + 1
    omega
  obtain ⟨s5, h5, hgone, -⟩ := g3_reclaim_fires hP hr4 hs4 hlate g
  have hw := e_pause_removed_back (reach_inv hP hr4) h5 hs4 hfin rfl hgone
  exact ⟨s1, s2, s3, s4, s5, h1, h2, h3, h4, h5, rfl, rfl, hgone, hw⟩

end LeanPool
