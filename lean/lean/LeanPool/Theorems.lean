import LeanPool.Invariants
/-!
# The properties (a)–(g), the G-fix theorems, the fee rule and the move slot

Each theorem is about one step from a state satisfying `Inv`, or about every reachable state through
`reach_inv`. `hP : 0 < P.ringLen` is the only side condition (256 in the Rust).
-/
namespace LeanPool

variable {P : Params}

/-! ## (b) lamport conservation -/

theorem step_transfers (h : Step P s op s') : ∃ ts : List Xfer, s'.bal = applyAll s.bal ts := by
  cases h <;> first | exact ⟨[], rfl⟩ | exact ⟨_, rfl⟩

/-- (b) Every operation only moves lamports between accounts, K and the contribution included: over any
duplicate-free list of accounts that contains both ends of each transfer, the total is unchanged, and an
account no transfer names keeps its balance. -/
theorem b_conservation (h : Step P s op s') :
    ∃ ts : List Xfer, s'.bal = applyAll s.bal ts ∧
      (∀ L : List Acct, L.Nodup → (∀ t ∈ ts, t.src ∈ L ∧ t.dst ∈ L) → sumOver L s'.bal = sumOver L s.bal) ∧
      (∀ a, (∀ t ∈ ts, t.src ≠ a ∧ t.dst ≠ a) → s'.bal a = s.bal a) := by
  obtain ⟨ts, hts⟩ := step_transfers h
  refine ⟨ts, hts, fun L hL hc => ?_, fun a ha => ?_⟩
  · rw [hts]; exact sumOver_applyAll L hL s.bal ts hc
  · rw [hts]; exact applyAll_frame s.bal ts a ha

/-- (b, pool side) The pool holds its rent plus the tracked deposits (in − out) plus untracked credits
(donations, governance moves aimed at the pool), and never less than rent + tracked. -/
theorem b_pool_ledger (hP : 0 < P.ringLen) (h : Reach P s) :
    s.bal .pool = P.poolRent + s.gIn - s.gOut + s.gift ∧ (s.tracked : Int) = s.gIn - s.gOut ∧
      (P.poolRent : Int) + s.tracked ≤ s.bal .pool := by
  have hi := reach_inv hP h
  have := hi.ledger; have := hi.giftNN; have := hi.trk
  exact ⟨by omega, by omega, by omega⟩

/-- (b) The in/out counters move only on deposit and exit operations; the untracked surplus only on a
donation or a governance activation. -/
theorem b_flow_ops (h : Step P s op s') :
    (s'.gIn ≠ s.gIn → op = .deposit ∨ op = .payout) ∧
    (s'.gOut ≠ s.gOut → op = .refund ∨ op = .payout) ∧
    (s'.gift ≠ s.gift → op = .donate ∨ op = .moveActivate) := by
  cases h <;> simp

/-! ## (a) no nullifier pays twice -/

/-- (a) Along any execution the consumed nullifiers are pairwise distinct. -/
theorem a_paid_nodup (hP : 0 < P.ringLen) (h : Reach P s) : s.paidLog.Nodup :=
  (reach_inv hP h).paidNd

/-- (a) The consumed-nullifier log changes only at a payout, by one nullifier that had no tombstone. -/
theorem a_log_only_payout (hi : Inv P s) (h : Step P s op s') (hne : s'.paidLog ≠ s.paidLog) :
    op = .payout ∧ ∃ nf, s.nullifiers nf = none ∧ nf ∉ s.paidLog ∧ s'.paidLog = nf :: s.paidLog ∧
      (s'.nullifiers nf).isSome := by
  have notin : ∀ nf, s.nullifiers nf = none → nf ∉ s.paidLog := fun nf hn hm => by
    have := (hi.nfLog nf).1 hm; simp [hn] at this
  cases h with
  | payoutExit sid sess st r _ _ _ _ hnf => exact ⟨rfl, st.nf, hnf, notin _ hnf, rfl, by simp⟩
  | payoutTopup sid sess st r _ _ _ _ hnf => exact ⟨rfl, st.nf, hnf, notin _ hnf, rfl, by simp⟩
  | _ => exact absurd rfl hne

/-- (a) Every debit of the pool is a payout that consumes a fresh nullifier, the exact refund of a pending
deposit, or the op-62 sweep of the untracked surplus, which leaves exactly rent + tracked deposits. -/
theorem a_pool_debit (hi : Inv P s) (h : Step P s op s') (hlt : s'.bal .pool < s.bal .pool) :
    (op = .payout ∧ ∃ nf, nf ∉ s.paidLog ∧ s'.paidLog = nf :: s.paidLog ∧ (s'.nullifiers nf).isSome) ∨
    (op = .refund ∧ ∃ l p, s.pendings l = some p ∧ s'.pendings l = none ∧
      s'.bal .pool = s.bal .pool - p.amount) ∨
    (op = .moveActivate ∧ s'.tracked = s.tracked ∧ s'.bal .pool = P.poolRent + s.tracked) := by
  have notin : ∀ nf, s.nullifiers nf = none → nf ∉ s.paidLog := fun nf hn hm => by
    have := (hi.nfLog nf).1 hm; simp [hn] at this
  have hl := hi.ledger
  have hg := hi.giftNN
  cases h with
  | payoutExit sid sess st r _ _ _ _ hnf => exact Or.inl ⟨rfl, st.nf, notin _ hnf, rfl, by simp⟩
  | payoutTopup sid sess st r _ _ _ _ hnf => exact Or.inl ⟨rfl, st.nf, notin _ hnf, rfl, by simp⟩
  | refund leaf p hp => exact Or.inr (Or.inl ⟨rfl, leaf, p, hp, by simp, by simp <;> omega⟩)
  | refundRelay leaf p rl extra hp => exact Or.inr (Or.inl ⟨rfl, leaf, p, hp, by simp, by simp <;> omega⟩)
  | moveActivate62 signer m _ hm _ _ _ hdp =>
      exact Or.inr (Or.inr ⟨rfl, rfl, by simp [Ne.symm hdp]; omega⟩)
  | drawRole sid sess toPhase1 => cases toPhase1 <;> simp at hlt
  | reclaim sid sess signer nfh =>
      by_cases hb : reclaimBack P s sid sess nfh = true <;> simp [hb] at hlt
  | close sid sess st o =>
      by_cases hb : closeForfeit sid sess o = true <;> simp [hb] at hlt
  | moveActivate51 signer m =>
      by_cases hd : m.dest = .pool
      · rw [hd] at hlt; simp at hlt <;> omega
      · simp [Ne.symm hd] at hlt
  | moveActivate61 signer m =>
      by_cases hd : m.dest = .pool
      · rw [hd] at hlt; simp at hlt <;> omega
      · simp [Ne.symm hd] at hlt
  | donate src dst amt =>
      by_cases hd : dst = .pool
      · rw [hd] at hlt; simp at hlt <;> omega
      · simp [Ne.symm hd] at hlt
  | idle => exact absurd hlt (Int.lt_irrefl _)
  | _ => (try simp at hlt) <;> omega

/-! ## (c) a payout needs a session pinned to a root that was in the ring at birth -/

/-- (c) A payout that consumes a nullifier comes from a session whose verified statement's root is the
pinned root, and that root was one of the last `ringLen` (= 256) roots of the session's own tree (V7: any tree,
sealed or not, op 43 a[7]) as it stood when the session was born; that tree then is a prefix of the same tree
today. The session is finalized and inside its deadline. -/
theorem c_payout_pinned (hi : Inv P s) (h : Step P s .payout s') (hpaid : s'.paidLog ≠ s.paidLog) :
    ∃ sid sess st, s.sessions sid = some sess ∧ sess.stmt = some st ∧ s'.paidLog = st.nf :: s.paidLog ∧
      P.verify st ∧ st.root = sess.root ∧
      sess.root ∈ (history P sess.birthLeaves).take P.ringLen ∧
      (∃ t, s.trees sess.tree = some t ∧ sess.birthLeaves <:+ t.leaves) ∧
      sess.finalized = true ∧ s.slot ≤ sess.born + sess.deadline := by
  cases h with
  | payoutExit sid sess st r hs hst hfin _ _ ht =>
      obtain ⟨hr, hb, hsuf⟩ := hi.sessRing sid sess hs
      obtain ⟨hroot, hv⟩ := hi.attached sid sess hs st hst
      exact ⟨sid, sess, st, hs, hst, rfl, hv, hroot, hb ▸ hr, hsuf, hfin, ht⟩
  | payoutTopup sid sess st r hs hst hfin _ _ ht =>
      obtain ⟨hr, hb, hsuf⟩ := hi.sessRing sid sess hs
      obtain ⟨hroot, hv⟩ := hi.attached sid sess hs st hst
      exact ⟨sid, sess, st, hs, hst, rfl, hv, hroot, hb ▸ hr, hsuf, hfin, ht⟩
  | payoutRecord => exact absurd rfl hpaid
  | payoutPauseRecord => exact absurd rfl hpaid
  | idle => exact absurd rfl hpaid

/-- Each tree's ring really is the last `ringLen` roots of that tree's leaves: every tree, every reachable state
(V7 rollover: T-RING for every tree, sealed or not). -/
theorem c_ring_is_history (hP : 0 < P.ringLen) (h : Reach P s) (hk : s.trees k = some t) :
    t.ring = (history P t.leaves).take P.ringLen ∧ t.ring.length ≤ P.ringLen := by
  have := (reach_inv hP h).ring k t hk
  exact ⟨this, this ▸ List.length_take_le _ _⟩

/-! ## (d) governance never moves reserved float -/

/-- (d) In every reachable state the float covers its rent floor plus every open session's reservation. -/
theorem d_float_covers_reserve (hP : 0 < P.ringLen) (h : Reach P s) :
    (P.floorF : Int) + s.reserved ≤ s.bal .float :=
  (reach_inv hP h).float

/-- (d) A governance operation (51, 60, 61, 62 and their schedule/cancel actions) leaves the reservation
and the fronted counter unchanged and leaves the float holding at least floor + reserved. -/
theorem d_gov_keeps_reserve (hi : Inv P s) (h : Step P s op s') (hg : isGov op = true) :
    s'.reserved = s.reserved ∧ s'.outstanding = s.outstanding ∧ (P.floorF : Int) + s.reserved ≤ s'.bal .float := by
  have hf := float_step hi h
  cases h <;> simp [isGov] at hg <;> exact ⟨rfl, rfl, hf⟩

/-- (d) The whole-surplus migration (op 62) runs only when no session holds a reservation or fronted rent. -/
theorem d_migrate_only_idle (h : Step P s .moveActivate s') (h62 : ∀ m, s.move = some m → m.kind = 62)
    (hfire : s'.move ≠ s.move) : s.reserved = 0 ∧ s.outstanding = 0 := by
  cases h with
  | moveActivate51 signer m _ hm hk => have := h62 m hm; omega
  | moveActivate61 signer m _ hm hk => have := h62 m hm; omega
  | moveActivate62 signer m _ _ _ _ _ _ hres hout => exact ⟨hres, hout⟩
  | idle => exact absurd rfl hfire

/-! ## (e) the float moves out only through session fronting or timelocked governance -/

/-- (e) Every debit of the float is one of:
* session fronting (op 43): the lamports go to that session's own accounts and the fronted counter grows by
  the same amount;
* a governance activation (ops 51, 61, 62), only after `now ≥ scheduled + 48 h`, keeping floor + reserved;
  op 51 also keeps the contributions and does not touch the contribution counter (G4 fix). -/
theorem e_float_debit (hi : Inv P s) (h : Step P s op s') (hlt : s'.bal .float < s.bal .float) :
    (∃ sid amt, ∃ dst : Acct, (op = .openSession ∨ op = .drawRole) ∧
        (dst = .sessRent sid ∨ dst = .phase1 sid ∨ dst = .cache sid) ∧
        s'.bal = applyAll s.bal [⟨.float, dst, amt⟩] ∧ s'.outstanding = s.outstanding + amt) ∨
    (op = .moveActivate ∧ ∃ m, s.move = some m ∧ m.schedAt + P.timelock ≤ s.now ∧
        (P.floorF : Int) + s.reserved ≤ s'.bal .float ∧
        (m.kind = 51 → s'.contrib = s.contrib ∧ (P.floorF : Int) + s.reserved + s.contrib ≤ s'.bal .float)) := by
  have hf := float_step hi h
  cases h with
  | openSession sid root short rest =>
      exact Or.inl ⟨sid, short, .sessRent sid, Or.inl rfl, Or.inl rfl, rfl, rfl⟩
  | drawRole sid sess toPhase1 amt =>
      cases toPhase1
      · exact Or.inl ⟨sid, amt, .cache sid, Or.inr rfl, Or.inr (Or.inr rfl), rfl, rfl⟩
      · exact Or.inl ⟨sid, amt, .phase1 sid, Or.inr rfl, Or.inr (Or.inl rfl), rfl, rfl⟩
  | moveActivate51 signer m _ hm hk _ hnow _ hkeep =>
      have := hi.moveOk m hm
      have hd := this.2.2
      refine Or.inr ⟨rfl, m, hm, by omega, hf, fun _ => ⟨rfl, ?_⟩⟩
      simp [Ne.symm hd]; omega
  | moveActivate61 signer m _ hm hk _ hnow =>
      have := hi.moveOk m hm
      exact Or.inr ⟨rfl, m, hm, by omega, hf, fun h => by omega⟩
  | moveActivate62 signer m _ hm hk _ hnow =>
      have := hi.moveOk m hm
      exact Or.inr ⟨rfl, m, hm, by omega, hf, fun h => by omega⟩
  | payoutExit sid sess st r =>
      by_cases ha : 0 < st.amount <;> simp [ha] at hlt <;> omega
  | reclaim sid sess signer nfh =>
      by_cases hb : reclaimBack P s sid sess nfh = true <;> simp [hb] at hlt <;> omega
  | close sid sess st o =>
      by_cases hb : closeForfeit sid sess o = true <;> simp [hb] at hlt <;> omega
  | donate src dst amt =>
      by_cases hd : dst = .float
      · rw [hd] at hlt; simp at hlt <;> omega
      · simp [Ne.symm hd] at hlt
  | idle => exact absurd hlt (Int.lt_irrefl _)
  | _ => (try simp at hlt) <;> omega

/-- (e) The contribution counter only falls through a timelocked governance move (61, or 62 with no session). -/
theorem e_contrib_debit (hi : Inv P s) (h : Step P s op s') (hlt : s'.contrib < s.contrib) :
    op = .moveActivate ∧ ∃ m, s.move = some m ∧ m.schedAt + P.timelock ≤ s.now ∧
      (m.kind = 61 ∨ (m.kind = 62 ∧ s.reserved = 0 ∧ s.outstanding = 0)) := by
  cases h with
  | moveActivate61 signer m _ hm hk _ hnow =>
      have := hi.moveOk m hm
      exact ⟨rfl, m, hm, by omega, Or.inl hk⟩
  | moveActivate62 signer m _ hm hk _ hnow _ hres hout =>
      have := hi.moveOk m hm
      exact ⟨rfl, m, hm, by omega, Or.inr ⟨hk, hres, hout⟩⟩
  | payoutExit sid sess st r =>
      by_cases ha : 0 < st.amount <;> simp [ha] at hlt <;> omega
  | idle => exact absurd hlt (Nat.lt_irrefl _)
  | _ => (try simp at hlt) <;> omega

/-! ## (f) deposits -/

/-- (f) A deposit that changes the pool takes exactly `amount`, stores the leaf `commit(pre, amount)` the
program computed from that same amount, and that leaf was never paid for before. -/
theorem f_deposit_bind (hi : Inv P s) (h : Step P s .deposit s') (hne : s'.bal .pool ≠ s.bal .pool) :
    ∃ (payer : Addr) (pre : Pre) (amount : Nat) (p : Pending), s'.bal .pool = s.bal .pool + (amount : Int) ∧
      s'.pendings (P.commit pre amount) = some p ∧ p.amount = amount ∧ p.payer = payer ∧ p.pre = pre ∧
      P.commit pre amount ∉ s.depLog.map Prod.fst ∧
      s'.depLog = (P.commit pre amount, amount) :: s.depLog ∧ s'.gIn = s.gIn + amount ∧
      s'.tracked = s.tracked + amount := by
  have fresh : ∀ pre amount, s.seen (P.commit pre amount) = none → P.commit pre amount ∉ s.depLog.map Prod.fst := by
    intro pre amount hseen hm
    obtain ⟨⟨l, a⟩, hm', hl⟩ := List.mem_map.1 hm
    simp at hl; subst hl
    have := hi.depSeen _ _ hm'
    simp [hseen] at this
  cases h with
  | depositSelf payer pre amount claimed r1 r2 _ _ _ hseen =>
      exact ⟨payer, pre, amount, ⟨amount, payer, pre, none, 0, s.cfgContrib, 0, r1, r2⟩, by simp <;> omega, by simp, rfl, rfl, rfl,
        fresh pre amount hseen, rfl, rfl, rfl⟩
  | depositRelay payer relayer pre amount claimed r1 r2 u0 _ _ _ _ _ _ hseen =>
      exact ⟨payer, pre, amount, ⟨amount, payer, pre, some relayer, u0, s.cfgContrib, ceiling P, r1, r2⟩,
        by simp <;> omega, by simp, rfl, rfl, rfl, fresh pre amount hseen, rfl, rfl, rfl⟩
  | depositLegacy => exfalso; apply hne; simp
  | idle => exact absurd rfl hne

/-- (f) A retried deposit never pays twice: over any execution each leaf is paid for at most once. -/
theorem f_deposit_once (hP : 0 < P.ringLen) (h : Reach P s) : (s.depLog.map Prod.fst).Nodup :=
  (reach_inv hP h).depNd

/-- (f) Op 55 appends only a leaf that a deposit stored, equal to `commit(pre, amount)` for the amount the
pool received, and consumes that pending record. -/
theorem f_append_bound (hi : Inv P s) (h : Step P s .append s') (hne : s'.leaves ≠ s.leaves) :
    ∃ l p, s'.leaves = l :: s.leaves ∧ s.pendings l = some p ∧ l = P.commit p.pre p.amount ∧
      (l, p.amount) ∈ s.depLog ∧ s'.pendings l = none := by
  cases h with
  | append leaf p hp =>
      obtain ⟨h1, h2⟩ := hi.pendOk leaf p hp
      exact ⟨leaf, p, rfl, hp, h1, h2, by simp⟩
  | appendRelay leaf p rl add hp =>
      obtain ⟨h1, h2⟩ := hi.pendOk leaf p hp
      exact ⟨leaf, p, rfl, hp, h1, h2, by simp⟩
  | idle => exact absurd rfl hne

/-- (f) Every new leaf is either a stored deposit leaf (op 55) or the change note of a verified statement (op 41). -/
theorem f_leaf_sources (hi : Inv P s) (h : Step P s op s') (hne : s'.leaves ≠ s.leaves) :
    (op = .append ∧ ∃ l p, s'.leaves = l :: s.leaves ∧ s.pendings l = some p ∧ l = P.commit p.pre p.amount) ∨
    (op = .payout ∧ ∃ sid sess st, s.sessions sid = some sess ∧ sess.stmt = some st ∧ P.verify st ∧
      s'.leaves = st.cOut :: s.leaves) := by
  cases h with
  | append leaf p hp => exact Or.inl ⟨rfl, leaf, p, rfl, hp, (hi.pendOk leaf p hp).1⟩
  | appendRelay leaf p rl add hp => exact Or.inl ⟨rfl, leaf, p, rfl, hp, (hi.pendOk leaf p hp).1⟩
  | payoutExit sid sess st r hs hst =>
      exact Or.inr ⟨rfl, sid, sess, st, hs, hst, (hi.attached sid sess hs st hst).2, rfl⟩
  | payoutTopup sid sess st r hs hst =>
      exact Or.inr ⟨rfl, sid, sess, st, hs, hst, (hi.attached sid sess hs st hst).2, rfl⟩
  | idle => exact absurd rfl hne
  | _ => exact absurd rfl hne

/-! ## (g) fees: K, the contribution, and the relayer's net -/

theorem exitSig_le (P : Params) (sess : Session) : exitSig P sess ≤ P.baseFee * sess.cap :=
  Nat.mul_le_mul_left _ (Nat.min_le_right _ _)

theorem depSig_le (P : Params) (u : Nat) : depSig P u ≤ P.baseFee * P.maxDepTx :=
  Nat.mul_le_mul_left _ (Nat.min_le_right _ _)

/-- Deposit K never exceeds the escrowed budget: the op-55 check `k <= budget` cannot fail. -/
theorem kDep_le_ceiling (P : Params) (u : Nat) : kDep P u ≤ ceiling P := by
  have := depSig_le P u; unfold kDep ceiling; omega

/-- (g) An exit splits the amount the pool releases exactly: recipient + K + float = exit amount (P3a/P3b).
A relayed exit pays the session payer K = r + `5000 · min(txc + close, cap)`, so the payer's net on this
instruction is the counted fees, ≥ 0. A direct exit pays K = 0 and the recipient is the payer. A fee-only
spend pays the recipient nothing, K clamped to what the amount leaves after the fee, and the rest to the
float. -/
theorem g_exit_split (h : Step P s .payout s') (hout : s'.gOut ≠ s.gOut) :
    ∃ sid sess st r sink, s.sessions sid = some sess ∧ sess.stmt = some st ∧ st.topup = false ∧ 0 < st.amount ∧
      r ≤ P.rent33 ∧
      toRecip P sid sess st r + kExit P sid sess st r + toFloat P sid sess st r = st.amount ∧
      kExit P sid sess st r + sess.charged ≤ st.amount ∧
      s'.bal .pool = s.bal .pool - st.amount ∧
      feeOk41 s sink ∧
      (s.feeDest ≠ some st.recipient → s.feeDest ≠ some sid.payer →
        s'.bal sink = s.bal sink + toFloat P sid sess st r) ∧
      s'.contrib = s.contrib + feeC sink (toFloat P sid sess st r) ∧
      s'.tracked = s.tracked - st.amount ∧
      (kindOf P sid.payer st.topup st.recipient = .relayed →
        kExit P sid sess st r = r + exitSig P sess ∧
        toFloat P sid sess st r = sess.charged ∧
        (s.feeDest ≠ some st.recipient →
          s'.bal (.wallet st.recipient) = s.bal (.wallet st.recipient) + ((st.amount - sess.charged - kExit P sid sess st r : Nat) : Int)) ∧
        (s.feeDest ≠ some sid.payer →
          s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) + (exitSig P sess : Int))) ∧
      (kindOf P sid.payer st.topup st.recipient = .direct →
        kExit P sid sess st r = 0 ∧ st.recipient = sid.payer ∧
        (s.feeDest ≠ some sid.payer →
          s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) - r + ((st.amount - sess.charged : Nat) : Int))) ∧
      (kindOf P sid.payer st.topup st.recipient = .feeOnly →
        st.recipient = P.floatAddr ∧ toRecip P sid sess st r = 0 ∧
        kExit P sid sess st r = min (r + exitSig P sess) (st.amount - sess.charged) ∧
        toFloat P sid sess st r = st.amount - kExit P sid sess st r) := by
  cases h with
  | payoutExit sid sess st r hs hst _ htop _ _ _ hpay hr hfee _ _ _ _ hpos _ _ sink hsink =>
      have hsp := exit_split P sid sess st r hpay hfee
      have hsp' := feeOk41_ne_pool hsink
      -- the fee sink is the Float or the fee wallet; neither is the recipient or the payer under the premises
      have hsr : s.feeDest ≠ some st.recipient → sink ≠ .wallet st.recipient := fun h e => by
        rcases feeOk41_cases hsink with h1 | ⟨w, hw, h1⟩ <;> rw [h1] at e <;> simp at e; subst e; exact h hw
      have hspy : s.feeDest ≠ some sid.payer → sink ≠ .wallet sid.payer := fun h e => by
        rcases feeOk41_cases hsink with h1 | ⟨w, hw, h1⟩ <;> rw [h1] at e <;> simp at e; subst e; exact h hw
      have hsn : sink ≠ .nullAcct st.nf := by
        rcases feeOk41_cases hsink with h1 | ⟨w, hw, h1⟩ <;> rw [h1] <;> simp
      refine ⟨sid, sess, st, r, sink, hs, hst, htop, hpos, hr, hsp.1, hsp.2, by simp [Ne.symm hsp']; omega,
        hsink, fun h1 h2 => ?_, by simp, rfl, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
      · have a1 := hsr h1; have a2 := hspy h2
        simp [hsp', a1, a2, hsn]
      · have hne : st.recipient ≠ sid.payer := by
          intro e; unfold kindOf at hk; rw [e] at hk; simp [htop] at hk; split at hk <;> simp at hk
        have hK : kExit P sid sess st r = r + exitSig P sess := by simp [kExit, hk, kRaw]
        have hF : toFloat P sid sess st r = sess.charged := by simp [toFloat, hk]
        have hR : toRecip P sid sess st r = st.amount - sess.charged - kExit P sid sess st r := by simp [toRecip, hk]
        refine ⟨hK, hF, fun h1 => ?_, fun h2 => ?_⟩
        · have a1 := Ne.symm (hsr h1); rw [← hR]; simp [hne, a1]
        · have a2 := Ne.symm (hspy h2); simp [Ne.symm hne, hF, a2]; omega
      · have he : st.recipient = sid.payer := by
          unfold kindOf at hk; simp only [htop, Bool.false_eq_true, ↓reduceIte] at hk
          split at hk
          · cases hk
          · split at hk
            · assumption
            · cases hk
        have hK : kExit P sid sess st r = 0 := by simp [kExit, hk]
        have hF : toFloat P sid sess st r = sess.charged := by simp [toFloat, hk]
        have hR : toRecip P sid sess st r = st.amount - sess.charged := by simp [toRecip, hk, hK]
        refine ⟨hK, he, fun h2 => ?_⟩
        have a2 := Ne.symm (hspy h2)
        rw [he]; simp [hK, hR, a2]; omega
      · have he : st.recipient = P.floatAddr := by
          unfold kindOf at hk; simp only [htop, Bool.false_eq_true, ↓reduceIte] at hk
          split at hk
          · assumption
          · split at hk <;> cases hk
        exact ⟨he, by simp [toRecip, hk], by simp [kExit, hk, kRaw], by simp [toFloat, hk]⟩
  | payoutTopup => simp at hout <;> omega
  | payoutRecord => exact absurd rfl hout
  | payoutPauseRecord => exact absurd rfl hout
  | idle => exact absurd rfl hout

/-- (g) The exit-cost check op 43 makes at birth (`birth_ok`, kmax = seen rent + 5000 · cap) means the op-41
check `amount ≥ K + charged` (`G_EXIT_COST`) can never fail later for any transaction count and any
nullifier shortfall up to one rent: a relayed exit that was admitted is always payable. -/
theorem g_exit_cost_ok (hi : Inv P s) (hs : s.sessions sid = some sess) (hst : sess.stmt = some st)
    (hk : kindOf P sid.payer st.topup st.recipient = .relayed) (hr : r ≤ P.rent33) :
    kExit P sid sess st r + sess.charged ≤ st.amount := by
  obtain ⟨_, hb, _, hdecl, _⟩ := hi.sessOk sid sess hs
  obtain ⟨h1, h2, h3, -⟩ := hdecl st hst
  have hsig := exitSig_le P sess
  have hk' := hk
  rw [h1, h2] at hk'
  unfold birthOk at hb
  rw [hk'] at hb
  simp only [kExit, hk, kRaw, kMax, h3] at hb ⊢
  omega

/-- r3 A2. The birth floor (`G_EXIT_RENT`): a relayed exit that op 43 admitted pays its recipient at least the
rent of an empty account at op 41, for any transaction count and any nullifier shortfall up to one rent. So the
payout cannot fail on the recipient's rent, however little that System account holds by then. -/
theorem a2_relayed_recipient_rent (hi : Inv P s) (hs : s.sessions sid = some sess) (hst : sess.stmt = some st)
    (hk : kindOf P sid.payer st.topup st.recipient = .relayed) (hr : r ≤ P.rent33) :
    P.rent0 ≤ toRecip P sid sess st r := by
  obtain ⟨_, hb, _, hdecl, _⟩ := hi.sessOk sid sess hs
  obtain ⟨h1, h2, h3, -⟩ := hdecl st hst
  have hsig := exitSig_le P sess
  have hk' := hk
  rw [h1, h2] at hk'
  unfold birthOk at hb
  rw [hk'] at hb
  simp only [toRecip, kExit, hk, kRaw, kMax, h3] at hb ⊢
  simp
  omega

/-- (g) Every non-top-up exit that op 43 admitted passes the op-41 `require_payable` and `charged ≤ amount`
checks: a positive amount and at least the fee. -/
theorem g_exit_payable (hi : Inv P s) (hs : s.sessions sid = some sess) (hst : sess.stmt = some st)
    (htop : st.topup = false) : 0 < st.amount ∧ sess.charged ≤ st.amount := by
  obtain ⟨_, hb, _, hdecl, _⟩ := hi.sessOk sid sess hs
  obtain ⟨h1, h2, h3, -⟩ := hdecl st hst
  rw [← h1, ← h2, ← h3] at hb
  unfold birthOk at hb
  have hk : kindOf P sid.payer st.topup st.recipient ≠ .topUp := by
    unfold kindOf; simp only [htop, Bool.false_eq_true, ↓reduceIte]
    split
    · simp
    · split <;> simp
  revert hb hk
  cases kindOf P sid.payer st.topup st.recipient <;> simp <;> omega

/-- (g) The contribution is bounded: every snapshot (session or relayed pending) and the live and pending
config values are at most `MAX_CONTRIB_LAMPORTS` (0.001 SOL; 0.0001 SOL is the default). -/
theorem g_contrib_bounded (hP : 0 < P.ringLen) (h : Reach P s) :
    s.cfgContrib ≤ P.maxContrib ∧ (∀ c e, s.pendContrib = some (c, e) → c ≤ P.maxContrib) ∧
    (∀ i x, s.sessions i = some x → x.charged ≤ P.maxContrib) ∧
    (∀ l p rl, s.pendings l = some p → p.relayer = some rl → p.charged ≤ P.maxContrib) := by
  have hi := reach_inv hP h
  exact ⟨hi.cfg.1, hi.cfg.2, fun i x hx => (hi.sessOk i x hx).1,
    fun l p rl hp hrl => (hi.pendEsc l p rl hp hrl).2.2.2.2.1⟩

/-- (g) Relayed deposit, append path (op 55, 7 accounts): the pending account is emptied exactly. The stored
relayer gets K = seen rent + 5000 · min(units, 4) plus the rest of the pending account (its own rent and any
donation); the depositor gets the unused budget; the contribution goes to the fee sink (V7 7.7 / a181cd7: the
Float, counted, while Config has no fee wallet or when the wallet would stay under rent; else that wallet, not
counted). The relayer's credit covers both rents it paid at
op 53 plus the counted signature fees, so its net over the deposit is ≥ 0. The relayer and depositor equations
assume the fee wallet is not that party's own address (otherwise it also gets the contribution). -/
theorem g_dep_append_split (hi : Inv P s) (h : Step P s .append s') (hp : s.pendings l = some p)
    (hrl : p.relayer = some rl) (hfire : s'.pendings l = none) :
    ∃ u, kDep P u ≤ p.budget ∧
      (s.feeDest ≠ some rl →
        s'.bal (.wallet rl) = s.bal (.wallet rl) + kDep P u + (s.bal (.pendAcct l) - p.charged - p.budget).toNat) ∧
      ((p.r1 + p.r2 + depSig P u : Nat) : Int) ≤ kDep P u + (s.bal (.pendAcct l) - p.charged - p.budget).toNat ∧
      (s.feeDest ≠ some p.payer →
        s'.bal (.wallet p.payer) = s.bal (.wallet p.payer) + (p.budget - kDep P u : Nat)) ∧
      ∃ sink, feeOk41 s sink ∧
      s'.bal .float = s.bal .float + feeC sink p.charged ∧
      s'.contrib = s.contrib + feeC sink p.charged ∧
      (∀ w, sink = .wallet w → w ≠ rl → w ≠ p.payer → s'.bal (.wallet w) = s.bal (.wallet w) + p.charged) ∧
      s'.bal (.pendAcct l) = 0 := by
  obtain ⟨hesc, _, hr2, hne, _⟩ := hi.pendEsc l p rl hp hrl
  have hN := hi.pendNN l
  cases h with
  | append leaf q hq hself =>
      by_cases e : l = leaf
      · subst e; rw [hq] at hp; cases hp; rw [hself] at hrl; cases hrl
      · simp [upd_other _ _ _ _ e, hp] at hfire
  | appendRelay leaf q rl' add hq hrl' _ _ hk hesc' _ _ sink hsink =>
      by_cases e : l = leaf
      · subst e; rw [hq] at hp; cases hp; rw [hrl'] at hrl; cases hrl
        rcases feeOk41_cases hsink with rfl | ⟨w, hf, rfl⟩
        · refine ⟨p.units + add, hk, fun _ => ?_, by unfold kDep; omega, fun _ => ?_, .float, hsink,
            by simp [feeC], by simp [feeC], (fun w hw _ _ => by cases hw), by simp; omega⟩
          · simp [hne, Ne.symm hne]
          · simp [hne, Ne.symm hne]
        · refine ⟨p.units + add, hk, fun h1 => ?_, by unfold kDep; omega, fun h2 => ?_, .wallet w, hsink,
            by simp [feeC], by simp [feeC], fun w' hw' h3 h4 => ?_, by simp; omega⟩
          · have a : w ≠ rl := fun e => h1 (e ▸ hf)
            simp [hne, Ne.symm hne, a, Ne.symm a]
          · have a : w ≠ p.payer := fun e => h2 (e ▸ hf)
            simp [hne, Ne.symm hne, a, Ne.symm a]
          · cases hw'
            simp [h3, h4, Ne.symm h3, Ne.symm h4]
      · simp [upd_other _ _ _ _ e, hp] at hfire
  | idle => rw [hp] at hfire; cases hfire

/-- (g) Relayed deposit, cancel path (op 56, 5 accounts): the depositor gets back the deposit, the contribution
and the budget minus K; the relayer gets K plus the rest of the pending account, covering both rents it paid;
the float and the contribution counter do not move. -/
theorem g_dep_cancel_split (hi : Inv P s) (h : Step P s .refund s') (hp : s.pendings l = some p)
    (hrl : p.relayer = some rl) (hfire : s'.pendings l = none) :
    ∃ u, kDep P u ≤ p.budget ∧
      s'.bal (.wallet rl) = s.bal (.wallet rl) + kDep P u + (s.bal (.pendAcct l) - p.charged - p.budget).toNat ∧
      ((p.r1 + p.r2 + depSig P u : Nat) : Int) ≤ kDep P u + (s.bal (.pendAcct l) - p.charged - p.budget).toNat ∧
      s'.bal (.wallet p.payer) = s.bal (.wallet p.payer) + p.amount + p.charged + (p.budget - kDep P u : Nat) ∧
      s'.bal .float = s.bal .float ∧ s'.contrib = s.contrib ∧
      s'.bal (.pendAcct l) = 0 := by
  obtain ⟨hesc, hbud, hr2, hne, _⟩ := hi.pendEsc l p rl hp hrl
  have hN := hi.pendNN l
  cases h with
  | refund leaf q hq hself =>
      by_cases e : l = leaf
      · subst e; rw [hq] at hp; cases hp; rw [hself] at hrl; cases hrl
      · simp [upd_other _ _ _ _ e, hp] at hfire
  | refundRelay leaf q rl' extra hq hrl' _ _ _ _ _ hb hesc' =>
      by_cases e : l = leaf
      · subst e; rw [hq] at hp; cases hp; rw [hrl'] at hrl; cases hrl
        have hk : kDep P (p.units + extra) ≤ p.budget := hbud ▸ kDep_le_ceiling P _
        refine ⟨p.units + extra, hk, ?_, ?_, ?_, by simp, rfl, by simp; omega⟩
        · simp [hne, Ne.symm hne]
        · unfold kDep; omega
        · simp [hne, Ne.symm hne]; omega
      · simp [upd_other _ _ _ _ e, hp] at hfire
  | idle => rw [hp] at hfire; cases hfire

/-! ## G fixes -/

/-- G1 fix (op 45), with the G18 and G19 fixes (e78165b). A reclaim removes one live session, and the caller's
hash is the session's declared one (`dNf`, fixed at birth, `g17_declared_fixed`) whether or not it attached
(Custom 186). If the caller is not its payer and the deadline has not passed, the session **attached** and
lost the race: another session's tombstone sits on `dNf`. So an unattached session is reclaimed early only by
its payer, whoever paid its declared nullifier. -/
theorem g1_reclaim_guard (h : Step P s (.reclaim g) s') (hne : s' ≠ s) :
    ∃ sid sess nfh, s.sessions sid = some sess ∧ s'.sessions sid = none ∧ nfh = sess.dNf ∧
      (g ≠ sid.payer → s.slot ≤ sess.born + sess.deadline →
        sess.stmt.isSome = true ∧ ∃ o, s.nullifiers sess.dNf = some o ∧ o ≠ sid) := by
  cases h with
  | reclaim sid sess signer nfh hs htime _ _ hbind =>
      refine ⟨sid, sess, nfh, hs, by simp, hbind, fun hg ht => ?_⟩
      rcases htime with hl | hl | hl
      · exact ⟨hl.1, hl.2.2⟩
      · omega
      · exact absurd hl hg
  | idle => exact absurd rfl hne

/-- G2 fix (op 42). A close removes a session that has attached, and the tombstone it names is the one for
the nullifier that session bound. -/
theorem g2_close_bound (h : Step P s .close s') (hne : s' ≠ s) :
    ∃ sid sess st o, s.sessions sid = some sess ∧ sess.stmt = some st ∧ s.nullifiers st.nf = some o ∧
      s'.sessions sid = none := by
  cases h with
  | close sid sess st o hs hst hpd => exact ⟨sid, sess, st, o, hs, hst, hpd, by simp⟩
  | idle => exact absurd rfl hne

/-- G3 fix. In every reachable state each live session's recorded fronted amounts are part of `outstanding`
and its promise is part of `reserved`, so the `checked_sub`s of close and reclaim never fail. -/
theorem g3_counters (hP : 0 < P.ringLen) (h : Reach P s) (hs : s.sessions sid = some x) :
    recTot x ≤ s.outstanding ∧ x.promise ≤ s.reserved :=
  acct_le (reach_inv hP h).acct hs

/-- G3 / G7 fix. A donation (a System transfer into any account) changes no counter: not `outstanding`,
`reserved`, the tracked pool total (which the value cap reads), nor any session. -/
theorem g3_donate_inert (h : Step P s .donate s') :
    s'.outstanding = s.outstanding ∧ s'.reserved = s.reserved ∧ s'.tracked = s.tracked ∧
      s'.valueCap = s.valueCap ∧ s'.sessions = s.sessions := by
  cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- G3 fix, liveness. After its deadline anyone can reclaim a live session, and the reclaim releases exactly
its promise and its recorded fronted rent. Since the G8 fix there is no side condition on any balance: a
donated role PDA no longer blocks it (`g8_*` below). -/
theorem g3_reclaim_fires (hP : 0 < P.ringLen) (h : Reach P s) (hs : s.sessions sid = some x)
    (hlate : x.born + x.deadline < s.slot) (g : Addr) :
    ∃ s', Step P s (.reclaim g) s' ∧ s'.sessions sid = none ∧
      s'.reserved = s.reserved - x.promise ∧ s'.outstanding = s.outstanding - recTot x ∧ s'.slot = s.slot ∧
      ∀ i, i ≠ sid → s'.sessions i = s.sessions i := by
  have := g3_counters hP h hs
  exact ⟨_, Step.reclaim s sid x g x.dNf hs (Or.inr (Or.inl hlate)) this.2 this.1 rfl, by simp, rfl, rfl, rfl,
    fun i hi => upd_other _ _ _ _ hi⟩

/-- G4 fix (op 51). Withdrawing float principal is a scheduled move: it pays only after `schedule + 48 h`,
exactly the scheduled amount to the scheduled destination, and keeps floor + reserved + contributions. -/
theorem g4_withdraw_timelocked (hi : Inv P s) (h : Step P s .moveActivate s') (hm : s.move = some m)
    (hk : m.kind = 51) (hfire : s'.move ≠ s.move) :
    m.schedAt + P.timelock ≤ s.now ∧ s'.bal m.dest = s.bal m.dest + m.amount ∧
      s'.bal .float = s.bal .float - m.amount ∧ (P.floorF : Int) + s.reserved + s.contrib ≤ s'.bal .float ∧
      s'.contrib = s.contrib ∧ s'.move = none := by
  have hok := hi.moveOk m hm
  have hd := hok.2.2
  cases h with
  | moveActivate51 signer m' _ hm' _ _ hnow _ hkeep =>
      rw [hm] at hm'; cases hm'
      refine ⟨by omega, by simp [hd], by simp [Ne.symm hd]; omega, by simp [Ne.symm hd]; omega, rfl, rfl⟩
  | moveActivate61 signer m' _ hm' hk' =>
      rw [hm] at hm'; cases hm'; omega
  | moveActivate62 signer m' _ hm' hk' =>
      rw [hm] at hm'; cases hm'; omega
  | idle => exact absurd rfl hfire

/-- G6 fix (op 41). A payout credits only wallets, the pool, the float and the nullifier tombstone: no
session account, cache, stake, pending or seen account of the program changes. (The model's recipient is a
`wallet` because op 41 pays nothing to a recipient the program owns: `payoutRecord`, r3 D1.) -/
theorem g6_payout_no_pda (h : Step P s .payout s') (i : SessId) (l : Leaf) :
    s'.bal (.sessRent i) = s.bal (.sessRent i) ∧ s'.bal (.phase1 i) = s.bal (.phase1 i) ∧
      s'.bal (.cache i) = s.bal (.cache i) ∧ s'.bal (.stake i) = s.bal (.stake i) ∧
      s'.bal (.pendAcct l) = s.bal (.pendAcct l) ∧ s'.bal (.seenAcct l) = s.bal (.seenAcct l) := by
  cases h with
  | payoutExit sid sess st r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sink hsink =>
      rcases feeOk41_cases hsink with rfl | ⟨w, _, rfl⟩ <;> by_cases ha : 0 < st.amount <;> simp [ha]
  | payoutTopup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sink hsink =>
      rcases feeOk41_cases hsink with rfl | ⟨w, _, rfl⟩ <;> simp
  | payoutRecord => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | payoutPauseRecord => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | idle => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- G7 fix (op 62). The migration sweeps exactly the untracked pool surplus: afterwards the pool holds
rent + tracked deposits and nothing untracked is left. -/
theorem g7_surplus_swept (hi : Inv P s) (h : Step P s .moveActivate s') (hm : s.move = some m)
    (hk : m.kind = 62) (hfire : s'.move ≠ s.move) :
    s'.bal .pool = P.poolRent + s.tracked ∧ s'.tracked = s.tracked ∧ s'.gift = 0 := by
  have hl := hi.ledger
  have hg := hi.giftNN
  cases h with
  | moveActivate51 signer m' _ hm' hk' => rw [hm] at hm'; cases hm'; omega
  | moveActivate61 signer m' _ hm' hk' => rw [hm] at hm'; cases hm'; omega
  | moveActivate62 signer m' _ hm' _ _ _ hdp =>
      exact ⟨by simp [Ne.symm hdp]; omega, rfl, by simp; omega⟩
  | idle => exact absurd rfl hfire

/-! ## the move slot -/

/-- A schedule (ops 51, 61, 62 action 0) needs the shared slot to be empty. -/
theorem move_schedule_needs_free (h : Step P s .moveSchedule s') (hfire : s'.move ≠ s.move) :
    s.move = none ∧ ∃ m, s'.move = some m ∧ m.eta = s.now + P.timelock := by
  cases h with
  | moveSchedule signer kind dest amt _ hfree => exact ⟨hfree, _, rfl, rfl⟩
  | idle => exact absurd rfl hfire

/-- No scheduled move is ever overwritten: once the slot holds `m`, every step either keeps `m` there, or
empties it by an activation (of `m` itself, after its timelock) or by a cancel naming `m`'s own op. -/
theorem move_never_overwritten (hi : Inv P s) (h : Step P s op s') (hm : s.move = some m) :
    s'.move = some m ∨
    (s'.move = none ∧ ((op = .moveActivate ∧ m.schedAt + P.timelock ≤ s.now) ∨ op = .moveCancel m.kind)) := by
  have hok := hi.moveOk m hm
  cases h with
  | moveSchedule signer kind dest amt _ hfree => rw [hm] at hfree; cases hfree
  | moveCancel signer kind _ hk => exact Or.inr ⟨rfl, Or.inr (by rw [hk m hm])⟩
  | moveActivate51 signer m' _ hm' _ _ hnow =>
      rw [hm] at hm'; cases hm'; exact Or.inr ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩
  | moveActivate61 signer m' _ hm' _ _ hnow =>
      rw [hm] at hm'; cases hm'; exact Or.inr ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩
  | moveActivate62 signer m' _ hm' _ _ hnow =>
      rw [hm] at hm'; cases hm'; exact Or.inr ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩
  | _ => exact Or.inl hm

/-! ## G8 fix (3548edd): no donation can lock a session -/

/-- G8 fix (op 42). Close has no balance precondition: in every reachable state, whatever was donated to its
role PDAs, an attached session whose bound nullifier has a tombstone closes and releases exactly its promise
and its recorded fronted rent. -/
theorem g8_close_fires (hP : 0 < P.ringLen) (h : Reach P s) (hs : s.sessions sid = some x)
    (hst : x.stmt = some st) (hpd : s.nullifiers st.nf = some o) :
    ∃ s', Step P s .close s' ∧ s'.sessions sid = none ∧
      s'.reserved = s.reserved - x.promise ∧ s'.outstanding = s.outstanding - recTot x := by
  have := g3_counters hP h hs
  exact ⟨_, Step.close s sid x st o hs hst hpd this.2 this.1, by simp, rfl, rfl⟩

/-- G8 fix. Op 42 and op 45 take nothing from a role PDA the program does not own: a donation to a closed or
never-created phase-1 or cache PDA stays where it is. -/
theorem g8_donation_left_in_place (h : Step P s op s') (hop : op = .close ∨ ∃ g, op = .reclaim g)
    (hs : s.sessions sid = some x) :
    (x.p1Open = false → s'.bal (.phase1 sid) = s.bal (.phase1 sid)) ∧
    (x.cacheOpen = false → s'.bal (.cache sid) = s.bal (.cache sid)) := by
  cases h with
  | close sid' sess st o hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'
        by_cases hb : closeForfeit sid' x o = true <;>
          exact ⟨fun h1 => by simp [hb, swAmt, h1], fun h1 => by simp [hb, swAmt, h1]⟩
      · have e' : sid ≠ sid' := fun h => e h.symm
        by_cases hb : closeForfeit sid' sess o = true <;> exact ⟨fun _ => by simp [hb, e'], fun _ => by simp [hb, e']⟩
  | reclaim sid' sess signer nfh hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'
        by_cases hb : reclaimBack P s sid' x nfh = true <;>
          exact ⟨fun h1 => by simp [hb, swAmt, h1], fun h1 => by simp [hb, swAmt, h1]⟩
      · have e' : sid ≠ sid' := fun h => e h.symm
        by_cases hb : reclaimBack P s sid' sess nfh = true <;> exact ⟨fun _ => by simp [hb, e'], fun _ => by simp [hb, e']⟩
  | idle => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ => simp at hop

theorem sumS_none (f : Session → Nat) (m : SessId → Option Session) (hm : ∀ i, m i = none) :
    ∀ L, sumS f m L = 0
  | [] => rfl
  | i :: L => by simp only [sumS, hm i, sv, sumS_none f m hm L]; rfl

/-- Reclaiming, one by one, every session of a covering list whose deadline has passed. -/
theorem g8_release_list (hP : 0 < P.ringLen) (g : Addr) : ∀ (L : List SessId) (s : State), Reach P s →
    (∀ i, s.sessions i ≠ none → i ∈ L) →
    (∀ i x, s.sessions i = some x → x.born + x.deadline < s.slot) →
    ∃ s', Star P s s' ∧ ∀ i, s'.sessions i = none
  | [], s, _, hc, _ => ⟨s, Star.refl s, fun i => by
      cases e : s.sessions i with
      | none => rfl
      | some y => have := hc i (by simp [e]); simp at this⟩
  | j :: L, s, hr, hc, hx => by
      cases hj : s.sessions j with
      | none =>
        refine g8_release_list hP g L s hr (fun i hi => ?_) hx
        rcases List.mem_cons.1 (hc i hi) with e | e
        · subst e; exact absurd hj hi
        · exact e
      | some x =>
        obtain ⟨s1, hst, h1, -, -, hslot, hoth⟩ := g3_reclaim_fires hP hr hj (hx j x hj) g
        obtain ⟨s', hs', hall⟩ := g8_release_list hP g L s1 (Reach.step _ _ _ hr hst)
          (fun i hi => by
            by_cases e : i = j
            · subst e; exact absurd h1 hi
            · rw [hoth i e] at hi
              rcases List.mem_cons.1 (hc i hi) with e' | e'
              · exact absurd e' e
              · exact e')
          (fun i y hy => by
            by_cases e : i = j
            · subst e; rw [h1] at hy; cases hy
            · rw [hoth i e] at hy; rw [hslot]; exact hx i y hy)
        exact ⟨s', Star.step _ _ _ _ hst hs', hall⟩

/-- G8 fix, along every execution. From every reachable state (any history, any donations to any account)
some continuation removes every session and brings `reserved` and `outstanding` back to 0: the clock passes
every deadline and anyone reclaims each session. So no session can be locked, and the op 62 precondition
(`reserved = outstanding = 0`) can always be reached again. -/
theorem g8_release_all (hP : 0 < P.ringLen) (h : Reach P s) :
    ∃ s', Star P s s' ∧ (∀ i, s'.sessions i = none) ∧ s'.reserved = 0 ∧ s'.outstanding = 0 := by
  have hi := reach_inv hP h
  obtain ⟨L, _, hC, _, _⟩ := hi.acct
  have ht : Step P s .tick { s with slot := s.slot + P.dlMax + 1 } :=
    Step.tick s s.now _ (Int.le_refl _) (by omega)
  obtain ⟨s', hs', hall⟩ := g8_release_list hP 0 L _ (Reach.step _ _ _ h ht) hC
    (fun i x hx => by
      have := hi.bornOk i x hx
      have := (hi.sessOk i x hx).2.2.1.2
      simp only; omega)
  have hi' := reach_inv hP (reach_star (Reach.step _ _ _ h ht) hs')
  obtain ⟨L', _, _, ho, hr⟩ := hi'.acct
  rw [sumS_none _ _ hall] at ho hr
  exact ⟨s', Star.step _ _ _ _ ht hs', hall, by omega, by omega⟩

/-- G8 fix, one session: whatever happened before, a live session can always still be removed. -/
theorem g8_no_lock (hP : 0 < P.ringLen) (h : Reach P s) (sid : SessId) :
    ∃ s', Star P s s' ∧ s'.sessions sid = none := by
  obtain ⟨s', hs', hall, -⟩ := g8_release_all hP h
  exact ⟨s', hs', hall sid⟩

/-! ## G9 fix (536b3a2): only the session that paid gets the stake back -/

/-- G9 fix (op 45). When the stake goes back to the payer, either the race was lost (the session attached, the
caller's hash is the declared nullifier and another session paid it) or this very session record paid that
nullifier. `hbind` is weaker than the step's own condition (every session refuses any hash but its declared
one, G19), so the theorem covers the 64aefd4 rule too. -/
theorem g9_reclaim_stake_back (hi : Inv P s) (hs : s.sessions sid = some x)
    (hbind : x.stmt.isSome = true → nfh = x.dNf) (hb : stakeBack s sid x nfh = true) :
    lostRace s sid x nfh ∨ (x.paid = true ∧ ∃ st, x.stmt = some st ∧ s.nullifiers st.nf = some sid) := by
  cases hn : s.nullifiers nfh with
  | none => simp [stakeBack, hn] at hb
  | some o =>
    simp only [stakeBack, hn] at hb
    by_cases e : o = sid
    · subst e
      have hb' : x.stmt.isSome = true ∧ x.finalized = true := by simpa using hb
      obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hb'.1
      have hnf : st.nf = nfh := by
        rw [((hi.sessOk o x hs).2.2.2.1 st hst).2.2.2, hbind hb'.1]
      exact Or.inr ⟨((hi.paidOk o x hs).2 st hst).1 hb'.2 (hnf ▸ hn), st, hst, hnf ▸ hn⟩
    · have hd : x.stmt.isSome = true ∧ nfh = x.dNf := by simp [e] at hb; exact ⟨hb.1.1, hb.1.2⟩
      exact Or.inl ⟨hd.1, hd.2, o, hd.2 ▸ hn, e⟩

/-- G9 fix (op 42). When close sends the stake to the payer, either the tombstone names another session (a
lost race) or this very session record paid the nullifier it names. -/
theorem g9_close_stake_back (hi : Inv P s) (hs : s.sessions sid = some x) (hst : x.stmt = some st)
    (hpd : s.nullifiers st.nf = some o) (hb : closeForfeit sid x o = false) :
    o ≠ sid ∨ x.paid = true := by
  by_cases e : o = sid
  · subst e
    have hf : x.finalized = true := by
      cases e : x.finalized <;> simp_all [closeForfeit]
    exact Or.inr (((hi.paidOk o x hs).2 st hst).1 hf hpd)
  · exact Or.inl e

/-- G9 fix. A session record that did not pay, and whose declared nullifier no other session paid, forfeits its
stake on op 45 whatever nullifier hash the caller passes, and on op 42 when the tombstone names it. -/
theorem g9_unpaid_forfeits (hi : Inv P s) (hs : s.sessions sid = some x) (hp : x.paid = false)
    (hlost : ¬ ∃ o, s.nullifiers x.dNf = some o ∧ o ≠ sid) :
    (∀ nfh, (x.stmt.isSome = true → nfh = x.dNf) → stakeBack s sid x nfh = false) ∧
      ∀ st, x.stmt = some st → s.nullifiers st.nf = some sid → closeForfeit sid x sid = true := by
  refine ⟨fun nfh hbind => ?_, fun st hst hpd => ?_⟩
  · cases hb : stakeBack s sid x nfh
    · rfl
    · rcases g9_reclaim_stake_back hi hs hbind hb with ⟨-, -, h⟩ | ⟨h, _⟩
      · exact absurd h hlost
      · rw [hp] at h; cases h
  · cases hb : closeForfeit sid x sid
    · rcases g9_close_stake_back hi hs hst hpd hb with h | h
      · exact absurd rfl h
      · rw [hp] at h; cases h
    · rfl

/-- G9 fix, step form (the old witness `gap_stake_back_reused_digest` reversed). A reclaim of a session
record that did not pay, and whose declared nullifier no other session paid, leaves the payer's wallet
unchanged: the stake goes to the float. Excluded, as the stake rule returns them: op 41's r3 D1 unpayable record
(`ownedBack`) and, since V7 B2, op 41's pause record (`pauseBack`). -/
theorem g9_reused_digest_reclaim (hi : Inv P s) (h : Step P s (.reclaim g) s') (hs : s.sessions sid = some x)
    (hgone : s'.sessions sid = none) (hp : x.paid = false)
    (hlost : ¬ ∃ o, s.nullifiers x.dNf = some o ∧ o ≠ sid) (hno : ownedBack P s x = false)
    (hnp : pauseBack x = false) :
    s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) := by
  cases h with
  | reclaim sid' sess signer nfh hs' _ _ _ hbind =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'
        have hb := (g9_unpaid_forfeits hi hs hp hlost).1 nfh (fun _ => hbind)
        simp [reclaimBack, hb, hno, hnp]
      · have e' : sid ≠ sid' := fun h => e h.symm
        simp [upd_other _ _ _ _ e', hs] at hgone
  | idle => simp [hs] at hgone

/-- G9 fix, close step form. Closing a session record that never paid, when the tombstone names it, leaves the
payer's wallet unchanged: the stake goes to the float. -/
theorem g9_reused_digest_close (hi : Inv P s) (h : Step P s .close s') (hs : s.sessions sid = some x)
    (hst : x.stmt = some st) (hpd : s.nullifiers st.nf = some sid) (hgone : s'.sessions sid = none)
    (hp : x.paid = false) : s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) := by
  cases h with
  | close sid' sess st' o hs' hst' hpd' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'
        rw [hst] at hst'; cases hst'
        rw [hpd] at hpd'; cases hpd'
        have hd := ((hi.sessOk sid' x hs).2.2.2.1 st hst).2.2.2
        have hlost : ¬ ∃ o, s.nullifiers x.dNf = some o ∧ o ≠ sid' := fun ⟨o2, h3, h4⟩ => by
          rw [← hd, hpd] at h3; cases h3; exact h4 rfl
        have hb := (g9_unpaid_forfeits hi hs hp hlost).2 st hst hpd
        simp [hb]
      · have e' : sid ≠ sid' := fun h => e h.symm
        simp [upd_other _ _ _ _ e', hs] at hgone
  | idle => simp [hs] at hgone

/-- G9 fix, the honest side. The session record that paid always gets its stake back, through op 45 (with its
own hash, the only one it accepts) and op 42. -/
theorem g9_paid_gets_stake (hi : Inv P s) (hs : s.sessions sid = some x) (hp : x.paid = true) :
    stakeBack s sid x x.dNf = true ∧ ∃ st, x.stmt = some st ∧ s.nullifiers st.nf = some sid ∧
      closeForfeit sid x sid = false := by
  cases hst : x.stmt with
  | none => have := ((hi.paidOk sid x hs).1 hst).2; rw [hp] at this; cases this
  | some st =>
    obtain ⟨hf, hn⟩ := ((hi.paidOk sid x hs).2 st hst).2 hp
    have hl : x.late = false := by
      cases e : x.late
      · rfl
      · have := ((hi.lateOk sid x hs).1 e).1; rw [hf] at this; cases this
    have hd := ((hi.sessOk sid x hs).2.2.2.1 st hst).2.2.2
    exact ⟨by simp [stakeBack, ← hd, hn, hst, hf], st, rfl, hn, by simp [closeForfeit, hf, hl]⟩

/-- G9 fix. A paid tombstone is never swept: once a nullifier has a tombstone, every step keeps it, naming the
same session, and its account never loses a lamport. -/
theorem g9_tombstone_kept (h : Step P s op s') (hn : s.nullifiers n = some o) :
    s'.nullifiers n = some o ∧ s.bal (.nullAcct n) ≤ s'.bal (.nullAcct n) := by
  refine ⟨?_, bal_mono h _ trivial⟩
  cases h with
  | payoutExit sid sess st r _ _ _ _ hnf =>
      have : n ≠ st.nf := fun e => by rw [e, hnf] at hn; cases hn
      exact (upd_other _ _ _ _ this).trans hn
  | payoutTopup sid sess st r _ _ _ _ hnf =>
      have : n ≠ st.nf := fun e => by rw [e, hnf] at hn; cases hn
      exact (upd_other _ _ _ _ this).trans hn
  | _ => exact hn

/-! ## G10 fix (643b477): deposit K is never clipped -/

theorem kDep_exact (P : Params) (u : Nat) (hu : u ≤ P.maxDepTx) : kDep P u = P.rent33 + P.baseFee * u := by
  unfold kDep depSig; rw [Nat.min_eq_left hu]

/-- G10 fix. Below the cap every unit is paid: one more counted unit adds exactly 5,000 to K. -/
theorem g10_each_unit_paid (P : Params) (u : Nat) (hu : u + 1 ≤ P.maxDepTx) :
    kDep P (u + 1) = kDep P u + P.baseFee := by
  rw [kDep_exact P _ hu, kDep_exact P u (by omega), Nat.mul_succ]; omega

/-- G10 fix (op 55). A relayed append that lands counted at most `MAX_DEPOSIT_TX` units (`G_DEPOSIT_SIGS`),
so K is never clipped: the stored relayer gets the seen rent plus exactly 5,000 per counted unit (plus the
rest of the pending account), and the depositor gets the budget minus exactly that K. (V7 7.7: each balance
equation assumes the fee wallet is not that party's address; otherwise it also gets the contribution.) -/
theorem g10_append_k_exact (hi : Inv P s) (h : Step P s .append s') (hp : s.pendings l = some p)
    (hrl : p.relayer = some rl) (hfire : s'.pendings l = none) :
    ∃ u, u ≤ P.maxDepTx ∧ kDep P u = P.rent33 + P.baseFee * u ∧
      (s.feeDest ≠ some rl → s'.bal (.wallet rl) = s.bal (.wallet rl) + ((P.rent33 + P.baseFee * u : Nat) : Int) +
        (s.bal (.pendAcct l) - p.charged - p.budget).toNat) ∧
      (s.feeDest ≠ some p.payer →
        s'.bal (.wallet p.payer) = s.bal (.wallet p.payer) + (p.budget - (P.rent33 + P.baseFee * u) : Nat)) := by
  obtain ⟨_, _, _, hne, _⟩ := hi.pendEsc l p rl hp hrl
  cases h with
  | append leaf q hq hself =>
      by_cases e : l = leaf
      · subst e; rw [hq] at hp; cases hp; rw [hself] at hrl; cases hrl
      · simp [upd_other _ _ _ _ e, hp] at hfire
  | appendRelay leaf q rl' add hq hrl' _ hsig _ _ _ _ sink hsink =>
      by_cases e : l = leaf
      · subst e; rw [hq] at hp; cases hp; rw [hrl'] at hrl; cases hrl
        have hk := kDep_exact P _ hsig
        refine ⟨p.units + add, hsig, hk, fun h1 => ?_, fun h2 => ?_⟩
        · have a : sink ≠ .wallet rl := by
            rcases feeOk41_cases hsink with e | ⟨w, hw, e⟩ <;> rw [e] <;> simp
            exact fun e' => h1 (e' ▸ hw)
          rw [← hk]; simp [hne, Ne.symm hne, a, Ne.symm a]
        · have a : sink ≠ .wallet p.payer := by
            rcases feeOk41_cases hsink with e | ⟨w, hw, e⟩ <;> rw [e] <;> simp
            exact fun e' => h2 (e' ▸ hw)
          rw [← hk]; simp [hne, Ne.symm hne, a, Ne.symm a]
      · simp [upd_other _ _ _ _ e, hp] at hfire
  | idle => rw [hp] at hfire; cases hfire

/-- G10 fix (op 56). A relayed cancel counts the 2 units stored at op 53 plus at most 2 signers of its own
5 accounts, so with `MAX_DEPOSIT_TX = 4` its K is never clipped either: the relayer gets the seen rent plus
exactly 5,000 per counted unit, and the depositor gets the deposit, the contribution and the budget minus
exactly that K. -/
theorem g10_cancel_k_exact (hP4 : 4 ≤ P.maxDepTx) (hi : Inv P s) (h : Step P s .refund s')
    (hp : s.pendings l = some p) (hrl : p.relayer = some rl) (hfire : s'.pendings l = none) :
    ∃ u, u ≤ 4 ∧ kDep P u = P.rent33 + P.baseFee * u ∧
      s'.bal (.wallet rl) = s.bal (.wallet rl) + ((P.rent33 + P.baseFee * u : Nat) : Int) +
        (s.bal (.pendAcct l) - p.charged - p.budget).toNat ∧
      s'.bal (.wallet p.payer) = s.bal (.wallet p.payer) + p.amount + p.charged +
        (p.budget - (P.rent33 + P.baseFee * u) : Nat) := by
  obtain ⟨_, hbud, _, hne, _, hu⟩ := hi.pendEsc l p rl hp hrl
  cases h with
  | refund leaf q hq hself =>
      by_cases e : l = leaf
      · subst e; rw [hq] at hp; cases hp; rw [hself] at hrl; cases hrl
      · simp [upd_other _ _ _ _ e, hp] at hfire
  | refundRelay leaf q rl' extra hq hrl' _ _ _ _ hx hb =>
      by_cases e : l = leaf
      · subst e; rw [hq] at hp; cases hp; rw [hrl'] at hrl; cases hrl
        have hk := kDep_exact P (p.units + extra) (by omega)
        have hle : kDep P (p.units + extra) ≤ p.budget := hbud ▸ kDep_le_ceiling P _
        refine ⟨p.units + extra, by omega, hk, ?_, ?_⟩
        · rw [← hk]; simp [hne, Ne.symm hne]
        · rw [← hk]; simp [hne, Ne.symm hne]; omega
      · simp [upd_other _ _ _ _ e, hp] at hfire
  | idle => rw [hp] at hfire; cases hfire

/-! ## G12 fix (022c016): the relayer's withdrawal net, including its own close -/

/-- G12 fix (op 41). For every live session, `exitSig` (the relayer's net on the payout instruction, by
`g_exit_split`): (i) always covers its own op 42 (`5000 · CLOSE_SIGS`); (ii) never exceeds 5,000 per counted
signature unit plus the close; (iii) equals exactly that while the count stays inside the suite's cap. -/
theorem g12_exit_sig_bounds (hi : Inv P s) (hs : s.sessions sid = some x) :
    P.baseFee * P.closeSigs ≤ exitSig P x ∧
    exitSig P x ≤ P.baseFee * x.txc + P.baseFee * P.closeSigs ∧
    (x.txc + P.closeSigs ≤ x.cap → exitSig P x = P.baseFee * x.txc + P.baseFee * P.closeSigs) := by
  have hc := (hi.sessOk sid x hs).2.2.2.2
  unfold exitSig
  refine ⟨Nat.mul_le_mul_left _ (Nat.le_min.2 ⟨by omega, hc⟩), ?_, fun h => ?_⟩
  · rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  · rw [Nat.min_eq_left h, Nat.mul_add]

/-- G12 fix, the whole relayed withdrawal. A relayed op 41 of session `sid`, then that session's op 42:
across both, the payer's wallet gains exactly `exitSig + stake` (K returns the nullifier rent it funded, and
the close returns the stake because the session finalized). Since `exitSig ≥ 5000 · CLOSE_SIGS`, the close
transaction's own fee is paid in advance, so the relayer's net after both fees it pays here is ≥ the stake it
gets back ≥ 0. V7 7.7: assumes the fee wallet is not the payer's own address (`hfd`; otherwise the payer also
gets the fee). -/
theorem g12_relayer_net (hi : Inv P s) (h1 : Step P s .payout s1) (h2 : Step P s1 .close s2)
    (hs : s.sessions sid = some x) (hst : x.stmt = some st) (htop : st.topup = false) (ha : 0 < st.amount)
    (hk : kindOf P sid.payer st.topup st.recipient = .relayed) (hnf : s.nullifiers st.nf = none)
    (hpaid : s1.nullifiers st.nf = some sid)
    (hgone : s2.sessions sid = none) (hfd : s.feeDest ≠ some sid.payer) :
    s2.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) + (exitSig P x : Int) + (s.bal (.stake sid)).toNat ∧
      P.baseFee * P.closeSigs ≤ exitSig P x := by
  refine ⟨?_, (g12_exit_sig_bounds hi hs).1⟩
  have hrc : st.recipient ≠ sid.payer := by
    intro e; simp [kindOf, htop, e] at hk; split at hk <;> simp at hk
  cases h1 with
  | payoutExit sid' sess st' r hs' hst' hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ sink hsink =>
      have hp2 : upd s.nullifiers st'.nf (some sid') st.nf = some sid := hpaid
      have e1 : st.nf = st'.nf := by
        by_cases e : st.nf = st'.nf
        · exact e
        · rw [upd_other _ _ _ _ e, hnf] at hp2; cases hp2
      rw [e1, upd_same] at hp2; cases hp2
      rw [hs] at hs'; cases hs'; rw [hst] at hst'; cases hst'
      cases h2 with
      | close sid'' sess'' st'' o hs'' =>
          by_cases e : sid'' = sid
          · subst e
            simp only [upd_same, Option.some.injEq] at hs''
            subst hs''
            have hl : x.late = false := by
              cases e : x.late
              · rfl
              · have := ((hi.lateOk sid'' x hs).1 e).1; rw [hfin] at this; cases this
            have hcf : closeForfeit sid'' { x with paid := true } o = false := by simp [closeForfeit, hfin, hl]
            rcases feeOk41_cases hsink with rfl | ⟨w, hw, rfl⟩
            · simp [hcf, kExit, hk, kRaw, toRecip, toFloat, hrc, Ne.symm hrc]; omega
            · have a : w ≠ sid''.payer := fun e' => hfd (e' ▸ hw)
              simp [hcf, kExit, hk, kRaw, toRecip, toFloat, hrc, Ne.symm hrc, a, Ne.symm a]; omega
          · have e' : sid ≠ sid'' := fun h => e h.symm
            simp [upd_other _ _ _ _ e'] at hgone
      | idle => simp at hgone
  | payoutTopup sid' sess st' r hs' hst' hfin htop' =>
      have hp2 : upd s.nullifiers st'.nf (some sid') st.nf = some sid := hpaid
      have e1 : st.nf = st'.nf := by
        by_cases e : st.nf = st'.nf
        · exact e
        · rw [upd_other _ _ _ _ e, hnf] at hp2; cases hp2
      rw [e1, upd_same] at hp2; cases hp2
      rw [hs] at hs'; cases hs'; rw [hst] at hst'; cases hst'
      rw [htop] at htop'; cases htop'
  | payoutRecord => rw [hnf] at hpaid; cases hpaid
  | payoutPauseRecord => rw [hnf] at hpaid; cases hpaid
  | idle => rw [hnf] at hpaid; cases hpaid

/-! ## G14 and G17 fixes (ca65c10, 7192aa4): lateness is decided at birth, against the declared nullifier -/

/-- One step keeps a live session's record (same late flag, same declared nullifier and, once attached, the
same statement), or removes it, and only op 42 or op 45 removes it. No step re-opens a live session,
re-declares its nullifier or re-attaches it. -/
theorem sess_step (h : Step P s op s') (hs : s.sessions sid = some x) :
    (∃ x', s'.sessions sid = some x' ∧ x'.late = x.late ∧ x'.dNf = x.dNf ∧
        (x.stmt.isSome = true → x'.stmt = x.stmt)) ∨
      (s'.sessions sid = none ∧ (op = .close ∨ ∃ g, op = .reclaim g)) := by
  have keep : ∀ (k : SessId) (v : Option Session), k ≠ sid →
      ∃ x', upd s.sessions k v sid = some x' ∧ x'.late = x.late ∧ x'.dNf = x.dNf ∧
        (x.stmt.isSome = true → x'.stmt = x.stmt) :=
    fun k v e => ⟨x, by rw [upd_other _ _ _ _ (Ne.symm e), hs], rfl, rfl, fun _ => rfl⟩
  cases h with
  | openSession sid' _ _ _ _ _ _ _ _ _ _ _ _ hnone =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hnone; cases hnone
      · exact Or.inl (keep _ _ e)
  | drawRole sid' sess toPhase1 _ hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'
        cases toPhase1 <;> exact Or.inl ⟨_, upd_same _ _ _, rfl, rfl, fun _ => rfl⟩
      · exact Or.inl (keep _ _ e)
  | attach sid' sess st hs' hna =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'
        exact Or.inl ⟨_, upd_same _ _ _, rfl, rfl, fun ha => by rw [hna] at ha; cases ha⟩
      · exact Or.inl (keep _ _ e)
  | finalize sid' sess st hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inl ⟨_, upd_same _ _ _, rfl, rfl, fun _ => rfl⟩
      · exact Or.inl (keep _ _ e)
  | noteTx sid' sess k hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inl ⟨_, upd_same _ _ _, rfl, rfl, fun _ => rfl⟩
      · exact Or.inl (keep _ _ e)
  | payoutRecord sid' sess _ hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inl ⟨_, upd_same _ _ _, rfl, rfl, fun _ => rfl⟩
      · exact Or.inl (keep _ _ e)
  | payoutPauseRecord sid' sess _ hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inl ⟨_, upd_same _ _ _, rfl, rfl, fun _ => rfl⟩
      · exact Or.inl (keep _ _ e)
  | payoutExit sid' sess st r hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inl ⟨_, upd_same _ _ _, rfl, rfl, fun _ => rfl⟩
      · exact Or.inl (keep _ _ e)
  | payoutTopup sid' sess st r hs' =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; exact Or.inl ⟨_, upd_same _ _ _, rfl, rfl, fun _ => rfl⟩
      · exact Or.inl (keep _ _ e)
  | close sid' sess st o =>
      by_cases e : sid' = sid
      · subst e; exact Or.inr ⟨upd_same _ _ _, Or.inl rfl⟩
      · exact Or.inl (keep _ _ e)
  | reclaim sid' sess signer =>
      by_cases e : sid' = sid
      · subst e; exact Or.inr ⟨upd_same _ _ _, Or.inr ⟨signer, rfl⟩⟩
      · exact Or.inl (keep _ _ e)
  | _ => exact Or.inl ⟨x, hs, rfl, rfl, fun _ => rfl⟩

/-- Along any execution, a live session's record keeps its late flag, its declared nullifier and (once
attached) its statement until the one step (op 42 or op 45) that removes it. -/
theorem sess_persist (hst : Star P s s2) : ∀ x, Reach P s → s.sessions sid = some x →
    (∃ x', s2.sessions sid = some x' ∧ x'.late = x.late ∧ x'.dNf = x.dNf ∧
        (x.stmt.isSome = true → x'.stmt = x.stmt)) ∨
      ∃ a b op y, Reach P a ∧ Step P a op b ∧ a.sessions sid = some y ∧ y.late = x.late ∧ y.dNf = x.dNf ∧
        (x.stmt.isSome = true → y.stmt = x.stmt) ∧ b.sessions sid = none ∧ (op = .close ∨ ∃ g, op = .reclaim g) := by
  induction hst with
  | refl s => intro x _ hs; exact Or.inl ⟨x, hs, rfl, rfl, fun _ => rfl⟩
  | step s s' s'' op h _ ih =>
      intro x hr hs
      rcases sess_step h hs with ⟨x', hs', hl, hd, he⟩ | ⟨hgone, hop⟩
      · have he' : x.stmt.isSome = true → x'.stmt.isSome = true := fun ha => by rw [he ha]; exact ha
        rcases ih x' (Reach.step _ _ _ hr h) hs' with
          ⟨x'', h1, h2, h3, h4⟩ | ⟨a, b, op', y, h1, h2, h3, h4, h5, h6, h7, h8⟩
        · exact Or.inl ⟨x'', h1, h2.trans hl, h3.trans hd, fun ha => (h4 (he' ha)).trans (he ha)⟩
        · exact Or.inr ⟨a, b, op', y, h1, h2, h3, h4.trans hl, h5.trans hd,
            fun ha => (h6 (he' ha)).trans (he ha), h7, h8⟩
      · exact Or.inr ⟨s, s', op, x, hr, h, hs, rfl, rfl, fun _ => rfl, hgone, hop⟩

/-- G17 fix, op 43 birth (lifecycle.rs 1463-1486; stamp copies both, 1531-1532). Birth records the declared
nullifier and sets the late flag exactly when that nullifier already has its paid tombstone. -/
theorem g17_birth_sets_late (h : Step P s .openSession s') (hs : s.sessions sid = none)
    (hs' : s'.sessions sid = some x') : x'.late = (s.nullifiers x'.dNf).isSome := by
  cases h with
  | openSession sid' root short rest dTop dRecip dAmount cap txc0 dNf =>
      by_cases e : sid' = sid
      · subst e; simp only [upd_same, Option.some.injEq] at hs'; subst hs'; rfl
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | idle => rw [hs] at hs'; cases hs'

/-- r3 D3: birth refuses a declared nullifier that is already paid (`G_BORN_PAID`, Custom 193), so every session
is born not late and with no tombstone on its declared nullifier. The born-late forfeit (G14) can no longer start
at birth. -/
theorem d3_birth_not_late (h : Step P s .openSession s') (hs : s.sessions sid = none)
    (hs' : s'.sessions sid = some x') : x'.late = false ∧ s.nullifiers x'.dNf = none := by
  cases h with
  | openSession sid' root short rest dTop dRecip dAmount cap txc0 dNf _ _ _ _ _ _ _ _ _ _ hfresh =>
      by_cases e : sid' = sid
      · subst e; simp only [upd_same, Option.some.injEq] at hs'; subst hs'
        exact ⟨by simp [hfresh], hfresh⟩
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'
  | idle => rw [hs] at hs'; cases hs'

/-- G17 fix: the declared nullifier is fixed for the session's whole life. Along any execution from its birth,
either the session is still live with the declared hash and the late flag decided at birth, or op 42 or op 45
removed it at some step. So no caller can choose the hash that op 45 compares (`g1_reclaim_guard`). -/
theorem g17_declared_fixed (hr : Reach P s) (hs : s.sessions sid = none) (h : Step P s .openSession s1)
    (hs1 : s1.sessions sid = some x1) :
    ∀ s2, Star P s1 s2 →
      (∃ x2, s2.sessions sid = some x2 ∧ x2.dNf = x1.dNf ∧ x2.late = (s.nullifiers x1.dNf).isSome) ∨
      ∃ a b op, Reach P a ∧ Step P a op b ∧ a.sessions sid ≠ none ∧ b.sessions sid = none := by
  intro s2 hs2
  have hl := g17_birth_sets_late h hs hs1
  rcases sess_persist hs2 x1 (Reach.step _ _ _ hr h) hs1 with
    ⟨x2, h1, h2, h3, -⟩ | ⟨a, b, op, y, ha, hab, hy, -, -, -, hb, -⟩
  · exact Or.inl ⟨x2, h1, h3, h2.trans hl⟩
  · exact Or.inr ⟨a, b, op, ha, hab, by simp [hy], hb⟩

/-- G17 fix, op 39 (lifecycle.rs 1681, Custom 180). Attach binds only the declared nullifier, and it changes
neither the declared hash nor the late flag. -/
theorem g17_attach_declared (h : Step P s .attach s') (hs : s.sessions sid = some x) (hna : x.stmt = none)
    (hs' : s'.sessions sid = some x') (hst : x'.stmt = some st) :
    st.nf = x.dNf ∧ x'.dNf = x.dNf ∧ x'.late = x.late := by
  cases h with
  | attach sid' sess st' hs1 _ _ _ _ _ _ _ _ hdnf =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs1; cases hs1
        simp only [upd_same, Option.some.injEq] at hs'
        subst hs'
        simp only [Option.some.injEq] at hst
        subst hst; exact ⟨hdnf, rfl, rfl⟩
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hs'; subst hs'; rw [hna] at hst; cases hst
  | idle => rw [hs] at hs'; cases hs'; rw [hna] at hst; cases hst

/-- G17 fix, the refusal: a proof whose nullifier is not the declared one never attaches. -/
theorem g17_attach_refuses_other_nf (hs : s.sessions sid = some x) (hna : x.stmt = none)
    (hne : st.nf ≠ x.dNf) :
    ¬ ∃ s', Step P s .attach s' ∧ ∃ x', s'.sessions sid = some x' ∧ x'.stmt = some st := by
  rintro ⟨s', h, x', hs', hst⟩
  exact hne (g17_attach_declared h hs hna hs' hst).1

/-- G17 fix, every reachable state: an attached session's bound nullifier is its declared one. -/
theorem g17_bound_is_declared (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some x)
    (hst : x.stmt = some st) : st.nf = x.dNf :=
  (((reach_inv hP hr).sessOk sid x hs).2.2.2.1 st hst).2.2.2

/-- G14 fix, state form (lifecycle.rs 1604, 1889-1895). A late session's stake never goes back to its payer:
op 45 sends it to the float whatever hash the caller passes, attached or not, and so does op 42, whichever
session the tombstone names. -/
theorem g14_late_forfeits (hi : Inv P s) (hs : s.sessions sid = some x) (hl : x.late = true) :
    (∀ nfh, stakeBack s sid x nfh = false) ∧ ∀ o, closeForfeit sid x o = true := by
  have hf := ((hi.lateOk sid x hs).1 hl).1
  refine ⟨fun nfh => ?_, fun o => by simp [closeForfeit, hl]⟩
  cases hn : s.nullifiers nfh with
  | none => simp [stakeBack, hn]
  | some o => simp [stakeBack, hn, hf, hl]

/-- G14 fix, step form. Any step that removes a late session leaves its payer's wallet unchanged. -/
theorem g14_late_removal (hi : Inv P s) (h : Step P s op s') (hs : s.sessions sid = some x)
    (hl : x.late = true) (hgone : s'.sessions sid = none) :
    s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) := by
  have F := g14_late_forfeits hi hs hl
  rcases sess_step h hs with ⟨x', hs', -⟩ | ⟨-, hop⟩
  · simp [hs'] at hgone
  · cases h with
    | close sid' sess st o hs' =>
        by_cases e : sid' = sid
        · subst e; rw [hs] at hs'; cases hs'; simp [F.2 o]
        · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hgone
    | reclaim sid' sess signer nfh hs' =>
        by_cases e : sid' = sid
        · subst e; rw [hs] at hs'; cases hs'
          simp [reclaimBack, F.1 nfh, ownedBack, pauseBack, ((hi.lateOk sid' x hs).1 hl).1]
        · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hgone
    | idle => simp [hs] at hgone
    | _ => simp at hop

/-- G14 fix, along every execution. A session born while its declared nullifier already had a paid tombstone
is late, and from then on, on every path, attached or not: while it lives, op 45 (any hash) and op 42 would
forfeit its stake, and the one step that removes it (whatever op, signer, hash or slot) leaves its payer's
wallet unchanged. So a session born after the payout never gets its stake back. -/
theorem g14_born_late_no_stake (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = none)
    (h : Step P s .openSession s1) (hs1 : s1.sessions sid = some x1)
    (hpd : (s.nullifiers x1.dNf).isSome = true) :
    x1.late = true ∧ ∀ s2, Star P s1 s2 →
      (∃ x2, s2.sessions sid = some x2 ∧ x2.late = true ∧ (∀ nfh, stakeBack s2 sid x2 nfh = false) ∧
          ∀ o, closeForfeit sid x2 o = true) ∨
      ∃ a b op, Reach P a ∧ Step P a op b ∧ a.sessions sid ≠ none ∧ b.sessions sid = none ∧
        b.bal (.wallet sid.payer) = a.bal (.wallet sid.payer) := by
  have hl : x1.late = true := by rw [g17_birth_sets_late h hs hs1]; exact hpd
  have hr1 := Reach.step _ _ _ hr h
  refine ⟨hl, fun s2 hs2 => ?_⟩
  rcases sess_persist hs2 x1 hr1 hs1 with
    ⟨x2, h1, h2, -⟩ | ⟨a, b, op, y, ha, hab, hy, hyl, -, -, hb, -⟩
  · have hr2 := reach_star hr1 hs2
    rw [hl] at h2
    exact Or.inl ⟨x2, h1, h2, g14_late_forfeits (reach_inv hP hr2) h1 h2⟩
  · rw [hl] at hyl
    exact Or.inr ⟨a, b, op, ha, hab, by simp [hy], hb, g14_late_removal (reach_inv hP ha) hab hy hyl hb⟩

/-- G17 fix with the G18 fix, op 45: a live, **attached** session that was not born late and whose declared
nullifier another session has paid is reclaimable by anyone, at any slot, with its declared hash, and the
reclaim returns the whole stake. (Unattached, the same session lost no race: `g18_unattached_forfeits`.) -/
theorem g17_owner_reclaim (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some y)
    (ha : y.stmt.isSome = true) (hl : y.late = false) (hpd : s.nullifiers y.dNf = some o) (hne : o ≠ sid)
    (g : Addr) :
    ∃ s', Step P s (.reclaim g) s' ∧ s'.sessions sid = none ∧
      s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) + (s.bal (.stake sid)).toNat := by
  have hc := g3_counters hP hr hs
  have hb : stakeBack s sid y y.dNf = true := by simp [stakeBack, hpd, hne, hl, ha]
  exact ⟨_, Step.reclaim s sid y g y.dNf hs (Or.inl ⟨ha, rfl, o, hpd, hne⟩) hc.2 hc.1 rfl,
    by simp, by simp [reclaimBack, hb]⟩

/-- G17 fix, op 42: the same session, once attached, closes and gets the whole stake back. -/
theorem g17_owner_close (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some y)
    (hst : y.stmt = some st) (hl : y.late = false) (hpd : s.nullifiers y.dNf = some o) (hne : o ≠ sid) :
    ∃ s', Step P s .close s' ∧ s'.sessions sid = none ∧
      s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) + (s.bal (.stake sid)).toNat := by
  have hc := g3_counters hP hr hs
  have hpd' : s.nullifiers st.nf = some o := by rw [g17_bound_is_declared hP hr hs hst]; exact hpd
  have hb : closeForfeit sid y o = false := by simp [closeForfeit, hl, hne]
  exact ⟨_, Step.close s sid y st o hs hst hpd' hc.2 hc.1, by simp, by simp [hb]⟩

/-- G17 fix, op 39 after the payout (lifecycle.rs 1681: attach compares the proof's nullifier with the declared
one and never reads the tombstone). Whatever the nullifier tombstones are, an attach that fires still fires
with the same effect on everything else: a payout of the declared note cannot block the owner's attach. -/
theorem g17_attach_ignores_tombstones (h : Step P s .attach s') (nm : Nf → Option SessId) :
    Step P { s with nullifiers := nm } .attach { s' with nullifiers := nm } := by
  cases h with
  | attach sid sess st hs hna hv hroot hmax hdecl hpay hp1 hout hdnf hrel =>
      exact Step.attach { s with nullifiers := nm } sid sess st hs hna hv hroot hmax hdecl hpay hp1 hout hdnf hrel
  | idle => exact Step.idle _ _

/-- G17 owner path at e78165b (BRIEF9): a live session that was not born late and has not attached when another
session pays its declared nullifier attaches after the payout. The attached record is still not late and bound
to the declared nullifier, the tombstone is still there, and from that state anyone's op 45 and the payer's
op 42 each return the whole stake. -/
theorem g17_owner_attach_then_reclaim (hP : 0 < P.ringLen) (hr : Reach P s2) (hs : s2.sessions sid = some x2)
    (hna : x2.stmt = none) (hl : x2.late = false) (hpd : s2.nullifiers x2.dNf = some o) (hne : o ≠ sid)
    (h : Step P s2 .attach s3) (hs3 : s3.sessions sid = some x3) (hst : x3.stmt = some st) :
    x3.late = false ∧ st.nf = x2.dNf ∧ s3.nullifiers x2.dNf = some o ∧
      (∀ g, ∃ s4, Step P s3 (.reclaim g) s4 ∧ s4.sessions sid = none ∧
        s4.bal (.wallet sid.payer) = s3.bal (.wallet sid.payer) + (s3.bal (.stake sid)).toNat) ∧
      ∃ s4, Step P s3 .close s4 ∧ s4.sessions sid = none ∧
        s4.bal (.wallet sid.payer) = s3.bal (.wallet sid.payer) + (s3.bal (.stake sid)).toNat := by
  obtain ⟨hnf, hd, hl3⟩ := g17_attach_declared h hs hna hs3 hst
  have hl' : x3.late = false := hl3.trans hl
  have hpd3 : s3.nullifiers x2.dNf = some o := (g9_tombstone_kept h hpd).1
  have hr3 := Reach.step _ _ _ hr h
  have hpd3' : s3.nullifiers x3.dNf = some o := hd ▸ hpd3
  exact ⟨hl', hnf, hpd3, fun g => g17_owner_reclaim hP hr3 hs3 (by simp [hst]) hl' hpd3' hne g,
    g17_owner_close hP hr3 hs3 hst hl' hpd3' hne⟩

/-- G17 fix, step form, with the G18 fix. Every step that removes a session that was not born late, while
another session's tombstone sits on its declared nullifier, pays its whole stake to its payer, with one
exception: an op 45 on a session that never attached, sent by its payer or after the deadline. That exception
forfeits (the G18 rule: an unattached session lost no race; `g18_unattached_removal`). -/
theorem g17_removal_returns_stake (hi : Inv P s) (h : Step P s op s') (hs : s.sessions sid = some x)
    (hl : x.late = false) (hpd : s.nullifiers x.dNf = some o) (hne : o ≠ sid)
    (hgone : s'.sessions sid = none) :
    s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) + (s.bal (.stake sid)).toNat ∨
      ∃ g, op = .reclaim g ∧ x.stmt = none ∧ (g = sid.payer ∨ x.born + x.deadline < s.slot) ∧
        s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) := by
  rcases sess_step h hs with ⟨x', hs', -⟩ | ⟨-, hop⟩
  · simp [hs'] at hgone
  · cases h with
    | close sid' sess st o' hs' hst hpd' =>
        by_cases e : sid' = sid
        · subst e; rw [hs] at hs'; cases hs'
          rw [((hi.sessOk sid' x hs).2.2.2.1 st hst).2.2.2, hpd] at hpd'; cases hpd'
          have hb : closeForfeit sid' x o = false := by simp [closeForfeit, hl, hne]
          exact Or.inl (by simp [hb])
        · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hgone
    | reclaim sid' sess signer nfh hs' htime _ _ hbind =>
        by_cases e : sid' = sid
        · subst e; rw [hs] at hs'; cases hs'
          subst hbind
          cases hst : x.stmt with
          | some st =>
            have hb : stakeBack s sid' x x.dNf = true := by simp [stakeBack, hpd, hne, hl, hst]
            exact Or.inl (by simp [reclaimBack, hb])
          | none =>
            have hb : stakeBack s sid' x x.dNf = false := by simp [stakeBack, hpd, hst]
            have ht : signer = sid'.payer ∨ x.born + x.deadline < s.slot := by
              rcases htime with ⟨h1, -⟩ | h1 | h1
              · simp [hst] at h1
              · exact Or.inr h1
              · exact Or.inl h1
            exact Or.inr ⟨signer, rfl, rfl, ht,
              by simp [reclaimBack, hb, ownedBack, pauseBack, ((hi.paidOk sid' x hs).1 hst).1]⟩
        · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hgone
    | idle => simp [hs] at hgone
    | _ => simp at hop

/-- G17 fix, along every execution, at e78165b. A session born before its declared nullifier was paid is not
late and stays not late until it is removed. In every later state where it is still live and another session
has paid that nullifier: if it has attached, op 45 by anyone at any slot and op 42 return its whole stake; if
it has not, any attach that fires (the payout does not block it, `g17_attach_ignores_tombstones`) leads to a
state where both return it (`g17_owner_attach_then_reclaim`). The step that removes it, if that nullifier was
paid by another session by then, returns the whole stake, except an op 45 on a never-attached session by its
payer or after the deadline (the G18 rule). -/
theorem g17_paid_during_setup (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = none)
    (h : Step P s .openSession s1) (hs1 : s1.sessions sid = some x1) (hpd : s.nullifiers x1.dNf = none) :
    x1.late = false ∧ ∀ s2, Star P s1 s2 →
      (∃ x2, s2.sessions sid = some x2 ∧ x2.late = false ∧ x2.dNf = x1.dNf ∧
          ∀ o, s2.nullifiers x1.dNf = some o → o ≠ sid →
            (x2.stmt.isSome = true →
              (∀ g, ∃ s3, Step P s2 (.reclaim g) s3 ∧ s3.sessions sid = none ∧
                s3.bal (.wallet sid.payer) = s2.bal (.wallet sid.payer) + (s2.bal (.stake sid)).toNat) ∧
              ∃ s3, Step P s2 .close s3 ∧ s3.sessions sid = none ∧
                s3.bal (.wallet sid.payer) = s2.bal (.wallet sid.payer) + (s2.bal (.stake sid)).toNat) ∧
            (x2.stmt = none → ∀ s3 x3 st, Step P s2 .attach s3 → s3.sessions sid = some x3 → x3.stmt = some st →
              (∀ g, ∃ s4, Step P s3 (.reclaim g) s4 ∧ s4.sessions sid = none ∧
                s4.bal (.wallet sid.payer) = s3.bal (.wallet sid.payer) + (s3.bal (.stake sid)).toNat) ∧
              ∃ s4, Step P s3 .close s4 ∧ s4.sessions sid = none ∧
                s4.bal (.wallet sid.payer) = s3.bal (.wallet sid.payer) + (s3.bal (.stake sid)).toNat)) ∨
      ∃ a b op y, Reach P a ∧ Step P a op b ∧ a.sessions sid = some y ∧ b.sessions sid = none ∧
        ∀ o, a.nullifiers x1.dNf = some o → o ≠ sid →
          b.bal (.wallet sid.payer) = a.bal (.wallet sid.payer) + (a.bal (.stake sid)).toNat ∨
          ∃ g, op = .reclaim g ∧ y.stmt = none ∧ (g = sid.payer ∨ y.born + y.deadline < a.slot) := by
  have hl : x1.late = false := by rw [g17_birth_sets_late h hs hs1, hpd]; rfl
  have hr1 := Reach.step _ _ _ hr h
  refine ⟨hl, fun s2 hs2 => ?_⟩
  rcases sess_persist hs2 x1 hr1 hs1 with
    ⟨x2, h1, h2, h3, -⟩ | ⟨a, b, op, y, ha, hab, hy, hyl, hyd, -, hb, -⟩
  · have hr2 := reach_star hr1 hs2
    rw [hl] at h2
    refine Or.inl ⟨x2, h1, h2, h3, fun o hn hne => ⟨fun ha => ?_, fun hna s3 x3 st hatt hs3 hst => ?_⟩⟩
    · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 ha
      exact ⟨g17_owner_reclaim hP hr2 h1 ha h2 (h3 ▸ hn) hne,
        g17_owner_close hP hr2 h1 hst h2 (h3 ▸ hn) hne⟩
    · obtain ⟨-, -, -, h4, h5⟩ := g17_owner_attach_then_reclaim hP hr2 h1 hna h2 (h3 ▸ hn) hne hatt hs3 hst
      exact ⟨h4, h5⟩
  · rw [hl] at hyl
    refine Or.inr ⟨a, b, op, y, ha, hab, hy, hb, fun o hn hne => ?_⟩
    rcases g17_removal_returns_stake (reach_inv hP ha) hab hy hyl (hyd ▸ hn) hne hb with
      h1 | ⟨g, hop, hna, ht, -⟩
    · exact Or.inl h1
    · exact Or.inr ⟨g, hop, hna, ht⟩

/-! ## G18 fix (e78165b): a lost-race refund only for attached sessions -/

/-- G18 fix, state form (lifecycle.rs 1871-1879, 1892-1897). An unattached session never gets its stake back from
op 45, whatever hash, signer, slot or tombstone: there is no `paid_here` before attach, and no lost race. -/
theorem g18_unattached_forfeits (hna : x.stmt = none) : ∀ nfh, stakeBack s sid x nfh = false := by
  intro nfh
  cases hn : s.nullifiers nfh with
  | none => simp [stakeBack, hn]
  | some o => simp [stakeBack, hn, hna]

/-- G18 fix, step form. Any step that removes a session that has not attached is an op 45 sent by its payer or
after its deadline (op 42 needs an attach, and no unattached session lost a race), and it leaves the payer's
wallet unchanged: the stake goes to the float. So an unattached session holds its reservation until the
deadline or its payer's own reclaim, and never gets an early refund. -/
theorem g18_unattached_removal (hi : Inv P s) (h : Step P s op s') (hs : s.sessions sid = some x) (hna : x.stmt = none)
    (hgone : s'.sessions sid = none) :
    (∃ g, op = .reclaim g ∧ (g = sid.payer ∨ x.born + x.deadline < s.slot)) ∧
      s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) := by
  rcases sess_step h hs with ⟨x', hs', -⟩ | ⟨-, hop⟩
  · simp [hs'] at hgone
  · cases h with
    | close sid' sess st o' hs' hst =>
        by_cases e : sid' = sid
        · subst e; rw [hs] at hs'; cases hs'; rw [hna] at hst; cases hst
        · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hgone
    | reclaim sid' sess signer nfh hs' htime =>
        by_cases e : sid' = sid
        · subst e; rw [hs] at hs'; cases hs'
          have hb := g18_unattached_forfeits (s := s) (sid := sid') hna nfh
          refine ⟨⟨signer, rfl, ?_⟩, by simp [reclaimBack, hb, ownedBack, pauseBack, ((hi.paidOk sid' x hs).1 hna).1]⟩
          rcases htime with ⟨h1, -⟩ | h1 | h1
          · simp [hna] at h1
          · exact Or.inr h1
          · exact Or.inl h1
        · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hgone
    | idle => simp [hs] at hgone
    | _ => simp at hop

/-- G18 fix, along every execution (the 64aefd4 witness `g18_no_input_stake_back`, negated). From its birth, a
session (with or without an input) either is still live, or one step removes it; if it had not attached by
then, that step is its payer's op 45 or comes after its deadline, and its payer's wallet is unchanged. So a
session that never attaches never gets its stake back, early or late, whoever pays its declared nullifier. -/
theorem g18_never_attached_no_stake (hP : 0 < P.ringLen) (hr : Reach P s) (h : Step P s .openSession s1)
    (hs1 : s1.sessions sid = some x1) :
    ∀ s2, Star P s1 s2 →
      (∃ x2, s2.sessions sid = some x2 ∧ x2.dNf = x1.dNf) ∨
      ∃ a b op y, Reach P a ∧ Step P a op b ∧ a.sessions sid = some y ∧ b.sessions sid = none ∧
        (y.stmt = none → (∃ g, op = .reclaim g ∧ (g = sid.payer ∨ y.born + y.deadline < a.slot)) ∧
          b.bal (.wallet sid.payer) = a.bal (.wallet sid.payer)) := by
  intro s2 hs2
  rcases sess_persist hs2 x1 (Reach.step _ _ _ hr h) hs1 with
    ⟨x2, h1, -, h3, -⟩ | ⟨a, b, op, y, ha, hab, hy, -, -, -, hb, -⟩
  · exact Or.inl ⟨x2, h1, h3⟩
  · exact Or.inr ⟨a, b, op, y, ha, hab, hy, hb, fun hna => g18_unattached_removal (reach_inv hP ha) hab hy hna hb⟩

/-! ## G19 fix (e78165b): op 45 is pinned to the declared hash in every branch -/

/-- G19 fix (lifecycle.rs 1864, Custom 186). The caller chooses nothing: any two op 45 steps from the same state
that remove the same session, whoever sends them and whatever hash they would have named, end in the same
state. A wrong hash is refused, so it cannot pick which tombstone decides the stake. -/
theorem g19_outcome_fixed (h1 : Step P s (.reclaim g1) s1) (h2 : Step P s (.reclaim g2) s2)
    (hs : s.sessions sid = some x) (hg1 : s1.sessions sid = none) (hg2 : s2.sessions sid = none) : s1 = s2 := by
  cases h1 with
  | reclaim sid1 sess1 signer1 nfh1 hs1 _ _ _ hb1 =>
    cases h2 with
    | reclaim sid2 sess2 signer2 nfh2 hs2 _ _ _ hb2 =>
      have e1 : sid1 = sid := by
        by_cases e : sid1 = sid
        · exact e
        · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hg1
      have e2 : sid2 = sid := by
        by_cases e : sid2 = sid
        · exact e
        · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hg2
      subst e1; subst e2
      rw [hs] at hs1 hs2; cases hs1; cases hs2; subst hb1; subst hb2; rfl
    | idle => simp [hs] at hg2
  | idle => simp [hs] at hg1

/-- G19 fix, the 64aefd4 witness `g19_wrong_hash_after_deadline` negated. Whenever the declared hash would return
the stake, every op 45 that removes the session returns the whole stake: no caller, signed or not, before or
after the deadline, can make it forfeit. -/
theorem g19_no_wrong_hash_forfeit (h : Step P s (.reclaim g) s') (hs : s.sessions sid = some x)
    (hgone : s'.sessions sid = none) (hb : stakeBack s sid x x.dNf = true) :
    s'.bal (.wallet sid.payer) = s.bal (.wallet sid.payer) + (s.bal (.stake sid)).toNat := by
  cases h with
  | reclaim sid' sess signer nfh hs' _ _ _ hbind =>
      by_cases e : sid' = sid
      · subst e; rw [hs] at hs'; cases hs'; subst hbind; simp [reclaimBack, hb]
      · simp [upd_other _ _ _ _ (Ne.symm e), hs] at hgone
  | idle => simp [hs] at hgone

/-- G14 fix, the honest loser (unchanged behaviour). A session that attached while its nullifier had no
tombstone was born before any payout of it, so it is not late, and stays not late, bound to the same
statement, until it is removed. In every later state where it is still live and another session has paid that
nullifier, op 45 by anyone at any slot and op 42 each return its whole stake. -/
theorem g14_attach_first_keeps_stake (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some x)
    (hna : x.stmt = none) (h : Step P s .attach s1) (hs1 : s1.sessions sid = some x1)
    (hst : x1.stmt = some st) (hpd : s.nullifiers st.nf = none) :
    x1.late = false ∧ ∀ s2, Star P s1 s2 →
      (∃ x2, s2.sessions sid = some x2 ∧ x2.late = false ∧ x2.stmt = some st ∧
          ∀ o, s2.nullifiers st.nf = some o → o ≠ sid →
            (∀ g, ∃ s3, Step P s2 (.reclaim g) s3 ∧ s3.sessions sid = none ∧
              s3.bal (.wallet sid.payer) = s2.bal (.wallet sid.payer) + (s2.bal (.stake sid)).toNat) ∧
            ∃ s3, Step P s2 .close s3 ∧ s3.sessions sid = none ∧
              s3.bal (.wallet sid.payer) = s2.bal (.wallet sid.payer) + (s2.bal (.stake sid)).toNat) ∨
      ∃ a b op, Reach P a ∧ Step P a op b ∧ a.sessions sid ≠ none ∧ b.sessions sid = none := by
  obtain ⟨hnf, hd1, hl1⟩ := g17_attach_declared h hs hna hs1 hst
  have hl : x1.late = false := by
    rw [hl1]
    cases e : x.late
    · rfl
    · have := ((reach_inv hP hr).lateOk sid x hs).1 e |>.2; rw [← hnf, hpd] at this; cases this
  have hr1 := Reach.step _ _ _ hr h
  refine ⟨hl, fun s2 hs2 => ?_⟩
  rcases sess_persist hs2 x1 hr1 hs1 with
    ⟨x2, h1, h2, h3, h4⟩ | ⟨a, b, op, y, ha, hab, hy, -, -, -, hb, -⟩
  · have hr2 := reach_star hr1 hs2
    rw [hl] at h2
    have h4' := h4 (by simp [hst]); rw [hst] at h4'
    have hdn : st.nf = x2.dNf := by rw [h3, hd1, hnf]
    exact Or.inl ⟨x2, h1, h2, h4', fun o hn hne =>
      ⟨g17_owner_reclaim hP hr2 h1 (by simp [h4']) h2 (hdn ▸ hn) hne,
        g17_owner_close hP hr2 h1 h4' h2 (hdn ▸ hn) hne⟩⟩
  · exact Or.inr ⟨a, b, op, ha, hab, by simp [hy], hb⟩

/-! ## G16 fix (c9a22e2): the op 39 resend uses the owner-only "gone" test -/

/-- G16 fix. In every reachable state an attached session passes the resend check 14, whatever lamports were
donated to its closed phase-1 PDAs. -/
theorem g16_resend_ok (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some x)
    (hst : x.stmt = some st) : resendOk s sid st.nf :=
  ⟨x, st, hs, hst, rfl, ((reach_inv hP hr).lateOk sid x hs).2 (by simp [hst])⟩

/-- G16 fix, the donation trace (REPORT BRIEF7: 890,880 lamports donated, resend Ok). After any positive
donation to an attached session's closed phase-1 PDA, the resend passes the new check 14, and the old
three-part test (lamports = 0) refuses it, which was the Custom 114 at 1456252. -/
theorem g16_resend_after_donation (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some x)
    (hst : x.stmt = some st) (src : Addr) (amt : Nat) (hamt : 0 < amt) :
    ∃ s', Step P s .donate s' ∧ resendOk s' sid st.nf ∧ ¬ resendOkOld s' sid st.nf := by
  have hd := Step.donate (P := P) s src (.phase1 sid) amt
  have hr' := Reach.step _ _ _ hr hd
  have hn := (reach_inv hP hr).nn sid
  refine ⟨_, hd, g16_resend_ok hP hr' hs hst, fun ⟨_, h0⟩ => ?_⟩
  simp at h0; omega

/-- G16 fix, the refusal side: a phase-1 role still owned by the program refuses the resend. -/
theorem g16_program_owned_refused (hs : s.sessions sid = some x) (hp : x.p1Open = true) (nf : Nf) :
    ¬ resendOk s sid nf := by
  rintro ⟨x', st, hs', -, -, hp'⟩
  rw [hs] at hs'; cases hs'; rw [hp] at hp'; cases hp'

/-- That refusal state is fabricated: no reachable attached session has a program-owned phase-1 role (op 43
draws phase-1 roles only before attach, Custom 156 after). -/
theorem g16_program_owned_unreachable (hP : 0 < P.ringLen) (hr : Reach P s) (hs : s.sessions sid = some x)
    (ha : x.stmt.isSome = true) : x.p1Open = false :=
  ((reach_inv hP hr).lateOk sid x hs).2 ha

end LeanPool
