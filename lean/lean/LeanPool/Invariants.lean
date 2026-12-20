import LeanPool.Model
/-!
# Invariants of every reachable state

`Inv` is preserved by every `Step` and holds at `Init`, so it holds on every reachable state.
-/
namespace LeanPool

variable {P : Params}

/-- V7 rollover: a session's root was in the ring of its own tree (`x.tree`, op 43 a[7]) at birth, and that
tree's leaves then are a suffix of the same tree's leaves now. -/
def SessRingOK (P : Params) (s : State) : Prop :=
  ∀ i x, s.sessions i = some x →
    x.root ∈ x.birthRing ∧ x.birthRing = (history P x.birthLeaves).take P.ringLen ∧
      ∃ t, s.trees x.tree = some t ∧ x.birthLeaves <:+ t.leaves

/-- V7 rollover (T-RING, every tree): each tree's ring is the last `ringLen` roots of its own leaves. -/
def TreeRingOK (P : Params) (s : State) : Prop :=
  ∀ k t, s.trees k = some t → t.ring = (history P t.leaves).take P.ringLen

def AttachOK (P : Params) (s : State) : Prop :=
  ∀ i x, s.sessions i = some x → ∀ st, x.stmt = some st → st.root = x.root ∧ P.verify st

/-- What op 43 fixed at birth: the fee snapshot is capped, the declaration passed `birth_ok` for its kind
(P3a), the session deadline is within Config's bounds (P2), and the attached statement is the declared one,
nullifier included (G17 fix, op 39 Custom 180). -/
def SessOK (P : Params) (s : State) : Prop :=
  ∀ i x, s.sessions i = some x →
    x.charged ≤ P.maxContrib ∧
    birthOk P i.payer x.dTop x.dRecip x.dAmount x.charged x.cap ∧
    (P.dlMin ≤ x.deadline ∧ x.deadline ≤ P.dlMax) ∧
    (∀ st, x.stmt = some st → st.topup = x.dTop ∧ st.recipient = x.dRecip ∧ st.amount = x.dAmount ∧ st.nf = x.dNf) ∧
    P.closeSigs ≤ x.cap

/-- Value of one session slot under `f` (0 for an empty slot). -/
def sv (f : Session → Nat) : Option Session → Int
  | some x => f x
  | none => 0

def sumS (f : Session → Nat) (m : SessId → Option Session) : List SessId → Int
  | [] => 0
  | i :: L => sv f (m i) + sumS f m L

/-- The float counters are exact: `outstanding` is the sum of every live session's recorded fronted amounts
and `reserved` the sum of every live session's promise (G3 fix). -/
def AcctOK (m : SessId → Option Session) (out res : Nat) : Prop :=
  ∃ L : List SessId, L.Nodup ∧ (∀ i, m i ≠ none → i ∈ L) ∧
    (out : Int) = sumS recTot m L ∧ (res : Int) = sumS Session.promise m L

/-- A relayed pending deposit's account holds the relayer's rent, the contribution and the fee budget. -/
def PendOK (P : Params) (s : State) : Prop :=
  ∀ l p rl, s.pendings l = some p → p.relayer = some rl →
    ((p.r1 + p.charged + p.budget : Nat) : Int) ≤ s.bal (.pendAcct l) ∧ p.budget = ceiling P ∧
    p.r2 ≤ P.rent33 ∧ rl ≠ p.payer ∧ p.charged ≤ P.maxContrib ∧ p.units ≤ 2

/-- G9 ghost link. An unattached session has not finalized or paid. An attached session that finalized
while the tombstone of its nullifier names it is the session record that paid that nullifier, and a
session record that paid has finalized and is named by the tombstone. -/
def PaidOK (s : State) : Prop :=
  ∀ i x, s.sessions i = some x →
    (x.stmt = none → x.finalized = false ∧ x.paid = false) ∧
    (∀ st, x.stmt = some st →
      (x.finalized = true → s.nullifiers st.nf = some i → x.paid = true) ∧
      (x.paid = true → x.finalized = true ∧ s.nullifiers st.nf = some i))

/-- G14/G17 and G16 link. A session born late declared a nullifier that has a tombstone and has not
finalized (op 40 refuses a paid nullifier, and op 39 binds only the declared one), and an attached session
has no program-owned phase-1 role (op 39 closed them, and op 43 draws phase-1 roles only before attach). -/
def LateOK (s : State) : Prop :=
  ∀ i x, s.sessions i = some x →
    (x.late = true → x.finalized = false ∧ (s.nullifiers x.dNf).isSome) ∧
    (x.stmt.isSome = true → x.p1Open = false)

structure Inv (P : Params) (s : State) : Prop where
  float    : (P.floorF : Int) + s.reserved ≤ s.bal .float
  ledger   : s.bal .pool = P.poolRent + s.tracked + s.gift
  giftNN   : 0 ≤ s.gift
  trk      : (s.tracked : Int) = s.gIn - s.gOut
  ring     : TreeRingOK P s
  sessRing : SessRingOK P s
  attached : AttachOK P s
  sessOk   : SessOK P s
  acct     : AcctOK s.sessions s.outstanding s.reserved
  front    : ∀ i x, s.sessions i = some x → (x.rec1 : Int) ≤ s.bal (.phase1 i)
  nn       : ∀ i, 0 ≤ s.bal (.phase1 i)
  pendNN   : ∀ l, 0 ≤ s.bal (.pendAcct l)
  pendEsc  : PendOK P s
  cfg      : s.cfgContrib ≤ P.maxContrib ∧ ∀ c e, s.pendContrib = some (c, e) → c ≤ P.maxContrib
  nfLog    : ∀ n, n ∈ s.paidLog ↔ (s.nullifiers n).isSome
  paidNd   : s.paidLog.Nodup
  depSeen  : ∀ l a, (l, a) ∈ s.depLog → (s.seen l).isSome
  depNd    : (s.depLog.map Prod.fst).Nodup
  pendOk   : ∀ l p, s.pendings l = some p → l = P.commit p.pre p.amount ∧ (l, p.amount) ∈ s.depLog
  moveOk   : ∀ m, s.move = some m → m.eta = m.schedAt + P.timelock ∧ m.schedAt ≤ s.now ∧ m.dest ≠ .float
  paidOk   : PaidOK s
  bornOk   : ∀ i x, s.sessions i = some x → x.born ≤ s.slot
  lateOk   : LateOK s

/-! ## helpers -/

theorem take_cons_take {α : Type} (x : α) (L : List α) (n : Nat) (hn : 0 < n) :
    (x :: L.take n).take n = (x :: L).take n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [List.take_take]

theorem upd_cases {α β : Type} [DecidableEq α] {f : α → Option β} {k i : α} {v : Option β} {x : β}
    (h : upd f k v i = some x) : (i = k ∧ v = some x) ∨ (i ≠ k ∧ f i = some x) := by
  unfold upd at h
  by_cases e : i = k
  · simp [e] at h; exact Or.inl ⟨e, h⟩
  · simp [e] at h; exact Or.inr ⟨e, h⟩

theorem upd_some_forall {α β : Type} [DecidableEq α] {Q : α → β → Prop} {f : α → Option β} {k : α} {v : β}
    (h : ∀ i x, f i = some x → Q i x) (hk : Q k v) : ∀ i x, upd f k (some v) i = some x → Q i x := by
  intro i x hx
  rcases upd_cases hx with ⟨rfl, hv⟩ | ⟨_, hx⟩
  · cases hv; exact hk
  · exact h i x hx

theorem upd_none_forall {α β : Type} [DecidableEq α] {Q : α → β → Prop} {f : α → Option β} {k : α}
    (h : ∀ i x, f i = some x → Q i x) : ∀ i x, upd f k none i = some x → Q i x := by
  intro i x hx
  rcases upd_cases hx with ⟨_, hv⟩ | ⟨_, hx⟩
  · cases hv
  · exact h i x hx

theorem sink55_ne_pool (s : State) : sink55 s ≠ .pool := by
  unfold sink55; cases s.feeDest <;> simp

theorem feeOk41_ne_pool {s : State} {k : Acct} (h : feeOk41 s k) : k ≠ .pool := by
  rcases h with rfl | rfl
  · exact sink55_ne_pool s
  · simp

theorem sink55_cases (s : State) :
    (s.feeDest = none ∧ sink55 s = .float) ∨ ∃ w, s.feeDest = some w ∧ sink55 s = .wallet w := by
  unfold sink55; cases s.feeDest with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some w => exact Or.inr ⟨w, rfl, rfl⟩

theorem feeOk41_cases {s : State} {k : Acct} (h : feeOk41 s k) :
    k = .float ∨ ∃ w, s.feeDest = some w ∧ k = .wallet w := by
  rcases h with rfl | rfl
  · rcases sink55_cases s with ⟨_, h⟩ | ⟨w, hw, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨w, hw, h⟩
  · exact Or.inl rfl

theorem leaves_suffix (h : Step P s op s') : s.leaves <:+ s'.leaves := by
  cases h <;> first | exact List.suffix_refl _ | exact List.suffix_cons _ _

theorem sv_nn (f : Session → Nat) (o : Option Session) : 0 ≤ sv f o := by
  cases o <;> simp [sv]

theorem sumS_nn (f : Session → Nat) (m : SessId → Option Session) : ∀ L, 0 ≤ sumS f m L
  | [] => by simp [sumS]
  | i :: L => by have := sv_nn f (m i); have := sumS_nn f m L; simp only [sumS]; omega

theorem sumS_notin (f : Session → Nat) (m : SessId → Option Session) (k : SessId) (v : Option Session) :
    ∀ L, k ∉ L → sumS f (upd m k v) L = sumS f m L
  | [], _ => rfl
  | i :: L, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [sumS]
    rw [upd_other _ _ _ _ (fun e => h.1 e.symm), sumS_notin f m k v L h.2]

theorem sumS_upd (f : Session → Nat) (m : SessId → Option Session) (k : SessId) (v : Option Session) :
    ∀ L, L.Nodup → k ∈ L → sumS f (upd m k v) L = sumS f m L - sv f (m k) + sv f v
  | [], _, h => by simp at h
  | i :: L, hN, hk => by
    rw [List.nodup_cons] at hN
    simp only [sumS]
    by_cases e : i = k
    · subst e; rw [upd_same, sumS_notin f m i v L hN.1]; omega
    · have hk' : k ∈ L := by
        rcases List.mem_cons.1 hk with h | h
        · exact absurd h.symm e
        · exact h
      rw [upd_other _ _ _ _ e, sumS_upd f m k v L hN.2 hk']; omega

theorem sumS_le (f : Session → Nat) (m : SessId → Option Session) (k : SessId) :
    ∀ L, k ∈ L → sv f (m k) ≤ sumS f m L
  | [], h => by simp at h
  | i :: L, h => by
    simp only [sumS]
    rcases List.mem_cons.1 h with e | e
    · subst e; have := sumS_nn f m L; omega
    · have := sumS_le f m k L e; have := sv_nn f (m i); omega

theorem acct_upd {m : SessId → Option Session} {out res : Nat} (hA : AcctOK m out res)
    (k : SessId) (v : Option Session) (out' res' : Nat)
    (hO : (out' : Int) = out - sv recTot (m k) + sv recTot v)
    (hR : (res' : Int) = res - sv Session.promise (m k) + sv Session.promise v) :
    AcctOK (upd m k v) out' res' := by
  obtain ⟨L, hN, hC, h1, h2⟩ := hA
  by_cases hk : k ∈ L
  · refine ⟨L, hN, fun i hi => ?_, ?_, ?_⟩
    · by_cases e : i = k
      · subst e; exact hk
      · rw [upd_other _ _ _ _ e] at hi; exact hC i hi
    · rw [sumS_upd _ _ _ _ L hN hk]; omega
    · rw [sumS_upd _ _ _ _ L hN hk]; omega
  · have hmk : m k = none := by
      cases hmk : m k with
      | none => rfl
      | some x => exact absurd (hC k (by simp [hmk])) hk
    rw [hmk] at hO hR
    have z1 : sv recTot none = 0 := rfl
    have z2 : sv Session.promise none = 0 := rfl
    refine ⟨k :: L, List.nodup_cons.2 ⟨hk, hN⟩, fun i hi => ?_, ?_, ?_⟩
    · by_cases e : i = k
      · subst e; exact List.mem_cons_self ..
      · rw [upd_other _ _ _ _ e] at hi; exact List.mem_cons_of_mem _ (hC i hi)
    · simp only [sumS, upd_same]; rw [sumS_notin _ _ _ _ L hk]; omega
    · simp only [sumS, upd_same]; rw [sumS_notin _ _ _ _ L hk]; omega

/-- A live session's recorded fronted amounts and promise are each part of the counters. -/
theorem acct_le {m : SessId → Option Session} {out res : Nat} (hA : AcctOK m out res) {k : SessId} {x : Session}
    (hk : m k = some x) : recTot x ≤ out ∧ x.promise ≤ res := by
  obtain ⟨L, _, hC, h1, h2⟩ := hA
  have hm := hC k (by simp [hk])
  have a := sumS_le recTot m k L hm
  have b := sumS_le Session.promise m k L hm
  rw [hk] at a b
  simp only [sv] at a b
  omega

/-! ## which accounts a step can debit -/

def sweeps : Op → Bool
  | .attach | .close | .reclaim _ => true
  | _ => false

/-- Accounts a step with this label never debits. -/
def NoDebit : Op → Acct → Prop
  | _, .pool => False
  | _, .float => False
  | _, .wallet _ => False
  | op, .pendAcct _ => op ≠ .append ∧ op ≠ .refund
  | _, .nullAcct _ => True
  | _, .seenAcct _ => True
  | op, .sessRent _ => sweeps op = false
  | op, .phase1 _ => sweeps op = false
  | op, .cache _ => sweeps op = false
  | op, .stake _ => sweeps op = false
  | _, .tree _ => True

theorem bal_mono (h : Step P s op s') (a : Acct) (ha : NoDebit op a) : s.bal a ≤ s'.bal a := by
  cases h with
  | _ => first
    | exact Int.le_refl _
    | (apply applyAll_mono; cases a <;> simp_all [NoDebit, sweeps])

/-! ## money fields -/

theorem float_step (hi : Inv P s) (h : Step P s op s') : (P.floorF : Int) + s'.reserved ≤ s'.bal .float := by
  have hf := hi.float
  cases h with
  | openSession _ _ short rest _ _ _ _ _ _ _ _ _ _ _ _ _ hadmit => simp; omega
  | drawRole sid sess toPhase1 amt _ _ hdraw => cases toPhase1 <;> simp <;> omega
  | attach sid sess st hs =>
      have h1 := hi.front sid sess hs
      have h2 := hi.nn sid
      simp; omega
  | append leaf p _ _ _ hesc =>
      have := hi.pendNN leaf
      simp; omega
  | close sid sess st o _ _ _ hrel =>
      by_cases hb : closeForfeit sid sess o = true <;> simp [hb] <;> omega
  | reclaim sid sess signer nfh _ _ hrel =>
      by_cases hb : reclaimBack P s sid sess nfh = true <;> simp [hb] <;> omega
  | payoutExit sid sess st r => simp; omega
  | moveActivate51 signer m _ hm _ _ _ _ hkeep =>
      have hd := (hi.moveOk m hm).2.2
      simp [Ne.symm hd]; omega
  | moveActivate61 signer m _ hm =>
      have hd := (hi.moveOk m hm).2.2
      simp [Ne.symm hd]; omega
  | moveActivate62 signer m _ hm _ _ _ _ hres =>
      have hd := (hi.moveOk m hm).2.2
      simp [Ne.symm hd, hres]; omega
  | donate src dst amt => by_cases hd : dst = .float <;> simp [hd] <;> omega
  | _ => (try simp) <;> omega

theorem pool_step (hi : Inv P s) (h : Step P s op s') :
    s'.bal .pool = P.poolRent + s'.tracked + s'.gift ∧ 0 ≤ s'.gift ∧ (s'.tracked : Int) = s'.gIn - s'.gOut := by
  have hl := hi.ledger
  have hg := hi.giftNN
  have ht := hi.trk
  cases h with
  | refund leaf p _ _ _ _ htr => simp; omega
  | refundRelay leaf p rl extra _ _ _ _ htr => simp; omega
  | payoutExit sid sess st r _ _ _ _ _ _ _ hpay _ hfee _ _ _ htr _ _ _ _ hsink =>
      have hsum := (exit_split P sid sess st r hpay hfee).1
      have hn := feeOk41_ne_pool hsink
      simp [Ne.symm hn]; omega
  | payoutTopup sid sess st r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsink =>
      have hn := feeOk41_ne_pool hsink
      refine ⟨?_, ?_, ?_⟩ <;> simp [Ne.symm hn] <;> omega
  | append _ _ _ _ _ _ _ _ _ hsink =>
      have hn := feeOk41_ne_pool hsink
      refine ⟨?_, ?_, ?_⟩ <;> simp [Ne.symm hn] <;> omega
  | appendRelay _ _ _ _ _ _ _ _ _ _ _ _ _ hsink =>
      have hn := feeOk41_ne_pool hsink
      refine ⟨?_, ?_, ?_⟩ <;> simp [Ne.symm hn] <;> omega
  | moveActivate51 signer m =>
      by_cases hd : m.dest = .pool
      · simp [hd]; omega
      · have hd' : Acct.pool ≠ m.dest := fun e => hd e.symm
        simp [hd, hd']; omega
  | moveActivate61 signer m =>
      by_cases hd : m.dest = .pool
      · simp [hd]; omega
      · have hd' : Acct.pool ≠ m.dest := fun e => hd e.symm
        simp [hd, hd']; omega
  | moveActivate62 signer m _ hm _ _ _ hdp => simp [Ne.symm hdp]; omega
  | donate src dst amt =>
      by_cases hd : dst = .pool
      · simp [hd]; omega
      · have hd' : Acct.pool ≠ dst := fun e => hd e.symm
        simp [hd, hd']; omega
  | drawRole sid sess toPhase1 => cases toPhase1 <;> simp <;> omega
  | reclaim sid sess signer nfh =>
      by_cases hb : reclaimBack P s sid sess nfh = true <;> simp [hb] <;> omega
  | close sid sess st o =>
      by_cases hb : closeForfeit sid sess o = true <;> simp [hb] <;> omega
  | _ => refine ⟨?_, ?_, ?_⟩ <;> (try simp) <;> omega

/-! ## session fronting -/

theorem swAmt_le (o : Bool) (b : Int) (hb : 0 ≤ b) : (swAmt o b : Int) ≤ b := by
  unfold swAmt; split <;> omega

theorem phase1_step (hi : Inv P s) (h : Step P s op s') :
    (∀ i x, s'.sessions i = some x → (x.rec1 : Int) ≤ s'.bal (.phase1 i)) ∧ ∀ i, 0 ≤ s'.bal (.phase1 i) := by
  have F := hi.front
  have N := hi.nn
  have M : sweeps op = false → ∀ i, s.bal (.phase1 i) ≤ s'.bal (.phase1 i) :=
    fun hsw i => bal_mono h _ (by simp [NoDebit, hsw])
  cases h with
  | openSession sid root short rest dTop dRecip dAmount cap txc0 dNf _ _ hstake hnone =>
      refine ⟨fun i x hx => ?_, fun i => Int.le_trans (N i) (M rfl i)⟩
      have Ni := N i
      have Mi := M rfl i
      rcases upd_cases hx with ⟨rfl, hv⟩ | ⟨_, hx⟩
      · cases hv; simp <;> omega
      · exact Int.le_trans (F _ x hx) Mi
  | drawRole sid sess toPhase1 amt hs =>
      refine ⟨fun i x hx => ?_, fun i => Int.le_trans (N i) (M rfl i)⟩
      rcases upd_cases hx with ⟨rfl, hv⟩ | ⟨_, hx⟩
      · cases hv; have := F _ sess hs; cases toPhase1 <;> simp <;> omega
      · exact Int.le_trans (F i x hx) (M rfl i)
  | attach sid sess st hs =>
      refine ⟨fun i x hx => ?_, fun i => ?_⟩
      · have Ni := N i
        rcases upd_cases hx with ⟨rfl, hv⟩ | ⟨e, hx⟩
        · cases hv; simp <;> omega
        · have := F _ x hx; simp [e] <;> omega
      · have Ni := N i
        by_cases e : i = sid
        · subst e; simp <;> omega
        · simp [e] <;> omega
  | finalize sid sess st hs =>
      refine ⟨fun i x hx => ?_, fun i => Int.le_trans (N i) (M rfl i)⟩
      rcases upd_cases hx with ⟨rfl, hv⟩ | ⟨_, hx⟩
      · cases hv; exact Int.le_trans (F _ sess hs) (M rfl _)
      · exact Int.le_trans (F i x hx) (M rfl i)
  | noteTx sid sess k hs =>
      refine ⟨fun i x hx => ?_, fun i => Int.le_trans (N i) (M rfl i)⟩
      rcases upd_cases hx with ⟨rfl, hv⟩ | ⟨_, hx⟩
      · cases hv; exact Int.le_trans (F _ sess hs) (M rfl _)
      · exact Int.le_trans (F i x hx) (M rfl i)
  | payoutRecord sid sess _ hs =>
      refine ⟨fun i x hx => ?_, fun i => Int.le_trans (N i) (M rfl i)⟩
      rcases upd_cases hx with ⟨rfl, hv⟩ | ⟨_, hx⟩
      · cases hv; exact Int.le_trans (F _ sess hs) (M rfl _)
      · exact Int.le_trans (F i x hx) (M rfl i)
  | payoutPauseRecord sid sess _ hs =>
      refine ⟨fun i x hx => ?_, fun i => Int.le_trans (N i) (M rfl i)⟩
      rcases upd_cases hx with ⟨rfl, hv⟩ | ⟨_, hx⟩
      · cases hv; exact Int.le_trans (F _ sess hs) (M rfl _)
      · exact Int.le_trans (F i x hx) (M rfl i)
  | close sid sess st o hs =>
      have Hs := swAmt_le sess.p1Open (s.bal (.phase1 sid)) (N sid)
      by_cases hb : closeForfeit sid sess o = true
      · refine ⟨fun i x hx => ?_, fun i => ?_⟩
        · rcases upd_cases hx with ⟨_, hv⟩ | ⟨e, hx⟩
          · cases hv
          · have := F i x hx; simp [hb, e] <;> omega
        · have Ni := N i
          by_cases e : i = sid
          · subst e; simp [hb] <;> omega
          · simp [hb, e] <;> omega
      · refine ⟨fun i x hx => ?_, fun i => ?_⟩
        · rcases upd_cases hx with ⟨_, hv⟩ | ⟨e, hx⟩
          · cases hv
          · have := F i x hx; simp [hb, e] <;> omega
        · have Ni := N i
          by_cases e : i = sid
          · subst e; simp [hb] <;> omega
          · simp [hb, e] <;> omega
  | payoutExit sid sess st r hs =>
      refine ⟨fun i x hx => ?_, fun i => Int.le_trans (N i) (M rfl i)⟩
      rcases upd_cases hx with ⟨rfl, hv⟩ | ⟨_, hx⟩
      · cases hv; exact Int.le_trans (F _ sess hs) (M rfl _)
      · exact Int.le_trans (F i x hx) (M rfl i)
  | payoutTopup sid sess st r hs =>
      refine ⟨fun i x hx => ?_, fun i => Int.le_trans (N i) (M rfl i)⟩
      rcases upd_cases hx with ⟨rfl, hv⟩ | ⟨_, hx⟩
      · cases hv; exact Int.le_trans (F _ sess hs) (M rfl _)
      · exact Int.le_trans (F i x hx) (M rfl i)
  | reclaim sid sess signer nfh hs =>
      have Hs := swAmt_le sess.p1Open (s.bal (.phase1 sid)) (N sid)
      by_cases hb : reclaimBack P s sid sess nfh = true
      · refine ⟨fun i x hx => ?_, fun i => ?_⟩
        · rcases upd_cases hx with ⟨_, hv⟩ | ⟨e, hx⟩
          · cases hv
          · have := F i x hx; simp [hb, e] <;> omega
        · have Ni := N i
          by_cases e : i = sid
          · subst e; simp [hb] <;> omega
          · simp [hb, e] <;> omega
      · refine ⟨fun i x hx => ?_, fun i => ?_⟩
        · rcases upd_cases hx with ⟨_, hv⟩ | ⟨e, hx⟩
          · cases hv
          · have := F i x hx; simp [hb, e] <;> omega
        · have Ni := N i
          by_cases e : i = sid
          · subst e; simp [hb] <;> omega
          · simp [hb, e] <;> omega
  | idle => exact ⟨F, N⟩
  | _ => exact ⟨fun i x hx => Int.le_trans (F i x hx) (M rfl i), fun i => Int.le_trans (N i) (M rfl i)⟩

theorem acct_step (hi : Inv P s) (h : Step P s op s') : AcctOK s'.sessions s'.outstanding s'.reserved := by
  have A := hi.acct
  cases h with
  | openSession sid root short rest dTop dRecip dAmount cap txc0 dNf _ _ hstake hnone =>
      refine acct_upd A sid _ _ _ ?_ ?_ <;> simp [hnone, sv, recTot] <;> omega
  | drawRole sid sess toPhase1 amt hs _ hdraw =>
      cases toPhase1 <;> refine acct_upd A sid _ _ _ ?_ ?_ <;> simp [hs, sv, recTot] <;> omega
  | attach sid sess st hs _ _ _ _ _ _ _ hout =>
      refine acct_upd A sid _ _ _ ?_ ?_ <;> simp [hs, sv, recTot] <;> omega
  | finalize sid sess st hs =>
      refine acct_upd A sid _ _ _ ?_ ?_ <;> simp [hs, sv, recTot]
  | noteTx sid sess k hs =>
      refine acct_upd A sid _ _ _ ?_ ?_ <;> simp [hs, sv, recTot]
  | payoutRecord sid sess _ hs =>
      refine acct_upd A sid _ _ _ ?_ ?_ <;> simp [hs, sv, recTot]
  | payoutPauseRecord sid sess _ hs =>
      refine acct_upd A sid _ _ _ ?_ ?_ <;> simp [hs, sv, recTot]
  | payoutExit sid sess st r hs =>
      refine acct_upd A sid _ _ _ ?_ ?_ <;> simp [hs, sv, recTot]
  | payoutTopup sid sess st r hs =>
      refine acct_upd A sid _ _ _ ?_ ?_ <;> simp [hs, sv, recTot]
  | close sid sess st o hs _ _ hrel hout =>
      refine acct_upd A sid none _ _ ?_ ?_ <;> simp [hs, sv] <;> omega
  | reclaim sid sess signer nfh hs _ hrel hout =>
      refine acct_upd A sid none _ _ ?_ ?_ <;> simp [hs, sv] <;> omega
  | _ => exact A

/-! ## tree and sessions -/

/-- V7 rollover: no step removes a tree, and a tree's leaves only grow at the front (appends go to the active
tree; op 65 creates a tree that did not exist and only flips the active tree's standby flag). -/
theorem trees_grow (h : Step P s op s') {k : Nat} {t : Tree} (hk : s.trees k = some t) :
    ∃ t', s'.trees k = some t' ∧ t.leaves <:+ t'.leaves := by
  have push : ∀ (t0 : Tree) (l : Leaf), s.trees s.active = some t0 →
      ∃ t', upd s.trees s.active (some (t0.push P l)) k = some t' ∧ t.leaves <:+ t'.leaves := by
    intro t0 l h0
    by_cases e : k = s.active
    · subst e; rw [h0] at hk; cases hk; exact ⟨_, upd_same .., List.suffix_cons _ _⟩
    · exact ⟨t, by rw [upd_other _ _ _ _ e, hk], List.suffix_refl _⟩
  cases h with
  | append leaf p _ _ _ _ t0 htree => exact push t0 leaf htree.1
  | appendRelay leaf p rl add _ _ _ _ _ _ t0 htree => exact push t0 leaf htree.1
  | payoutExit sid sess st r _ _ _ _ _ _ _ _ _ _ t0 htree => exact push t0 st.cOut htree.1
  | payoutTopup sid sess st r _ _ _ _ _ _ _ _ t0 htree => exact push t0 st.cOut htree.1
  | openTree payer t0 short ht _ _ hnew =>
      by_cases e : k = s.active
      · subst e; rw [ht] at hk; cases hk; exact ⟨_, upd_same .., List.suffix_refl _⟩
      · have e2 : k ≠ s.active + 1 := fun e2 => by rw [e2, hnew] at hk; cases hk
        exact ⟨t, by simp [upd, e, e2, hk], List.suffix_refl _⟩
  | _ => exact ⟨t, hk, List.suffix_refl _⟩

theorem push_ring (hP : 0 < P.ringLen) {t : Tree} (ht : t.ring = (history P t.leaves).take P.ringLen) (l : Leaf) :
    (t.push P l).ring = (history P (t.push P l).leaves).take P.ringLen := by
  simp only [Tree.push, history]; rw [ht, take_cons_take _ _ _ hP]

theorem ring_step (hP : 0 < P.ringLen) (hi : Inv P s) (h : Step P s op s') : TreeRingOK P s' := by
  have H : TreeRingOK P s := hi.ring
  unfold TreeRingOK at H ⊢
  cases h with
  | append leaf p _ _ _ _ t0 htree => exact upd_some_forall H (push_ring hP (H _ t0 htree.1) leaf)
  | appendRelay leaf p rl add _ _ _ _ _ _ t0 htree => exact upd_some_forall H (push_ring hP (H _ t0 htree.1) leaf)
  | payoutExit sid sess st r _ _ _ _ _ _ _ _ _ _ t0 htree =>
      exact upd_some_forall H (push_ring hP (H _ t0 htree.1) st.cOut)
  | payoutTopup sid sess st r _ _ _ _ _ _ _ _ t0 htree =>
      exact upd_some_forall H (push_ring hP (H _ t0 htree.1) st.cOut)
  | openTree payer t0 short ht =>
      exact upd_some_forall (upd_some_forall H rfl) (H _ t0 ht)
  | _ => exact H

theorem sessRing_step (hi : Inv P s) (h : Step P s op s') : SessRingOK P s' := by
  have H : ∀ i x, s.sessions i = some x →
      x.root ∈ x.birthRing ∧ x.birthRing = (history P x.birthLeaves).take P.ringLen ∧
        ∃ t, s'.trees x.tree = some t ∧ x.birthLeaves <:+ t.leaves :=
    fun i x hx =>
      let ⟨a, b, t, ht, c⟩ := hi.sessRing i x hx
      let ⟨t', ht', c'⟩ := trees_grow h ht
      ⟨a, b, t', ht', c.trans c'⟩
  cases h with
  | openSession sid root short rest _ _ _ _ _ _ k t _ _ hring =>
      exact upd_some_forall H ⟨hring.2, hi.ring k t hring.1, t, hring.1, List.suffix_refl _⟩
  | drawRole sid sess toPhase1 _ hs => cases toPhase1 <;> exact upd_some_forall H (H sid sess hs)
  | attach sid sess st hs => exact upd_some_forall H (H sid sess hs)
  | finalize sid sess st hs => exact upd_some_forall H (H sid sess hs)
  | noteTx sid sess k hs => exact upd_some_forall H (H sid sess hs)
  | payoutRecord sid sess _ hs => exact upd_some_forall H (H sid sess hs)
  | payoutPauseRecord sid sess _ hs => exact upd_some_forall H (H sid sess hs)
  | payoutExit sid sess st r hs => exact upd_some_forall H (H sid sess hs)
  | payoutTopup sid sess st r hs => exact upd_some_forall H (H sid sess hs)
  | close => exact upd_none_forall H
  | reclaim => exact upd_none_forall H
  | _ => exact H

theorem attached_step (hi : Inv P s) (h : Step P s op s') : AttachOK P s' := by
  have H := hi.attached
  cases h with
  | openSession => exact upd_some_forall H (by intro st hst; simp at hst)
  | drawRole sid sess toPhase1 _ hs =>
      cases toPhase1 <;> exact upd_some_forall H (fun st hst => H sid sess hs st hst)
  | attach sid sess st hs _ hv hroot =>
      exact upd_some_forall H (by intro st' hst; simp at hst; subst hst; exact ⟨hroot, hv⟩)
  | finalize sid sess st hs => exact upd_some_forall H (fun st hst => H sid sess hs st hst)
  | noteTx sid sess k hs => exact upd_some_forall H (fun st hst => H sid sess hs st hst)
  | payoutRecord sid sess _ hs => exact upd_some_forall H (fun st hst => H sid sess hs st hst)
  | payoutPauseRecord sid sess _ hs => exact upd_some_forall H (fun st hst => H sid sess hs st hst)
  | payoutExit sid sess st r hs => exact upd_some_forall H (fun st hst => H sid sess hs st hst)
  | payoutTopup sid sess st r hs => exact upd_some_forall H (fun st hst => H sid sess hs st hst)
  | close => exact upd_none_forall H
  | reclaim => exact upd_none_forall H
  | _ => exact H

theorem sessOk_step (hi : Inv P s) (h : Step P s op s') : SessOK P s' := by
  have H := hi.sessOk
  have C := hi.cfg.1
  cases h with
  | openSession sid root short rest dTop dRecip dAmount cap txc0 dNf _ _ hstake hnone hring hcapc hbirth hdl =>
      exact upd_some_forall H ⟨C, hbirth, hdl, by intro st hst; simp at hst, hcapc⟩
  | drawRole sid sess toPhase1 _ hs => cases toPhase1 <;> exact upd_some_forall H (H sid sess hs)
  | attach sid sess st hs _ _ _ _ hdecl _ _ _ hdnf =>
      obtain ⟨a, b, c, _, e⟩ := H sid sess hs
      exact upd_some_forall H ⟨a, b, c, by intro st' hst; simp at hst; subst hst; exact ⟨hdecl.1, hdecl.2.1, hdecl.2.2, hdnf⟩, e⟩
  | finalize sid sess st hs => exact upd_some_forall H (H sid sess hs)
  | noteTx sid sess k hs => exact upd_some_forall H (H sid sess hs)
  | payoutRecord sid sess _ hs => exact upd_some_forall H (H sid sess hs)
  | payoutPauseRecord sid sess _ hs => exact upd_some_forall H (H sid sess hs)
  | payoutExit sid sess st r hs => exact upd_some_forall H (H sid sess hs)
  | payoutTopup sid sess st r hs => exact upd_some_forall H (H sid sess hs)
  | close => exact upd_none_forall H
  | reclaim => exact upd_none_forall H
  | _ => exact H

theorem cfg_step (hi : Inv P s) (h : Step P s op s') :
    s'.cfgContrib ≤ P.maxContrib ∧ ∀ c e, s'.pendContrib = some (c, e) → c ≤ P.maxContrib := by
  cases h with
  | setContribNow signer c _ _ hmax => exact ⟨hmax, by intro c e h; simp at h⟩
  | setContribSchedule signer c _ _ hmax =>
      exact ⟨hi.cfg.1, by intro c' e h; simp at h; omega⟩
  | setContribActivate signer c eta _ hp => exact ⟨hi.cfg.2 c eta hp, by intro c e h; simp at h⟩
  | setContribCancel => exact ⟨hi.cfg.1, by intro c e h; simp at h⟩
  | _ => exact hi.cfg

/-! ## nullifiers -/

theorem nf_step (hi : Inv P s) (h : Step P s op s') :
    (∀ n, n ∈ s'.paidLog ↔ (s'.nullifiers n).isSome) ∧ s'.paidLog.Nodup := by
  have H := hi.nfLog
  have N := hi.paidNd
  have fresh : ∀ (st : Stmt) (sid : SessId), s.nullifiers st.nf = none →
      (∀ n, n ∈ st.nf :: s.paidLog ↔ (upd s.nullifiers st.nf (some sid) n).isSome) ∧ (st.nf :: s.paidLog).Nodup := by
    intro st sid hnf
    refine ⟨fun n => ?_, ?_⟩
    · by_cases hn : n = st.nf
      · subst hn; simp
      · simp [List.mem_cons, hn, upd_other _ _ _ _ hn, H n]
    · rw [List.nodup_cons]
      refine ⟨fun hm => ?_, N⟩
      have := (H st.nf).1 hm
      simp [hnf] at this
  cases h with
  | payoutExit sid sess st r _ _ _ _ hnf => exact fresh st sid hnf
  | payoutTopup sid sess st r _ _ _ _ hnf => exact fresh st sid hnf
  | _ => exact ⟨H, N⟩

/-! ## deposits -/

theorem dep_step (hi : Inv P s) (h : Step P s op s') :
    (∀ l a, (l, a) ∈ s'.depLog → (s'.seen l).isSome) ∧ (s'.depLog.map Prod.fst).Nodup ∧
    (∀ l p, s'.pendings l = some p → l = P.commit p.pre p.amount ∧ (l, p.amount) ∈ s'.depLog) := by
  have S := hi.depSeen
  have N := hi.depNd
  have Pk := hi.pendOk
  have seenUpd : ∀ (k : Leaf) (v : Addr), ∀ l a, (l, a) ∈ s.depLog → (upd s.seen k (some v) l).isSome := by
    intro k v l a hm
    by_cases hl : l = k
    · subst hl; simp
    · rw [upd_other _ _ _ _ hl]; exact S l a hm
  have pendNone : ∀ k, ∀ l p, upd s.pendings k none l = some p → l = P.commit p.pre p.amount ∧ (l, p.amount) ∈ s.depLog := by
    intro k l p hp
    rcases upd_cases hp with ⟨_, hv⟩ | ⟨_, hp⟩
    · cases hv
    · exact Pk l p hp
  have fresh : ∀ (pre : Pre) (amount : Nat) (v : Addr) (q : Pending), q.pre = pre → q.amount = amount →
      s.seen (P.commit pre amount) = none →
      (∀ l a, (l, a) ∈ (P.commit pre amount, amount) :: s.depLog → (upd s.seen (P.commit pre amount) (some v) l).isSome) ∧
      (((P.commit pre amount, amount) :: s.depLog).map Prod.fst).Nodup ∧
      (∀ l p, upd s.pendings (P.commit pre amount) (some q) l = some p →
        l = P.commit p.pre p.amount ∧ (l, p.amount) ∈ (P.commit pre amount, amount) :: s.depLog) := by
    intro pre amount v q hq1 hq2 hseen
    refine ⟨?_, ?_, ?_⟩
    · intro l a hm
      rcases List.mem_cons.1 hm with h1 | h1
      · cases h1; simp
      · exact seenUpd _ _ l a h1
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, N⟩
      obtain ⟨⟨l, a⟩, hm', rfl⟩ := List.mem_map.1 hm
      have := S _ _ hm'
      simp [hseen] at this
    · intro l p hp
      rcases upd_cases hp with ⟨rfl, hv⟩ | ⟨_, hp⟩
      · cases hv; subst hq1; subst hq2; simp
      · exact ⟨(Pk l p hp).1, List.mem_cons_of_mem _ (Pk l p hp).2⟩
  cases h with
  | depositSelf payer pre amount claimed r1 r2 _ _ _ hseen => exact fresh pre amount payer _ rfl rfl hseen
  | depositRelay payer relayer pre amount claimed r1 r2 u0 _ _ _ _ _ _ hseen =>
      exact fresh pre amount payer _ rfl rfl hseen
  | depositLegacy payer pre amount r => exact ⟨seenUpd _ _, N, Pk⟩
  | append leaf p => exact ⟨S, N, pendNone leaf⟩
  | appendRelay leaf p => exact ⟨S, N, pendNone leaf⟩
  | refund leaf p => exact ⟨S, N, pendNone leaf⟩
  | refundRelay leaf p => exact ⟨S, N, pendNone leaf⟩
  | _ => exact ⟨S, N, Pk⟩

theorem pend_step (hi : Inv P s) (h : Step P s op s') :
    (∀ l, 0 ≤ s'.bal (.pendAcct l)) ∧ PendOK P s' := by
  have N := hi.pendNN
  have E := hi.pendEsc
  have C := hi.cfg.1
  have M : op ≠ .append → op ≠ .refund → ∀ l, s.bal (.pendAcct l) ≤ s'.bal (.pendAcct l) :=
    fun h1 h2 l => bal_mono h _ ⟨h1, h2⟩
  have keep : (∀ l, s.bal (.pendAcct l) ≤ s'.bal (.pendAcct l)) → ∀ l p rl, s.pendings l = some p →
      p.relayer = some rl → ((p.r1 + p.charged + p.budget : Nat) : Int) ≤ s'.bal (.pendAcct l) ∧
        p.budget = ceiling P ∧ p.r2 ≤ P.rent33 ∧ rl ≠ p.payer ∧ p.charged ≤ P.maxContrib ∧ p.units ≤ 2 :=
    fun hm l p rl hp hrl => let ⟨a, b, c, d, f⟩ := E l p rl hp hrl; ⟨Int.le_trans a (hm l), b, c, d, f⟩
  cases h with
  | depositSelf payer pre amount claimed r1 r2 =>
      have M' := M (by intro h; cases h) (by intro h; cases h)
      refine ⟨fun l => Int.le_trans (N l) (M' l), fun l p rl hp hrl => ?_⟩
      rcases upd_cases hp with ⟨rfl, hv⟩ | ⟨_, hp⟩
      · cases hv; simp at hrl
      · exact keep M' l p rl hp hrl
  | depositRelay payer relayer pre amount claimed r1 r2 u0 hrel hu0 hr2 =>
      have M' := M (by intro h; cases h) (by intro h; cases h)
      refine ⟨fun l => Int.le_trans (N l) (M' l), fun l p rl hp hrl => ?_⟩
      rcases upd_cases hp with ⟨rfl, hv⟩ | ⟨_, hp⟩
      · cases hv
        simp only [Option.some.injEq] at hrl
        subst hrl
        refine ⟨?_, rfl, hr2, hrel, C, hu0⟩
        have := N (P.commit pre amount)
        simp; omega
      · exact keep M' l p rl hp hrl
  | append leaf q hq hself =>
      refine ⟨fun l => ?_, fun l p rl hp hrl => ?_⟩
      · by_cases e : l = leaf
        · subst e; have := N l; simp <;> omega
        · have := N l; simp [e] <;> omega
      · rcases upd_cases hp with ⟨_, hv⟩ | ⟨e, hp⟩
        · cases hv
        · obtain ⟨a, b, c, d, f⟩ := E l p rl hp hrl
          exact ⟨by simp [e]; omega, b, c, d, f⟩
  | appendRelay leaf q rl' add hq hrl' _ _ hk hesc =>
      refine ⟨fun l => ?_, fun l p rl hp hrl => ?_⟩
      · by_cases e : l = leaf
        · subst e; have := N l; simp; omega
        · have := N l; simp [e] <;> omega
      · rcases upd_cases hp with ⟨_, hv⟩ | ⟨e, hp⟩
        · cases hv
        · obtain ⟨a, b, c, d, f⟩ := E l p rl hp hrl
          exact ⟨by simp [e]; omega, b, c, d, f⟩
  | refund leaf q hq hself =>
      refine ⟨fun l => ?_, fun l p rl hp hrl => ?_⟩
      · by_cases e : l = leaf
        · subst e; have := N l; simp <;> omega
        · have := N l; simp [e] <;> omega
      · rcases upd_cases hp with ⟨_, hv⟩ | ⟨e, hp⟩
        · cases hv
        · obtain ⟨a, b, c, d, f⟩ := E l p rl hp hrl
          exact ⟨by simp [e]; omega, b, c, d, f⟩
  | refundRelay leaf q rl' extra hq hrl' _ _ _ _ hb hesc =>
      refine ⟨fun l => ?_, fun l p rl hp hrl => ?_⟩
      · by_cases e : l = leaf
        · subst e; have := N l; simp; omega
        · have := N l; simp [e] <;> omega
      · rcases upd_cases hp with ⟨_, hv⟩ | ⟨e, hp⟩
        · cases hv
        · obtain ⟨a, b, c, d, f⟩ := E l p rl hp hrl
          exact ⟨by simp [e]; omega, b, c, d, f⟩
  | idle => exact ⟨N, E⟩
  | _ =>
      have M' := M (by intro h; cases h) (by intro h; cases h)
      exact ⟨fun l => Int.le_trans (N l) (M' l), keep M'⟩

/-! ## governance moves -/

theorem move_step (hi : Inv P s) (h : Step P s op s') :
    ∀ m, s'.move = some m → m.eta = m.schedAt + P.timelock ∧ m.schedAt ≤ s'.now ∧ m.dest ≠ .float := by
  have H := hi.moveOk
  cases h with
  | moveSchedule signer kind dest amt _ _ _ _ hdest =>
      intro m hm; simp at hm; subst hm; exact ⟨by simp, by simp, hdest⟩
  | moveCancel => intro m hm; simp at hm
  | moveActivate51 => intro m hm; simp at hm
  | moveActivate61 => intro m hm; simp at hm
  | moveActivate62 => intro m hm; simp at hm
  | tick now' slot' h1 _ =>
      intro m hm
      have := H m hm
      exact ⟨this.1, by simp; omega, this.2.2⟩
  | _ => exact H

/-! ## the G9 ghost and the birth slot -/

/-- A payout keeps `PaidOK`: the paying record becomes `paid`, and no other live record can be named by the
fresh tombstone. -/
theorem paid_payout (H : PaidOK s) (sid : SessId) (sess : Session) (st : Stmt)
    (hst : sess.stmt = some st) (hfin : sess.finalized = true) (hnf : s.nullifiers st.nf = none) :
    ∀ i x, upd s.sessions sid (some { sess with paid := true }) i = some x →
      (x.stmt = none → x.finalized = false ∧ x.paid = false) ∧
      (∀ st', x.stmt = some st' →
        (x.finalized = true → upd s.nullifiers st.nf (some sid) st'.nf = some i → x.paid = true) ∧
        (x.paid = true → x.finalized = true ∧ upd s.nullifiers st.nf (some sid) st'.nf = some i)) := by
  intro i x hx
  rcases upd_cases hx with ⟨rfl, hv⟩ | ⟨hne, hx⟩
  · cases hv
    refine ⟨fun h => by simp [hst] at h, fun st' hst' => ?_⟩
    simp only [hst, Option.some.injEq] at hst'
    subst hst'
    exact ⟨fun _ _ => rfl, fun _ => ⟨hfin, upd_same _ _ _⟩⟩
  · obtain ⟨A, B⟩ := H i x hx
    refine ⟨A, fun st' hst' => ?_⟩
    obtain ⟨B1, B2⟩ := B st' hst'
    by_cases e : st'.nf = st.nf
    · rw [e, upd_same]
      refine ⟨fun _ h => ?_, fun hp => ?_⟩
      · simp only [Option.some.injEq] at h; exact absurd h.symm hne
      · have := (B2 hp).2; rw [e, hnf] at this; cases this
    · rw [upd_other _ _ _ _ e]; exact ⟨B1, B2⟩

theorem paid_step (hi : Inv P s) (h : Step P s op s') : PaidOK s' := by
  have H := hi.paidOk
  cases h with
  | openSession sid root short rest dTop dRecip dAmount cap txc0 =>
      exact upd_some_forall H ⟨fun _ => ⟨rfl, rfl⟩, fun st hst => by simp at hst⟩
  | drawRole sid sess toPhase1 _ hs => cases toPhase1 <;> exact upd_some_forall H (H sid sess hs)
  | attach sid sess st hs hna =>
      obtain ⟨hf, hp⟩ := (H sid sess hs).1 hna
      exact upd_some_forall H ⟨fun h => by simp at h, fun st' _ =>
        ⟨fun h => by simp [hf] at h, fun h => by simp [hp] at h⟩⟩
  | finalize sid sess st hs hst _ hnf =>
      refine upd_some_forall H ⟨fun h => by simp [hst] at h, fun st' hst' => ?_⟩
      simp only [hst, Option.some.injEq] at hst'
      subst hst'
      have hp : sess.paid = false := by
        cases e : sess.paid
        · rfl
        · have := ((H sid sess hs).2 _ hst).2 e; rw [hnf] at this; cases this.2
      exact ⟨fun _ h => (by rw [hnf] at h; cases h), fun h => (by simp [hp] at h)⟩
  | noteTx sid sess k hs => exact upd_some_forall H (H sid sess hs)
  | payoutRecord sid sess _ hs => exact upd_some_forall H (H sid sess hs)
  | payoutPauseRecord sid sess _ hs => exact upd_some_forall H (H sid sess hs)
  | payoutExit sid sess st r hs hst hfin _ hnf => exact paid_payout H sid sess st hst hfin hnf
  | payoutTopup sid sess st r hs hst hfin _ hnf => exact paid_payout H sid sess st hst hfin hnf
  | close => exact upd_none_forall H
  | reclaim => exact upd_none_forall H
  | _ => exact H

theorem slot_mono (h : Step P s op s') : s.slot ≤ s'.slot := by
  cases h with
  | tick now' slot' _ h2 => exact h2
  | _ => exact Nat.le_refl _

theorem born_step (hi : Inv P s) (h : Step P s op s') : ∀ i x, s'.sessions i = some x → x.born ≤ s'.slot := by
  have H : ∀ i x, s.sessions i = some x → x.born ≤ s'.slot :=
    fun i x hx => Nat.le_trans (hi.bornOk i x hx) (slot_mono h)
  cases h with
  | openSession => exact upd_some_forall H (Nat.le_refl _)
  | drawRole sid sess toPhase1 _ hs => cases toPhase1 <;> exact upd_some_forall H (H sid sess hs)
  | attach sid sess st hs => exact upd_some_forall H (H sid sess hs)
  | finalize sid sess st hs => exact upd_some_forall H (H sid sess hs)
  | noteTx sid sess k hs => exact upd_some_forall H (H sid sess hs)
  | payoutRecord sid sess _ hs => exact upd_some_forall H (H sid sess hs)
  | payoutPauseRecord sid sess _ hs => exact upd_some_forall H (H sid sess hs)
  | payoutExit sid sess st r hs => exact upd_some_forall H (H sid sess hs)
  | payoutTopup sid sess st r hs => exact upd_some_forall H (H sid sess hs)
  | close => exact upd_none_forall H
  | reclaim => exact upd_none_forall H
  | _ => exact H

/-! ## the G14 late flag -/

/-- A tombstone, once written, stays (nullifiers only grow). -/
theorem nulls_mono (h : Step P s op s') (n : Nf) (hn : (s.nullifiers n).isSome) : (s'.nullifiers n).isSome := by
  cases h with
  | payoutExit sid sess st r =>
      by_cases e : n = st.nf
      · subst e; simp
      · simpa [upd_other _ _ _ _ e] using hn
  | payoutTopup sid sess st r =>
      by_cases e : n = st.nf
      · subst e; simp
      · simpa [upd_other _ _ _ _ e] using hn
  | _ => exact hn

theorem late_step (hi : Inv P s) (h : Step P s op s') : LateOK s' := by
  have H := hi.lateOk
  have K : ∀ i x, s.sessions i = some x →
      (x.late = true → x.finalized = false ∧ (s'.nullifiers x.dNf).isSome) ∧
      (x.stmt.isSome = true → x.p1Open = false) := by
    intro i x hx
    obtain ⟨A, B⟩ := H i x hx
    refine ⟨fun hl => ?_, B⟩
    obtain ⟨f, hn⟩ := A hl
    exact ⟨f, nulls_mono h _ hn⟩
  cases h with
  | openSession => exact upd_some_forall K ⟨fun h => ⟨rfl, h⟩, fun h => by simp at h⟩
  | drawRole sid sess toPhase1 _ hs hphase =>
      obtain ⟨A, B⟩ := K sid sess hs
      cases toPhase1
      · exact upd_some_forall K ⟨A, B⟩
      · have hn := hphase.1 rfl
        exact upd_some_forall K ⟨A, fun h => by simp [hn] at h⟩
  | attach sid sess st hs hna =>
      exact upd_some_forall K ⟨(K sid sess hs).1, fun _ => rfl⟩
  | finalize sid sess st hs hst _ hnf =>
      obtain ⟨A, B⟩ := K sid sess hs
      refine upd_some_forall K ⟨fun hl => ?_, B⟩
      have hn := (H sid sess hs).1 hl |>.2
      rw [← ((hi.sessOk sid sess hs).2.2.2.1 st hst).2.2.2, hnf] at hn; cases hn
  | noteTx sid sess k hs => exact upd_some_forall K (K sid sess hs)
  | payoutRecord sid sess _ hs => exact upd_some_forall K (K sid sess hs)
  | payoutPauseRecord sid sess _ hs => exact upd_some_forall K (K sid sess hs)
  | payoutExit sid sess st r hs hst hfin =>
      obtain ⟨A, B⟩ := K sid sess hs
      refine upd_some_forall K ⟨fun hl => ?_, B⟩
      have := (A hl).1; rw [hfin] at this; cases this
  | payoutTopup sid sess st r hs hst hfin =>
      obtain ⟨A, B⟩ := K sid sess hs
      refine upd_some_forall K ⟨fun hl => ?_, B⟩
      have := (A hl).1; rw [hfin] at this; cases this
  | close => exact upd_none_forall K
  | reclaim => exact upd_none_forall K
  | _ => exact K

/-! ## assembly -/

theorem inv_step (hP : 0 < P.ringLen) (hi : Inv P s) (h : Step P s op s') : Inv P s' :=
  have hp := pool_step hi h
  have hn := nf_step hi h
  have hd := dep_step hi h
  have h1 := phase1_step hi h
  have he := pend_step hi h
  { float := float_step hi h
    ledger := hp.1
    giftNN := hp.2.1
    trk := hp.2.2
    ring := ring_step hP hi h
    sessRing := sessRing_step hi h
    attached := attached_step hi h
    sessOk := sessOk_step hi h
    acct := acct_step hi h
    front := h1.1
    nn := h1.2
    pendNN := he.1
    pendEsc := he.2
    cfg := cfg_step hi h
    nfLog := hn.1
    paidNd := hn.2
    depSeen := hd.1
    depNd := hd.2.1
    pendOk := hd.2.2
    moveOk := move_step hi h
    paidOk := paid_step hi h
    bornOk := born_step hi h
    lateOk := late_step hi h }

theorem inv_init (h : Init P s) : Inv P s where
  float := by rw [h.float, h.res]; omega
  ledger := by rw [h.pool, h.trk, h.gift]; omega
  giftNN := by rw [h.gift]; omega
  trk := by rw [h.trk, h.gin, h.gout]; omega
  ring := by
    intro k t hk
    by_cases e : k = 0
    · subst e; rw [h.tree0] at hk; cases hk; rfl
    · rw [h.trees k e] at hk; cases hk
  sessRing := by intro i x hx; rw [h.sess i] at hx; cases hx
  attached := by intro i x hx; rw [h.sess i] at hx; cases hx
  sessOk := by intro i x hx; rw [h.sess i] at hx; cases hx
  acct := ⟨[], List.nodup_nil, fun i hi => absurd (h.sess i) hi, by rw [h.out]; rfl, by rw [h.res]; rfl⟩
  front := by intro i x hx; rw [h.sess i] at hx; cases hx
  nn := fun i => by have := (h.zero i).2.1; omega
  pendNN := fun l => by have := h.zeroP l; omega
  pendEsc := by intro l p rl hp; rw [h.pends l] at hp; cases hp
  cfg := ⟨h.cfg, by intro c e he; rw [h.pcfg] at he; cases he⟩
  nfLog := by intro n; rw [h.paid, h.nulls n]; simp
  paidNd := by rw [h.paid]; exact List.nodup_nil
  depSeen := by intro l a hm; rw [h.dep] at hm; cases hm
  depNd := by rw [h.dep]; exact List.nodup_nil
  pendOk := by intro l p hp; rw [h.pends l] at hp; cases hp
  moveOk := by intro m hm; rw [h.move] at hm; cases hm
  paidOk := by intro i x hx; rw [h.sess i] at hx; cases hx
  bornOk := by intro i x hx; rw [h.sess i] at hx; cases hx
  lateOk := by intro i x hx; rw [h.sess i] at hx; cases hx

/-- Every reachable state satisfies the invariant. -/
theorem reach_inv (hP : 0 < P.ringLen) (h : Reach P s) : Inv P s := by
  induction h with
  | init s hs => exact inv_init hs
  | step s s' op _ hst ih => exact inv_step hP ih hst

/-- Reachability is closed under any number of further steps. -/
theorem reach_star (h : Reach P s) (hs : Star P s s') : Reach P s' := by
  induction hs with
  | refl => exact h
  | step s s' s'' op hst _ ih => exact ih (Reach.step s s' op h hst)

end LeanPool
