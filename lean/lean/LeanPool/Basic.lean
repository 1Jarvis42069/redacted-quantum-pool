/-!
# Basic: accounts, lamport transfers, sums

Every lamport movement in the model is a `Xfer` (source, destination, amount). A state's balances are
changed only by `applyAll`, so conservation is proved once here and reused for every operation.
Balances are `Int` so the model never has to say what Solana does on an underflow: each operation
carries the guard the Rust code checks, and the model is more permissive where the runtime would abort
(that only adds behaviours, which is the safe direction for the safety theorems).
-/
namespace LeanPool

abbrev Addr := Nat
abbrev Leaf := Nat
abbrev Root := Nat
abbrev Nf   := Nat
abbrev Pre  := Nat

/-- A session is the PDA family `[b"r4", payer, input digest, role]`, so its id is (payer, digest). -/
structure SessId where
  payer  : Addr
  digest : Nat
deriving DecidableEq, Repr

/-- Accounts whose lamports the model tracks. `wallet` is every account the program does not own. -/
inductive Acct where
  | pool                    -- `[b"pool-r4"]`, user deposits
  | float                   -- `[b"float-r4"]`, fronts session rent, holds contributions
  | wallet   (a : Addr)     -- any account outside the program (payers, recipients, governance dests)
  | sessRent (s : SessId)   -- float-fronted session account (role 3)
  | phase1   (s : SessId)   -- float-fronted input/progress/output (roles 0,1,2), swept at op 39
  | cache    (s : SessId)   -- float-fronted cache (role 4), created after op 39
  | stake    (s : SessId)   -- payer-funded query buffer (role 5)
  | nullAcct (n : Nf)       -- nullifier tombstone `[b"nullifier", pool, nfhash]`
  | pendAcct (l : Leaf)     -- `[b"pend-r4", leaf]`
  | tree     (k : Nat)      -- V7 rollover: note tree k (`[b"notetree-r4", k LE]`, k ≥ 1; op 65 funds its rent)
  | seenAcct (l : Leaf)     -- `[b"seen-r4", leaf]`
deriving DecidableEq, Repr

abbrev Bal := Acct → Int

structure Xfer where
  src : Acct
  dst : Acct
  amt : Nat

/-- One transfer. Written as two indicator additions so the sum lemma applies twice. -/
def xfer (b : Bal) (t : Xfer) : Bal := fun a =>
  (b a + (if a = t.src then -(t.amt : Int) else 0)) + (if a = t.dst then (t.amt : Int) else 0)

def applyAll (b : Bal) : List Xfer → Bal
  | [] => b
  | t :: ts => applyAll (xfer b t) ts

@[simp] theorem applyAll_nil (b : Bal) : applyAll b [] = b := rfl
@[simp] theorem applyAll_cons (b : Bal) (t : Xfer) (ts : List Xfer) :
    applyAll b (t :: ts) = applyAll (xfer b t) ts := rfl
@[simp] theorem xfer_apply (b : Bal) (t : Xfer) (a : Acct) :
    xfer b t a = (b a + (if a = t.src then -(t.amt : Int) else 0)) + (if a = t.dst then (t.amt : Int) else 0) := rfl

theorem applyAll_append (b : Bal) (ts us : List Xfer) :
    applyAll b (ts ++ us) = applyAll (applyAll b ts) us := by
  induction ts generalizing b with
  | nil => rfl
  | cons t ts ih => simp [ih]

def sumOver (L : List Acct) (b : Bal) : Int := (L.map b).sum

/-- Adding `c` at one account changes a duplicate-free sum by `c` exactly when that account is listed. -/
theorem sumOver_add_ind (L : List Acct) (hL : L.Nodup) (b : Bal) (x : Acct) (c : Int) :
    sumOver L (fun a => b a + (if a = x then c else 0)) = sumOver L b + (if x ∈ L then c else 0) := by
  induction L with
  | nil => simp [sumOver]
  | cons y ys ih =>
    rw [List.nodup_cons] at hL
    have ih' := ih hL.2
    simp only [sumOver, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    by_cases hyx : y = x
    · subst hyx
      have : y ∉ ys := hL.1
      simp [this]; omega
    · have hm : (x ∈ y :: ys) ↔ x ∈ ys := by
        simp only [List.mem_cons]; constructor
        · rintro (h | h)
          · exact absurd h.symm hyx
          · exact h
        · exact Or.inr
      simp only [hyx, ite_false, hm]; omega

theorem sumOver_xfer (L : List Acct) (hL : L.Nodup) (b : Bal) (t : Xfer)
    (hs : t.src ∈ L) (hd : t.dst ∈ L) : sumOver L (xfer b t) = sumOver L b := by
  have h1 := sumOver_add_ind L hL (fun a => b a + (if a = t.src then -(t.amt : Int) else 0)) t.dst t.amt
  have h2 := sumOver_add_ind L hL b t.src (-(t.amt : Int))
  simp only [hs, hd, ite_true] at h1 h2
  show sumOver L (fun a => (b a + (if a = t.src then -(t.amt : Int) else 0)) + (if a = t.dst then (t.amt : Int) else 0)) = _
  rw [h1, h2]; omega

/-- Conservation over any duplicate-free list that contains both ends of every transfer. -/
theorem sumOver_applyAll (L : List Acct) (hL : L.Nodup) (b : Bal) (ts : List Xfer)
    (h : ∀ t ∈ ts, t.src ∈ L ∧ t.dst ∈ L) : sumOver L (applyAll b ts) = sumOver L b := by
  induction ts generalizing b with
  | nil => rfl
  | cons t ts ih =>
    simp only [applyAll_cons]
    rw [ih (xfer b t) (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    exact sumOver_xfer L hL b t (h t (List.mem_cons_self ..)).1 (h t (List.mem_cons_self ..)).2

/-- Frame: an account no transfer touches keeps its balance. -/
theorem applyAll_frame (b : Bal) (ts : List Xfer) (a : Acct)
    (h : ∀ t ∈ ts, t.src ≠ a ∧ t.dst ≠ a) : applyAll b ts a = b a := by
  induction ts generalizing b with
  | nil => rfl
  | cons t ts ih =>
    simp only [applyAll_cons]
    rw [ih (xfer b t) (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    have ht := h t (List.mem_cons_self ..)
    have h1 : (a = t.src) = False := propext ⟨fun e => ht.1 e.symm, False.elim⟩
    have h2 : (a = t.dst) = False := propext ⟨fun e => ht.2 e.symm, False.elim⟩
    simp [h1, h2]

/-- An account that no transfer debits does not lose lamports. -/
theorem applyAll_mono (b : Bal) (ts : List Xfer) (a : Acct)
    (h : ∀ t ∈ ts, t.src ≠ a) : b a ≤ applyAll b ts a := by
  induction ts generalizing b with
  | nil => exact Int.le_refl _
  | cons t ts ih =>
    simp only [applyAll_cons]
    refine Int.le_trans ?_ (ih (xfer b t) (fun u hu => h u (List.mem_cons_of_mem _ hu)))
    have ht := h t (List.mem_cons_self ..)
    have h1 : (a = t.src) = False := propext ⟨fun e => ht e.symm, False.elim⟩
    simp only [xfer_apply, h1, ite_false]
    split <;> omega

/-- Point update of a function. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : upd f k v k = v := by
  simp [upd]
theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) (k x : α) (v : β) (h : x ≠ k) :
    upd f k v x = f x := by simp [upd, h]

end LeanPool
