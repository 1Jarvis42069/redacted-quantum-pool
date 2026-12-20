import PoolPure
import LeanPool.Model
/-!
# The extracted Rust helpers match the model

`PoolPure/PoolPure.lean` is the unedited Aeneas output for functions copied byte for byte from `lifecycle.rs` at
V7 c9128a8 (lines 159-162, 241, 270, 386, 494-497, 991-1021, 2467-2485, and the r29 rows below; see ../make-crate.sh). For every
input each theorem below says the function never fails (no panic, no overflow abort) and returns exactly the
model's guard and update:

* `valid_suite` accepts exactly the suites (3, 28, 0) and (4, 42, 0).
* `free_after_reserve` is `Step.openSession.hadmit`.
* `admit_t` is `hadmit` plus the updates `reserved + rest`, `outstanding + short` (with no u64 overflow).
* `draw_t` is `Step.drawRole.hdraw` (amt > 0) plus its updates. One edge: `floor.saturating_add(reserved)` also
  accepts `lamports = u64::MAX` when `floor + reserved` overflows; no account can hold u64::MAX lamports.
* `release_t` / `return_t` are `hrel` / `hout` and the subtractions of attach, close and reclaim.
* `gov_float_amount` is `moveActivate62` (`hres`, `hout`, float − floor) and `moveActivate61` (the take, > 0).
* `lost_race` is the model's `lostRace` at the declared hash.
* `stake_fate` is the model's `reclaimBack` (op 45: `stakeBack`, the r3 D1 `ownedBack` or the V7 B2 `pauseBack`, each
  read from a recorded bit) and `!closeForfeit`
  (op 42), the model functions themselves.
  Status 2 is the only tombstone status a reachable state holds: op 41 writes 1 and then 2 in one instruction.
-/
open Aeneas Aeneas.Std Result

namespace pool_pure

theorem u64_le_max (x : Std.U64) : x.val ≤ U64.max := by
  have := x.hBounds; simp at this; rw [U64.max_eq]; omega

theorem sat_sub_val (x y : Std.U64) : (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have hl := x.hBounds
  simp only [UScalar.val] at hl
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem sat_add_val (x y : Std.U64) : (core.num.U64.saturating_add x y).val = min U64.max (x.val + y.val) := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
  rw [U64.max_eq]
  have : UScalar.max UScalarTy.U64 = 18446744073709551615 := by simp [UScalar.max]; exact U64.max_eq
  rw [this, Nat.mod_eq_of_lt (by simp <;> omega)]

theorem check_true (id : Std.U32) : check id true = ok (core.result.Result.Ok ()) := by
  simp [check]

theorem u32_add_small (x y : Std.U32) (h : x.val + y.val ≤ 1000) : ∃ z, x + y = ok z := by
  have hb : UScalar.check_bounds UScalarTy.U32 (x.val + y.val) := by
    simp [UScalar.check_bounds]; omega
  refine ⟨UScalar.ofNatCore (x.val + y.val) (UScalar.check_bounds_imp_inBounds hb), ?_⟩
  show UScalar.tryMk _ (x.val + y.val) = _
  have hl : x.val + y.val < 4294967296 := by omega
  simp [UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption, hl]

theorem check_false_short : ∃ e, check G_FLOAT_SHORT false = ok (core.result.Result.Err e) := by
  obtain ⟨z, hz⟩ := u32_add_small 100#u32 G_FLOAT_SHORT (by simp [G_FLOAT_SHORT])
  simp only [check, Bool.false_eq_true, ↓reduceIte, hz, bind_ok]
  exact ⟨_, rfl⟩

theorem check_false_active : ∃ e, check G_SESSIONS_ACTIVE false = ok (core.result.Result.Err e) := by
  obtain ⟨z, hz⟩ := u32_add_small 100#u32 G_SESSIONS_ACTIVE (by simp [G_SESSIONS_ACTIVE])
  simp only [check, Bool.false_eq_true, ↓reduceIte, hz, bind_ok]
  exact ⟨_, rfl⟩

theorem check_short (b : Bool) : ∃ e, check G_FLOAT_SHORT b =
    ok (if b then core.result.Result.Ok () else core.result.Result.Err e) := by
  obtain ⟨e, he⟩ := check_false_short
  cases b
  · exact ⟨e, by simpa using he⟩
  · exact ⟨e, by simp [check_true]⟩

theorem check_active (b : Bool) : ∃ e, check G_SESSIONS_ACTIVE b =
    ok (if b then core.result.Result.Ok () else core.result.Result.Err e) := by
  obtain ⟨e, he⟩ := check_false_active
  cases b
  · exact ⟨e, by simpa using he⟩
  · exact ⟨e, by simp [check_true]⟩

theorem free_after_reserve_spec (lamports floor reserved need : Std.U64) :
    ∃ b, free_after_reserve lamports floor reserved need = ok b ∧
      (b = true ↔ need.val = 0 ∨ floor.val + reserved.val + need.val ≤ lamports.val) := by
  unfold free_after_reserve
  simp only [lift, bind_ok, ok.injEq, exists_eq_left', decide_eq_true_eq, ge_iff_le, UScalar.le_equiv,
    sat_sub_val]
  omega

theorem valid_suite_spec (suite_id min_queries : Std.U8) (cache_slots : Std.U16) :
    ∃ b, valid_suite suite_id min_queries cache_slots = ok b ∧
      (b = true ↔ (suite_id.val = 3 ∧ min_queries.val = 28 ∧ cache_slots.val = 0) ∨
                  (suite_id.val = 4 ∧ min_queries.val = 42 ∧ cache_slots.val = 0)) := by
  unfold valid_suite
  simp only [SUITE_T128_NC, QUERIES_T128, SUITE_T192_NC, QUERIES_T192]
  split_ifs <;> simp_all [UScalar.eq_equiv]

/-- The op 43 admission rule with no u64 overflow. -/
def AdmitOK (lam fl res out sh re : Nat) : Prop :=
  sh + re ≤ U64.max ∧ (sh + re = 0 ∨ fl + res + (sh + re) ≤ lam) ∧ res + re ≤ U64.max ∧ out + sh ≤ U64.max

theorem admit_t_spec (lam fl res out sh re : Std.U64) :
    ∃ x, admit_t lam fl res out sh re = ok x ∧ match x with
      | .Ok (r, o) => AdmitOK lam.val fl.val res.val out.val sh.val re.val ∧
          r.val = res.val + re.val ∧ o.val = out.val + sh.val
      | .Err _ => ¬ AdmitOK lam.val fl.val res.val out.val sh.val re.val := by
  unfold admit_t AdmitOK
  have s1 := U64.checked_add_bv_spec sh re
  have s2 := U64.checked_add_bv_spec res re
  have s3 := U64.checked_add_bv_spec out sh
  cases h1 : U64.checked_add sh re with
  | none =>
      rw [h1] at s1
      simp [lift, h1, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
        core.convert.FromSame.from]
      omega
  | some need =>
      rw [h1] at s1
      obtain ⟨b, hb, hbi⟩ := free_after_reserve_spec lam fl res need
      obtain ⟨e, he⟩ := check_short b
      cases b with
      | false =>
          simp [lift, h1, hb, he, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
            core.convert.FromSame.from]
          simp at hbi; omega
      | true =>
          simp at hbi
          cases h2 : U64.checked_add res re with
          | none =>
              rw [h2] at s2
              simp [lift, h1, h2, hb, he, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
                core.convert.FromSame.from]
              omega
          | some v1 =>
              rw [h2] at s2
              cases h3 : U64.checked_add out sh with
              | none =>
                  rw [h3] at s3
                  simp [lift, h1, h2, h3, hb, he, core.option.Option.ok_or,
                    core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame, core.convert.FromSame.from]
                  omega
              | some v2 =>
                  rw [h3] at s3
                  simp [lift, h1, h2, h3, hb, he, core.option.Option.ok_or,
                    core.result.Result.Insts.CoreOpsTry.branch]
                  omega

theorem u64_sub_ok (x y : Std.U64) (h : y.val ≤ x.val) : ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  refine ⟨⟨BitVec.ofNat _ (x.val - y.val)⟩, ?_, ?_⟩
  · show UScalar.sub x y = _
    simp [UScalar.sub]; omega
  · have hl := x.hBounds
    simp only [UScalar.val, BitVec.toNat_ofNat] at hl ⊢
    rw [Nat.mod_eq_of_lt (by omega)]

/-- The op 43 role draw rule (`draw_session_reserve` with `short > 0`) with no u64 overflow. -/
def DrawOK (lam fl res out pr sh : Nat) : Prop :=
  sh ≤ pr ∧ sh ≤ res ∧ (fl + res ≤ lam ∨ lam = U64.max) ∧ out + sh ≤ U64.max

theorem draw_t_spec (lam fl res out pr sh : Std.U64) :
    ∃ x, draw_t lam fl res out pr sh = ok x ∧ match x with
      | .Ok (r, o, p) => DrawOK lam.val fl.val res.val out.val pr.val sh.val ∧
          r.val = res.val - sh.val ∧ o.val = out.val + sh.val ∧ p.val = pr.val - sh.val
      | .Err _ => ¬ DrawOK lam.val fl.val res.val out.val pr.val sh.val := by
  unfold draw_t DrawOK
  obtain ⟨e1, he1⟩ := check_short (decide (pr ≥ sh))
  obtain ⟨e2, he2⟩ := check_short (decide (res ≥ sh))
  obtain ⟨e3, he3⟩ := check_short (decide (lam ≥ core.num.U64.saturating_add fl res))
  have hsat := sat_add_val fl res
  have hlm := u64_le_max lam
  have s3 := U64.checked_add_bv_spec out sh
  simp only [he1, he2, he3, lift, bind_ok]
  by_cases c1 : sh.val ≤ pr.val
  · by_cases c2 : sh.val ≤ res.val
    · have c3e : (lam.val ≥ (core.num.U64.saturating_add fl res).val) ↔ (fl.val + res.val ≤ lam.val ∨ lam.val = U64.max) := by
        rw [hsat]; omega
      by_cases c3 : fl.val + res.val ≤ lam.val ∨ lam.val = U64.max
      · obtain ⟨z1, hz1, hv1⟩ := u64_sub_ok res sh c2
        obtain ⟨z2, hz2, hv2⟩ := u64_sub_ok pr sh c1
        cases h4 : U64.checked_add out sh with
        | none =>
            rw [h4] at s3
            simp [UScalar.le_equiv, c1, c2, c3e.2 c3, hz1, h4, core.option.Option.ok_or,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from]
            omega
        | some v =>
            rw [h4] at s3
            simp [UScalar.le_equiv, c1, c2, c3e.2 c3, hz1, hz2, h4, core.option.Option.ok_or,
              core.result.Result.Insts.CoreOpsTry.branch]
            omega
      · have : ¬ (lam.val ≥ (core.num.U64.saturating_add fl res).val) := fun h => c3 (c3e.1 h)
        simp [UScalar.le_equiv, c1, c2, this, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from]
        omega
    · simp [UScalar.le_equiv, c1, c2, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] <;> omega
  · simp [UScalar.le_equiv, c1, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] <;> omega

theorem release_t_spec (res pr : Std.U64) :
    ∃ x, release_t res pr = ok x ∧ match x with
      | .Ok r => pr.val ≤ res.val ∧ r.val = res.val - pr.val
      | .Err _ => res.val < pr.val := by
  unfold release_t
  have s := U64.checked_sub_bv_spec res pr
  cases h : U64.checked_sub res pr <;> rw [h] at s <;> simp [lift, core.option.Option.ok_or] <;> omega

theorem return_t_spec (out lam : Std.U64) :
    ∃ x, return_t out lam = ok x ∧ match x with
      | .Ok r => lam.val ≤ out.val ∧ r.val = out.val - lam.val
      | .Err _ => out.val < lam.val := by
  unfold return_t
  have s := U64.checked_sub_bv_spec out lam
  cases h : U64.checked_sub out lam <;> rw [h] at s <;> simp [lift, core.option.Option.ok_or] <;> omega

/-- Op 62 (`kind = 62`): only with no session (`reserved = outstanding = 0`), and it takes float − floor. Op 61
(any other kind): it takes `min(contributions, lamports − floor − reserved)` (truncated at 0), refused at 0. -/
theorem gov_float_amount_spec (kind : Std.U8) (lam fl res out con : Std.U64) :
    ∃ x, gov_float_amount kind lam fl res out con = ok x ∧
      (kind.val = 62 → match x with
        | .Ok a => res.val = 0 ∧ out.val = 0 ∧ fl.val ≤ lam.val ∧ a.val = lam.val - fl.val
        | .Err _ => ¬ (res.val = 0 ∧ out.val = 0 ∧ fl.val ≤ lam.val)) ∧
      (kind.val ≠ 62 → match x with
        | .Ok a => 0 < min con.val (lam.val - (fl.val + res.val)) ∧ a.val = min con.val (lam.val - (fl.val + res.val))
        | .Err _ => min con.val (lam.val - (fl.val + res.val)) = 0) := by
  unfold gov_float_amount
  by_cases hk : kind = 62#u8
  · have hk' : kind.val = 62 := by rw [hk]; rfl
    have s := U64.checked_sub_bv_spec lam fl
    by_cases c : res.val = 0 ∧ out.val = 0
    · have hr : res = 0#u64 := by apply UScalar.eq_of_val_eq; simp [c.1]
      have ho : out = 0#u64 := by apply UScalar.eq_of_val_eq; simp [c.2]
      cases h : U64.checked_sub lam fl <;> rw [h] at s <;>
        simp [hk, hr, ho, lift, h, check_true, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch] <;> omega
    · obtain ⟨e', he'⟩ := check_false_active
      by_cases hr : res = 0#u64
      · have ho : out ≠ 0#u64 := by
          intro ho; apply c; rw [hr, ho]; simp
        have hov : out.val ≠ 0 := fun h => ho (UScalar.eq_of_val_eq (by simp [h]))
        simp [hk, hr, ho, he', hov, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from]
      · have hrv : res.val ≠ 0 := fun h => hr (UScalar.eq_of_val_eq (by simp [h]))
        simp [hk, hr, he', hrv, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from]
  · have hk' : kind.val ≠ 62 := by
      intro e; apply hk; apply UScalar.eq_of_val_eq; simp [e]
    have hm : (core.cmp.impls.OrdU64.min con (core.num.U64.saturating_sub lam (core.num.U64.saturating_add fl res))).val
        = min con.val (lam.val - (fl.val + res.val)) := by
      rw [core.cmp.impls.OrdU64.min_val, sat_sub_val, sat_add_val]
      have := u64_le_max lam
      omega
    obtain ⟨e, he⟩ := check_active (decide (core.cmp.impls.OrdU64.min con
      (core.num.U64.saturating_sub lam (core.num.U64.saturating_add fl res)) > 0#u64))
    simp only [hk, ↓reduceIte, lift, bind_ok, he]
    by_cases c : 0 < min con.val (lam.val - (fl.val + res.val))
    · have : core.cmp.impls.OrdU64.min con (core.num.U64.saturating_sub lam (core.num.U64.saturating_add fl res)) > 0#u64 := by
        rw [gt_iff_lt, UScalar.lt_equiv, hm]; simpa using c
      have hlm := u64_le_max lam
      simp [this, core.result.Result.Insts.CoreOpsTry.branch, hk', sat_sub_val, sat_add_val,
        core.cmp.impls.OrdU64.min_val] <;> omega
    · have : ¬ core.cmp.impls.OrdU64.min con (core.num.U64.saturating_sub lam (core.num.U64.saturating_add fl res)) > 0#u64 := by
        rw [gt_iff_lt, UScalar.lt_equiv, hm]; simpa using c
      simp [this, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, hk']
      omega

/-! ## The stake rule against the model's own functions -/

/-- The facts op 45 reads for a full session of the model. `u` is `unpayable` and `p` is `pause_refused`: op 45
reads the session's recorded bits (`x.unpayable`, `x.pauseRefused`, both set by op 41); op 42 passes `false` for
both and `stake_fate(42, ..)` never reads them. -/
def factsOf (u p : Bool) (x : LeanPool.Session) : StakeFacts := ⟨x.stmt.isSome, x.finalized, x.late, u, p⟩

/-- The tombstone at the declared hash: status 2, and whether it names this session. -/
def tombOf (s : LeanPool.State) (sid : LeanPool.SessId) (x : LeanPool.Session) : Option Tomb :=
  (s.nullifiers x.dNf).map fun o => ⟨2#u8, decide (o = sid)⟩

theorem lost_race_spec (u p : Bool) (s : LeanPool.State) (sid : LeanPool.SessId) (x : LeanPool.Session) :
    ∃ b, lost_race (some (factsOf u p x)) (tombOf s sid x) = ok b ∧ (b = true ↔ LeanPool.lostRace s sid x x.dNf) := by
  unfold lost_race tombOf factsOf LeanPool.lostRace
  cases h : s.nullifiers x.dNf with
  | none => simp
  | some o =>
      cases hs : x.stmt with
      | none => simp
      | some st => by_cases e : o = sid <;> simp [e]

/-- Op 45: `stake_fate(45, ..)` on the session's recorded unpayable and pause-refused bits is the model's
`reclaimBack` (`stakeBack` at the declared hash, G19, or the r3 D1 `ownedBack` = finalized and unpayable-recorded,
or the V7 B2 `pauseBack` = finalized and pause-recorded), for every state. Nothing about the recipient's present
owner or the pool's present pause byte is an input. -/
theorem stake_fate_reclaim (P : LeanPool.Params) (s : LeanPool.State) (sid : LeanPool.SessId) (x : LeanPool.Session) :
    stake_fate 45#u8 (some (factsOf x.unpayable x.pauseRefused x)) (tombOf s sid x) =
      ok (LeanPool.reclaimBack P s sid x x.dNf) := by
  have hob : LeanPool.ownedBack P s x = (x.finalized && x.unpayable) := rfl
  have hpb : LeanPool.pauseBack x = (x.finalized && x.pauseRefused) := rfl
  unfold LeanPool.reclaimBack
  rw [hob, hpb]
  generalize x.unpayable = u
  generalize x.pauseRefused = p
  unfold stake_fate tombOf factsOf LeanPool.stakeBack
  cases h : s.nullifiers x.dNf with
  | none =>
      cases hf : x.finalized <;> cases hl : x.late <;> cases u <;> cases p <;>
        simp [lost_race, stake_fate.closure_1.Insts.CoreOpsFunctionFnOnceTupleTombBool,
          core.option.Option.is_some_and]
  | some o =>
      cases hs : x.stmt <;> cases hf : x.finalized <;> cases hl : x.late <;> cases u <;> cases p <;>
        by_cases e : o = sid <;>
        simp [lost_race, stake_fate.closure_1.Insts.CoreOpsFunctionFnOnceTupleTombBool,
          stake_fate.closure_1.Insts.CoreOpsFunctionFnOnceTupleTombBool.call_once, e]

/-- Op 42: close runs only on a paid tombstone (status 2) of an attached session; `stake_fate(42, ..)` returns
the stake exactly when the model's `closeForfeit` is false, whatever `unpayable` and `pause_refused` hold. -/
theorem stake_fate_close (u p : Bool) (sid o : LeanPool.SessId) (x : LeanPool.Session) :
    stake_fate 42#u8 (some (factsOf u p x)) (some ⟨2#u8, decide (o = sid)⟩) = ok (!LeanPool.closeForfeit sid x o) := by
  unfold stake_fate factsOf LeanPool.closeForfeit
  cases hf : x.finalized <;> cases hl : x.late <;> by_cases e : o = sid <;>
    simp [stake_fate.closure.Insts.CoreOpsFunctionFnOnceTupleTombBool,
      stake_fate.closure.Insts.CoreOpsFunctionFnOnceTupleTombBool.call_once, e]

/-! ## V7 rollover and fee destination (r29 reviewer F-4)

`tree_cap` :530, `may_open` :550, `refund_open` :553, `fee_route` :857-865 and `fee_wallet_ok` :1417-1419 at c9128a8,
copied byte for byte. Stated as Aeneas Hoare triples `f args ⦃ r => Q r ⦄`: the call never fails, panics or
diverges, and its result satisfies `Q` (`spec_fail` and `spec_div` are `False`). `refund_open` calls `Option::eq`,
which FunsExternal.lean defines (the Aeneas library has no model of it). `zero32` (:845) is extracted too, but its
byte-level meaning ("all 32 bytes are zero") is not proved here: `fee_route_spec` takes its result `z` as a
hypothesis, and `zero32_pins` (lifecycle.rs:2978) tests it in Rust. -/
section r29
open Aeneas.Std.WP

theorem may_open_spec (next cap : Std.U32) (sb : Std.U8) :
    may_open next cap sb ⦃ b => b = true ↔ sb.val = 0 ∧ 3 * cap.val ≤ 5 * next.val ⦄ := by
  unfold may_open
  split
  · step*
  · simp_all

theorem u32_le_max (x : Std.U32) : x.val ≤ U32.max := by
  have := x.hBounds; simp at this; rw [U32.max_eq]; omega

theorem refund_open_spec (next cap : Std.U32) (sb : Std.U8) :
    refund_open next cap sb ⦃ b => b = true ↔ sb.val = 0 ∧ next.val + 1 = cap.val ⦄ := by
  unfold refund_open
  have s1 := U32.checked_add_bv_spec next 1#u32
  have hcb := u32_le_max cap
  split
  · cases h : U32.checked_add next 1#u32 with
    | none =>
        rw [h] at s1; simp [lift, core.option.Option.Insts.CoreCmpPartialEqOption.eq]
        simp at s1 ⊢; omega
    | some z =>
        rw [h] at s1
        simp [lift, core.option.Option.Insts.CoreCmpPartialEqOption.eq]
        simp_all
        constructor
        · intro e; subst e; omega
        · intro e; apply UScalar.eq_of_val_eq; omega
  · simp_all

theorem tree_capacity_val : pool_stmt.notetree.TREE_CAPACITY = ok 1048576#u32 := by
  unfold pool_stmt.notetree.TREE_CAPACITY
  rfl

theorem tree_cap_spec (nt : Slice Std.U8) (r : Std.U32) (hr : rd_u32 nt NT_CAP_OFF = ok r) :
    tree_cap nt = if r = 0#u32 then ok 1048576#u32 else ok r := by
  unfold tree_cap
  rw [hr]
  by_cases h : r = 0#u32
  · simp [h, tree_capacity_val]
  · simp [h]

@[local step]
theorem slice_eq_u8 (x y : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y ⦃ b => b = true ↔ x = y ⦄ := by
  apply spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ x y (by intro a b; simp [core.cmp.PartialEqU8]))
  intro b hb; simpa using hb

theorem fee_wallet_ok_spec {T0 : Type} (inst : core.ops.function.FnOnce T0 Unit Bool)
    (dest : Array Std.U8 32#usize) (addr : Slice Std.U8) (so : Bool) (dl : Std.Usize) (f : T0) (c : Bool)
    (hc : inst.call_once f () = ok c) :
    fee_wallet_ok inst dest addr so dl f ⦃ b => b = true ↔
      addr = dest.to_slice ∧ so = true ∧ dl.val = 0 ∧ c = true ⦄ := by
  unfold fee_wallet_ok
  simp only [lift, bind_ok]
  apply spec_bind (slice_eq_u8 addr dest.to_slice)
  intro b hb
  cases b <;> cases so <;> by_cases hd : dl = 0#usize <;> simp_all [UScalar.eq_equiv]

theorem check_false_fee : ∃ e, check G_FEE_DEST false = ok (core.result.Result.Err e) := by
  obtain ⟨z, hz⟩ := u32_add_small 100#u32 G_FEE_DEST (by simp [G_FEE_DEST])
  simp only [check, Bool.false_eq_true, ↓reduceIte, hz, bind_ok]
  exact ⟨_, rfl⟩

/-- The success results of `fee_route`, given `zero32 dest = ok z` and the rent probe's answer `u`. -/
theorem fee_route_spec {T0 : Type}
    (inst : core.ops.function.FnOnce T0 Unit (core.result.Result Bool ProgramError))
    (dest : Array Std.U8 32#usize) (passed : Option (Slice Std.U8 × Bool)) (f : T0) (z : Bool)
    (u : core.result.Result Bool ProgramError) (hz : zero32 dest = ok z) (hu : inst.call_once f () = ok u) :
    fee_route inst dest passed f ⦃ r =>
      (r = .Ok .Wallet ↔ ∃ p, passed = some (p, true) ∧ z = false ∧ p = dest.to_slice ∧ u = .Ok false) ∧
      (r = .Ok .Float ↔ (passed = none ∧ z = true) ∨
        ∃ p, passed = some (p, true) ∧ z = false ∧ p = dest.to_slice ∧ u = .Ok true) ⦄ := by
  obtain ⟨e, he⟩ := check_false_fee
  unfold fee_route
  rcases passed with _ | ⟨p, w⟩
  · cases z <;> simp [hz, he, check_true, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
      core.convert.FromSame.from]
  · cases z
    · simp only [hz, bind_ok, Bool.false_eq_true, ↓reduceIte, lift]
      step*
      cases x <;> cases w <;> rcases u with ⟨_ | _⟩ | _ <;> simp_all [he, check_true,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
        core.convert.FromSame.from]
    · simp [hz, he, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
        core.convert.FromSame.from]

/-- `may_open` on a tree's header is the model's `mayOpen` (op 65's guard). -/
theorem may_open_model (t : LeanPool.Tree) (next cap : Std.U32) (sb : Std.U8) (hn : t.leaves.length = next.val)
    (hc : t.cap = cap.val) (hs : t.standby = false ↔ sb.val = 0) :
    may_open next cap sb ⦃ b => b = true ↔ LeanPool.mayOpen t ⦄ := by
  apply spec_mono (may_open_spec next cap sb)
  intro b hb; rw [hb]; unfold LeanPool.mayOpen; rw [hs, hn, hc]

/-- `refund_open` on the active tree's header is the body of the model's `refundOpen` (op 56's guard). -/
theorem refund_open_model (t : LeanPool.Tree) (next cap : Std.U32) (sb : Std.U8) (hn : t.leaves.length = next.val)
    (hc : t.cap = cap.val) (hs : t.standby = false ↔ sb.val = 0) :
    refund_open next cap sb ⦃ b => b = true ↔ t.standby = false ∧ t.leaves.length + 1 = t.cap ⦄ := by
  apply spec_mono (refund_open_spec next cap sb)
  intro b hb; rw [hb, hs, hn, hc]

/-- Op 66's policy: `fee_wallet_ok` is true exactly when the passed account is the proposed address, System-owned,
data-less, and the curve probe (run last) says yes. This is the conjunction `P.keyWallet` abstracts. -/
theorem fee_wallet_ok_needs_all {T0 : Type} (inst : core.ops.function.FnOnce T0 Unit Bool)
    (dest : Array Std.U8 32#usize) (addr : Slice Std.U8) (so : Bool) (dl : Std.Usize) (f : T0)
    (hc : inst.call_once f () = ok false) :
    fee_wallet_ok inst dest addr so dl f ⦃ b => b = false ⦄ := by
  apply spec_mono (fee_wallet_ok_spec inst dest addr so dl f false hc)
  intro b hb; cases b <;> simp_all

end r29

end pool_pure
