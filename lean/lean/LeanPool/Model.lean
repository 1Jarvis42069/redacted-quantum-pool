import LeanPool.Basic
/-!
# Model: the pool's money and spend logic as a labelled transition relation

Source: unified pool @ c9128a8 (program = 0c16319; see `rust-snapshot/HISTORY`); history: freeze-r2 @ 5a3b3f4 (the 9e5f26c model plus Freeze 2: P1a the cache role
and cached suites retired, attach releases the whole leftover promise; P2 a per-session deadline snapshotted at
birth from Config, set by op 63 behind the 48 h timelock; P3a/P3b the fee is charged once on every note action,
fee-only spends to the float address, birth rule `birth_ok`; P4 CPI counts no signatures; B-10 the pure
`stake_fate` and float transitions; r3 D1 the unpayable record; V7 B2 at 1a6b3a6 the entry-only pause: ops 57/58,
Config [180], op 53 and top-up birth refuse while paused, a paused top-up payout records `PAUSE_REFUSED_BIT` and
op 45 returns its stake; V7 7.7 at 5e178b9 the fee destination: Config `fee_dest`, op 66, fees of ops 41/55 to
that wallet; V7 7.8 at c0551f4 the note-tree rollover: a map of trees, `Pool.active`, op 65 `open_next_tree`,
sealing at capacity, the last-slot standby guard, the op 56 predicate `refund_open`; a181cd7 the op 66 key-wallet policy and op 55's Float fallback; c9128a8 (program = 0c16319, 600b2df) the fee
wallet re-checked at every credit, `wallet_cannot_take` → Float),
`pool/program/src/lifecycle.rs` (snapshot in `rust-snapshot/`). REFINEMENT.md maps every constructor and
hypothesis below to the Rust guard (file:line, error code) that enforces it.

What is abstract:
* hashes (`commit`, `rootOf`) and the STARK verifier (`verify`) are parameters, so nothing new is assumed;
* rent shortfalls and the session's role sizes are free numbers inside each step (the model allows any
  value the Rust could compute, and more);
* the signature counts the program reads from the instructions sysvar are free numbers (`u0`, `add`,
  `extra`); the transaction counter is a separate `noteTx` step that any counted instruction performs;
* the CPI, PDA derivation, account-owner and signer checks are folded into the account names: the model
  only has the accounts those checks let through. The owner test that matters for liveness is kept: since
  the G8 fix the sweep loops of op 42 and op 45 skip a System-owned role and take nothing from it, so a
  role the program does not own (`p1Open = false`, `cacheOpen = false`) moves 0 lamports however much was
  donated to it.
-/
namespace LeanPool

/-- Public statement of one withdrawal proof, as op 39 decodes it from the 49 public values. -/
structure Stmt where
  root      : Root
  nf        : Nf      -- nullifier hash
  recipient : Addr
  amount    : Nat     -- pub_amount
  topup     : Bool    -- pub_sign = 1
  cOut      : Leaf    -- change-note commitment, appended at payout

structure Session where
  root        : Root          -- admitted at birth, copied into meta [4..40]
  birthRing   : List Root     -- ghost: the ring when the session was born
  birthLeaves : List Leaf     -- ghost: the tree when the session was born
  born        : Nat           -- slot written by `stamp`
  promise     : Nat           -- float_held, meta [151..159]
  stmt        : Option Stmt   -- `some` once attached (op 39)
  finalized   : Bool          -- meta [159], op 40
  charged     : Nat           -- contribution snapshot at birth, meta [160..168]
  dTop        : Bool          -- declared pub_sign (op 43 data, meta [3])
  dRecip      : Addr          -- declared recipient (meta [72..104])
  dAmount     : Nat           -- declared pub_amount (meta [106..114])
  dNf         : Nf            -- declared nullifier hash (G17: op 43 data [113..145], header [96..128], meta [40..72])
  cap         : Nat           -- the suite's transaction cap (384 for T192, 272 for T128)
  txc         : Nat           -- TX_COUNT_OFF, the program's transaction count for this session
  rec3        : Nat           -- fronted amount of role 3 (FRONTED_OFF + 24)
  rec1        : Nat           -- fronted amounts of roles 0, 1, 2 (zeroed at op 39)
  rec4        : Nat           -- fronted amount of role 4
  p1Open      : Bool          -- roles 0-2 are program-owned (created, not yet swept by op 39)
  cacheOpen   : Bool          -- role 4 is program-owned
  paid        : Bool          -- ghost: this session record ran the op 41 that paid its nullifier
  late        : Bool          -- LATE_ATTACH_OFF bit 0 (G14/G17): the declared nullifier had a paid tombstone at birth
  unpayable   : Bool          -- LATE_ATTACH_OFF bit 1 (r3 D1): op 41 found the bound recipient owned by the pool program
  pauseRefused : Bool         -- LATE_ATTACH_OFF bit 2 (V7 B2): op 41 found the pool paused at this top-up's payout
  deadline    : Nat           -- DEADLINE_TAIL_OFF (P2): Config `session_deadline` at birth, in slots
  tree        : Nat           -- ghost (V7 rollover): the tree at op 43 a[7] whose ring held `root` at birth

/-- What a sweep returns to `outstanding`: the recorded fronted amounts, never the live balance (G3 fix). -/
def recTot (x : Session) : Nat := x.rec3 + x.rec1 + x.rec4

/-- One note tree (V7 rollover, tree header [20..40] of lifecycle.rs:30-37). Tree 0 is the legacy PDA. -/
structure Tree where
  leaves  : List Leaf   -- this tree's leaves, newest first; next_index = length
  ring    : List Root   -- this tree's root ring, newest first
  sealed  : Bool        -- state [25] = SEALED_FULL: no more appends, ring frozen
  standby : Bool        -- standby_ready [27]: tree id+1 exists (set by op 65)
  cap     : Nat         -- capacity [36..40] (0 reads as TREE_CAPACITY; op 65 copies the active tree's)

structure Pending where
  amount  : Nat
  payer   : Addr               -- the depositor, [45..77]
  pre     : Pre                -- ghost: the pre-image the program hashed
  relayer : Option Addr        -- [77] flag + [80..112]
  units   : Nat                -- [112..114] signature units so far
  charged : Nat                -- [114..122] contribution snapshot at op 53
  budget  : Nat                -- [122..130] fee budget (the K ceiling)
  r1      : Nat                -- ghost: pending rent the relayer paid at op 53
  r2      : Nat                -- ghost: seen rent the relayer paid at op 53

structure Move where
  kind    : Nat               -- 51, 61 or 62 (config byte 1)
  dest    : Acct
  eta     : Int
  schedAt : Int               -- ghost: clock when action 0 ran
  amount  : Nat               -- op 51 only (float [25..33]); 0 for 61/62

/-- The program-derived accounts of the model: every account except a wallet. -/
def isPda (a : Acct) : Prop := ∀ w, a ≠ .wallet w

/-- Everything the model leaves open. -/
structure Params where
  commit     : Pre → Nat → Leaf      -- `commit_note_bytes(pre, amount)`
  rootOf     : List Leaf → Root      -- Poseidon2 depth-20 root of the leaves (newest first)
  verify     : Stmt → Prop           -- setup + query verification, assumed sound, never used as a hypothesis
  floorF     : Nat                   -- rent-exempt minimum of the 64-byte float
  poolRent   : Nat                   -- rent-exempt minimum of the 104-byte pool
  rent33     : Nat                   -- rent-exempt minimum of a 33-byte account (seen marker, nullifier)
  rent0      : Nat                   -- rent-exempt minimum of an empty account (r3 A2: a relayed exit's recipient)
  baseFee    : Nat                   -- BASE_FEE_LAMPORTS = 5000
  maxDepTx   : Nat                   -- MAX_DEPOSIT_TX = 4
  closeSigs  : Nat                   -- CLOSE_SIGS = 1 (the payer's op 42, prepaid in withdrawal K)
  dlMin      : Nat                   -- DEADLINE_MIN_SLOTS = 750
  dlMax      : Nat                   -- DEADLINE_MAX_SLOTS = 9000
  floatAddr  : Addr                  -- the float PDA's address: a proof naming it is a fee-only spend (P3a)
  timelock   : Int                   -- CAP_TIMELOCK_SECS = 172800
  ringLen    : Nat                   -- ROOT_RING_LEN = 256
  capacity   : Nat                   -- TREE_CAPACITY = 2^20
  minDeposit : Nat                   -- MIN_DEPOSIT_LAMPORTS = 10_000_000
  maxContrib : Nat                   -- MAX_CONTRIB_LAMPORTS = 1_000_000
  pdaAddr    : Acct → Addr           -- the address of each program-derived account (unused for wallets)
  onCurve    : Addr → Prop           -- the static half of op 66's `fee_wallet_ok`: the address is on the ed25519 curve
  pdaNotKey  : ∀ a, isPda a → ¬ onCurve (pdaAddr a)   -- a PDA is off the ed25519 curve
  floatPda   : pdaAddr .float = floatAddr

structure State where
  bal          : Bal
  reserved     : Nat
  outstanding  : Nat
  contrib      : Nat
  tracked      : Nat                 -- pool [92..100]: deposits + top-ups − exits − refunds
  leaves       : List Leaf           -- every appended commitment over all trees, newest first: Pool note_count
                                     -- = length, last_commitment = head (V7 rollover: per-tree leaves are in `trees`)
  trees        : Nat → Option Tree   -- V7 rollover: tree id → tree (none: no valid tree account with that id)
  active       : Nat                 -- Pool [100..104]: the tree every append goes to
  feeDest      : Option Addr         -- Config [181..213] (V7 7.7): the fee wallet; none = all-zero bytes = the Float
  pendingCount : Nat                 -- notetree [16..20]
  pendings     : Leaf → Option Pending
  seen         : Leaf → Option Addr
  nullifiers   : Nf → Option SessId  -- tombstone status 2 + the session address that paid
  sessions     : SessId → Option Session
  stakes       : SessId → Bool
  gov          : Addr
  valueCap     : Nat
  maxPub       : Nat
  cfgContrib   : Nat
  pendContrib  : Option (Nat × Int)
  cfgDeadline  : Nat                 -- Config [168..170] session_deadline (P2)
  pendDeadline : Option (Nat × Int)  -- Config [170..180] pending deadline and its eta (0 = none)
  plain        : Addr → Bool         -- System-owned with no data: the account-state half of op 66's `fee_wallet_ok`,
                                     -- re-read at every fee credit (`wallet_cannot_take`); its key holder flips it
  progOwned    : Addr → Bool         -- the account is owned by the pool program (op 41 reads it for the recipient, r3 D1)
  paused       : Bool                -- Config [180] (V7 B2): `true` iff the byte is nonzero (op 57 writes 1, op 58 writes 0)
  move         : Option Move         -- the single move slot shared by ops 51, 61, 62
  now          : Int                 -- Clock.unix_timestamp
  slot         : Nat                 -- Clock.slot
  -- ghost bookkeeping, never read by a guard
  paidLog      : List Nf             -- every nullifier a payout consumed, newest first
  depLog       : List (Leaf × Nat)   -- every (leaf, lamports) a fresh deposit took
  gIn          : Int                 -- lamports deposits and top-ups put in the pool
  gOut         : Int                 -- lamports exits and refunds took out of the pool
  gift         : Int                 -- untracked pool lamports (donations, governance moves) not yet swept

/-- Roots of every prefix of the tree, newest first (the empty tree's root last). -/
def history (P : Params) : List Leaf → List Root
  | [] => [P.rootOf []]
  | l :: ls => P.rootOf (l :: ls) :: history P ls

/-- Op 45 lost race (G1 fix; G18 fix at e78165b), with `nfh` the caller's nullifier hash (data [33..65], a[8]
pinned to it by check 4): `lost_race = bound_flag && tombstone names another session` (1871-1879). Only an
attached session lost a race: birth accepts any declared hash, and nothing ties it to an input before op 39.
G19 fix: the `reclaim` step requires `nfh = dNf` in every branch (Custom 186, 1864), so the hash here is the
declared one. -/
def lostRace (s : State) (sid : SessId) (sess : Session) (nfh : Nf) : Prop :=
  sess.stmt.isSome = true ∧ nfh = sess.dNf ∧ ∃ o, s.nullifiers sess.dNf = some o ∧ o ≠ sid

/-- Op 45 stake destination: back to the payer iff `mine && status == 2 && paid_here` (G9 fix: the
session bound the nullifier, finalized it, and the tombstone at the caller's hash names it) or
`lost_race && !late` (G14/G17/G18: the session attached, the caller's hash is the declared one, the tombstone
names another session, and this session was born before that tombstone existed); forfeit to the float
otherwise. -/
def stakeBack (s : State) (sid : SessId) (sess : Session) (nfh : Nf) : Bool :=
  match s.nullifiers nfh with
  | some o => (decide (o = sid) && sess.stmt.isSome && sess.finalized) ||
      (sess.stmt.isSome && decide (nfh = sess.dNf) && !(decide (o = sid)) && !sess.late)
  | none => false

/-- r3 D1 (op 45): the session finalized here and op 41 recorded, inside the deadline, that its bound recipient
was owned by the pool program (`UNPAYABLE_BIT`, set by the `payoutRecord` step). Op 45 reads the record, not the
owner at reclaim time, so handing the account back to System afterwards changes nothing
(`stake_fate`: `finalized_here && unpayable`). `P` and `s` are not read. -/
def ownedBack (_P : Params) (_s : State) (sess : Session) : Bool :=
  sess.finalized && sess.unpayable

/-- V7 B2 (op 45): the session finalized here and op 41 recorded that a pause refused its top-up payout
(`PAUSE_REFUSED_BIT`, set by the `payoutPauseRecord` step). The user does not pay for the pause
(`stake_fate`: `finalized_here && pause_refused`). -/
def pauseBack (sess : Session) : Bool :=
  sess.finalized && sess.pauseRefused

/-- Op 45 stake destination, whole rule (`stake_fate(45, ..)`). -/
def reclaimBack (P : Params) (s : State) (sid : SessId) (sess : Session) (nfh : Nf) : Bool :=
  stakeBack s sid sess nfh || ownedBack P s sess || pauseBack sess

/-- Op 42 stake destination: the float when the session was born late (G14 fix), or when it never
finalized and the tombstone names this session (G9 fix: a session re-created on a digest that already
paid); the payer otherwise. -/
def closeForfeit (sid : SessId) (sess : Session) (o : SessId) : Bool :=
  sess.late || (!sess.finalized && decide (o = sid))

/-- Op 39 resend (`already`), check 14 at 8a99bc2 (G16 fix): the session has attached, the caller's hash
is the bound one, and each phase-1 role (0, 1, 2, one account `.phase1` in the model) is System-owned
(`p1Open = false`), whatever its balance. The resend changes nothing; its only effect is the `noteTx`
count, so the model's step for it is `idle` followed by `noteTx`. -/
def resendOk (s : State) (sid : SessId) (nf : Nf) : Prop :=
  ∃ x st, s.sessions sid = some x ∧ x.stmt = some st ∧ st.nf = nf ∧ x.p1Open = false

/-- The same check at 1456252 (before G16): System-owned **and** no lamports and no data. -/
def resendOkOld (s : State) (sid : SessId) (nf : Nf) : Prop :=
  resendOk s sid nf ∧ s.bal (.phase1 sid) = 0

/-- What a sweep takes from a role PDA: its whole balance while the program owns it, nothing once the
System program owns it (G8 fix: `sweep` and the op 42 loop skip a System-owned account, lifecycle.rs
1544, 1613). -/
def swAmt (owned : Bool) (b : Int) : Nat := if owned then b.toNat else 0

/-- The signature part of withdrawal K (G12 fix): 5,000 per counted signature unit plus the payer's own
close (`CLOSE_SIGS`), capped at the suite's cap. -/
def exitSig (P : Params) (sess : Session) : Nat := P.baseFee * min (sess.txc + P.closeSigs) sess.cap

/-- The signature part of deposit K: 5,000 per signature unit, capped at `MAX_DEPOSIT_TX`. -/
def depSig (P : Params) (u : Nat) : Nat := P.baseFee * min u P.maxDepTx

/-- What a spend is (P3a `classify`, lifecycle.rs 477-480): sign 1 is a top-up; a proof naming the float PDA is
fee-only; naming the session payer is a direct exit; anything else is a relayed exit. -/
inductive Kind where
  | topUp | direct | relayed | feeOnly
deriving DecidableEq, Repr

def kindOf (P : Params) (payer : Addr) (top : Bool) (recip : Addr) : Kind :=
  if top = true then .topUp else if recip = P.floatAddr then .feeOnly else if recip = payer then .direct else .relayed

/-- The relayer's worst-case K for a session of signature cap `cap` (`kmax`, birth): seen rent + 5,000 · cap. -/
def kMax (P : Params) (cap : Nat) : Nat := P.rent33 + P.baseFee * cap

/-- Op 43 session rule (`birth_ok`, with `fee_only_range`). r3 A2: a relayed exit also leaves the recipient the
rent of an empty account (`G_EXIT_RENT`, Custom 195), on top of the worst-case K and the fee. -/
def birthOk (P : Params) (payer : Addr) (top : Bool) (recip : Addr) (amount charged cap : Nat) : Prop :=
  match kindOf P payer top recip with
  | .topUp   => recip = payer ∧ 0 < amount + charged
  | .direct  => 0 < amount ∧ charged ≤ amount
  | .relayed => 0 < amount ∧ kMax P cap + P.rent0 + charged ≤ amount
  | .feeOnly => 0 < amount ∧ charged ≤ amount ∧ amount ≤ charged + kMax P cap

/-- Attach and payout re-check (`require_payable`, 482-486): no spend is free, and an exit pays at least the fee. -/
def payable (k : Kind) (amount charged : Nat) : Prop :=
  if k = .topUp then 0 < amount + charged else 0 < amount ∧ charged ≤ amount

/-- Op 41 K before the fee-only clamp (`payout_k`): the nullifier shortfall the payer just funded plus 5,000 per
counted signature unit and one for the close, capped. -/
def kRaw (P : Params) (sess : Session) (r : Nat) : Nat := r + exitSig P sess

/-- What op 41 pays the session payer (`split`, 631-642): K on a relayed exit, K clamped to what the amount
leaves after the fee on a fee-only spend, 0 otherwise. -/
def kExit (P : Params) (sid : SessId) (sess : Session) (st : Stmt) (r : Nat) : Nat :=
  match kindOf P sid.payer st.topup st.recipient with
  | .relayed => kRaw P sess r
  | .feeOnly => min (kRaw P sess r) (st.amount - sess.charged)
  | _ => 0

/-- What op 41 sends to the float on an exit: the fee, or on a fee-only spend everything but the payer's K. -/
def toFloat (P : Params) (sid : SessId) (sess : Session) (st : Stmt) (r : Nat) : Nat :=
  if kindOf P sid.payer st.topup st.recipient = .feeOnly then st.amount - kExit P sid sess st r else sess.charged

/-- What op 41 sends to the recipient on an exit (`payout_to_recipient`); 0 on a fee-only spend. -/
def toRecip (P : Params) (sid : SessId) (sess : Session) (st : Stmt) (r : Nat) : Nat :=
  if kindOf P sid.payer st.topup st.recipient = .feeOnly then 0 else st.amount - sess.charged - kExit P sid sess st r

/-- Deposit K (`deposit_k`): seen rent plus 5,000 per signature unit, capped at `MAX_DEPOSIT_TX`. -/
def kDep (P : Params) (u : Nat) : Nat := P.rent33 + depSig P u

/-- The fee budget op 53 escrows (`k_ceiling`). -/
def ceiling (P : Params) : Nat := P.rent33 + P.baseFee * P.maxDepTx

/-! ### V7 rollover and fee destination helpers -/

/-- The append guard on the active tree (`notetree_append`, lifecycle.rs:568-579): not sealed
(`G_NOT_ACTIVE_TREE`, Custom 199), below capacity (`G_TREE_FULL`, 163), and the last slot only when the next
tree exists (`G_NEXT_TREE_MISSING`, 194). A failing guard is a plain error: nothing changes (`idle`). -/
def canPush (t : Tree) : Prop :=
  t.sealed = false ∧ t.leaves.length < t.cap ∧ (t.leaves.length + 1 = t.cap → t.standby = true)

/-- One append into a tree (lifecycle.rs:580-612): the leaf, the new root at the ring head, and the seal when
the append fills the tree (state = SEALED_FULL). -/
def Tree.push (P : Params) (t : Tree) (l : Leaf) : Tree :=
  { t with leaves := l :: t.leaves, ring := (P.rootOf (l :: t.leaves) :: t.ring).take P.ringLen,
           sealed := decide (t.leaves.length + 1 = t.cap) }

/-- `Pool.active` after an append into the active tree `t` with id `a`: `a + 1` at the sealing append
(lifecycle.rs:606-611), else unchanged. -/
def nextActive (a : Nat) (t : Tree) : Nat := if t.leaves.length + 1 = t.cap then a + 1 else a

/-- Op 65's 60% rule (`may_open`, lifecycle.rs:550): no standby yet and `5·next ≥ 3·cap`. -/
def mayOpen (t : Tree) : Prop := t.standby = false ∧ 3 * t.cap ≤ 5 * t.leaves.length

/-- Op 56 (`refund_open`, lifecycle.rs:553, read on the active tree at 1804-1815 at c9128a8): the active tree is at its last
slot and has no standby, the one state where op 55 cannot append. -/
def refundOpen (s : State) : Prop :=
  ∃ t, s.trees s.active = some t ∧ t.standby = false ∧ t.leaves.length + 1 = t.cap

/-- The configured fee sink (`append_fee_sink`, lifecycle.rs:889 at c9128a8): the Float while Config has no fee
wallet, else exactly that wallet. -/
def sink55 (s : State) : Acct :=
  match s.feeDest with
  | none => .float
  | some w => .wallet w

/-- The two possible fee sinks of ops 41 and 55: the configured sink or the Float. The constructors fix the actual
one with `feeSink` below (`hdet`); `feeOk41` is what most proofs need and follows from it (`feeSink_ok`). -/
def feeOk41 (s : State) (k : Acct) : Prop := k = sink55 s ∨ k = .float

/-- The fee sink as a function of state (r29 reviewer F-1, pool 600b2df L-3; `fee_sink` :867 / `credit_append_fee` :900
through `wallet_cannot_take` :881 at c9128a8): with no fee wallet set, the Float; with wallet `w` set, `w` when it is
still a plain System account (`plain`) and holds at least the empty-account rent `rent0` after the credit (the
`FEE_WALLET_SURE` shortcut :142 only skips the sysvar read: 10^7 ≥ rent0), else the Float (counted). `b` is the
balance map at the moment of the read. A zero fee moves nothing, so its sink is immaterial (op 41 names the wallet,
op 55 runs the probe; both credit 0). -/
def feeSink (P : Params) (s : State) (b : Acct → Int) (fee : Nat) : Acct :=
  match s.feeDest with
  | none => .float
  | some w => if fee = 0 ∨ (s.plain w = true ∧ (P.rent0 : Int) ≤ b (.wallet w) + fee) then .wallet w else .float

theorem feeSink_ok (P : Params) (s : State) (b : Acct → Int) (fee : Nat) : feeOk41 s (feeSink P s b fee) := by
  unfold feeSink feeOk41 sink55
  cases s.feeDest with
  | none => exact Or.inl rfl
  | some w => by_cases h : fee = 0 ∨ (s.plain w = true ∧ (P.rent0 : Int) ≤ b (.wallet w) + fee) <;> simp [h]

/-- What a fee credit adds to the Float's contribution counter: all of it when it went to the Float, else 0
(`credit_fee`; op 41 `sp.to_float>0 && sink.is_none()`). -/
def feeC (k : Acct) (x : Nat) : Nat := if k = .float then x else 0

/-- The state of a fresh tree that op 65 writes (`open_next_tree`, lifecycle.rs:1378-1389 at c9128a8): no leaf, the empty root at ring slot 0,
not sealed, no standby, the active tree's capacity. -/
def freshTree (P : Params) (cap : Nat) : Tree := ⟨[], (history P []).take P.ringLen, false, false, cap⟩


/-- The instruction labels. The theorems classify steps by label. -/
inductive Op where
  | deposit | append | refund
  | createStake | openSession | drawRole | attach | finalize | payout | close
  | reclaim (signer : Addr)
  | noteTx
  | topUp | moveSchedule | moveCancel (kind : Nat) | moveActivate | setContrib | setDeadline
  | setPause
  | openTree | setFeeDest
  | tick | donate | assign
deriving DecidableEq, Repr

def isGov : Op → Bool
  | .moveSchedule | .moveCancel _ | .moveActivate | .setContrib | .setDeadline | .setPause | .setFeeDest => true
  | _ => false

/-- An exit splits its amount exactly (`split` conserves, lifecycle.rs 631-642): recipient + payer's K +
float = amount, and K + fee ≤ amount, for every kind, given the op 41 checks. -/
theorem exit_split (P : Params) (sid : SessId) (sess : Session) (st : Stmt) (r : Nat)
    (hpay : sess.charged ≤ st.amount)
    (hfee : kindOf P sid.payer st.topup st.recipient = .relayed → kExit P sid sess st r + sess.charged ≤ st.amount) :
    toRecip P sid sess st r + kExit P sid sess st r + toFloat P sid sess st r = st.amount ∧
      kExit P sid sess st r + sess.charged ≤ st.amount := by
  unfold toRecip toFloat kExit at *
  generalize kindOf P sid.payer st.topup st.recipient = k at *
  generalize kRaw P sess r = kr at *
  cases k <;> simp at hfee ⊢ <;> omega

inductive Step (P : Params) : State → Op → State → Prop where
  /-- Op 53 with 7 accounts: the depositor pays the note, both rents, and escrows the fee snapshot (P3a). -/
  | depositSelf (s : State) (payer : Addr) (pre : Pre) (amount claimed r1 r2 : Nat)
      (hpos  : 0 < amount)
      (hbind : claimed = P.commit pre amount)
      (hpend : s.pendings (P.commit pre amount) = none)
      (hseen : s.seen (P.commit pre amount) = none)
      (hlast : s.leaves.head? ≠ some (P.commit pre amount))
      (hcap  : s.tracked + amount ≤ s.valueCap)
      (hmin  : P.minDeposit ≤ amount)
      (hopen : s.paused = false) :
      Step P s .deposit
        { s with
          bal := applyAll s.bal
            [⟨.wallet payer, .pool, amount⟩,
             ⟨.wallet payer, .pendAcct (P.commit pre amount), r1⟩,
             ⟨.wallet payer, .pendAcct (P.commit pre amount), s.cfgContrib⟩,
             ⟨.wallet payer, .seenAcct (P.commit pre amount), r2⟩]
          pendings := upd s.pendings (P.commit pre amount) (some ⟨amount, payer, pre, none, 0, s.cfgContrib, 0, r1, r2⟩)
          seen := upd s.seen (P.commit pre amount) (some payer)
          pendingCount := s.pendingCount + 1
          depLog := (P.commit pre amount, amount) :: s.depLog
          gIn := s.gIn + amount
          tracked := s.tracked + amount }
  /-- Op 53 with an 8th account: the relayer pays both rents, the depositor escrows contribution + ceiling. -/
  | depositRelay (s : State) (payer relayer : Addr) (pre : Pre) (amount claimed r1 r2 u0 : Nat)
      (hrel  : relayer ≠ payer)
      (hu0   : u0 ≤ 2)
      (hr2   : r2 ≤ P.rent33)
      (hpos  : 0 < amount)
      (hbind : claimed = P.commit pre amount)
      (hpend : s.pendings (P.commit pre amount) = none)
      (hseen : s.seen (P.commit pre amount) = none)
      (hlast : s.leaves.head? ≠ some (P.commit pre amount))
      (hcap  : s.tracked + amount ≤ s.valueCap)
      (hmin  : P.minDeposit ≤ amount)
      (hopen : s.paused = false) :
      Step P s .deposit
        { s with
          bal := applyAll s.bal
            [⟨.wallet payer, .pool, amount⟩,
             ⟨.wallet relayer, .pendAcct (P.commit pre amount), r1⟩,
             ⟨.wallet payer, .pendAcct (P.commit pre amount), s.cfgContrib + ceiling P⟩,
             ⟨.wallet relayer, .seenAcct (P.commit pre amount), r2⟩]
          pendings := upd s.pendings (P.commit pre amount)
            (some ⟨amount, payer, pre, some relayer, u0, s.cfgContrib, ceiling P, r1, r2⟩)
          seen := upd s.seen (P.commit pre amount) (some payer)
          pendingCount := s.pendingCount + 1
          depLog := (P.commit pre amount, amount) :: s.depLog
          gIn := s.gIn + amount
          tracked := s.tracked + amount }
  /-- Op 53 when the leaf is already the pool's last commitment (pre-seen-marker leaves): marker only. -/
  | depositLegacy (s : State) (payer : Addr) (pre : Pre) (amount r : Nat)
      (hpos  : 0 < amount)
      (hpend : s.pendings (P.commit pre amount) = none)
      (hseen : s.seen (P.commit pre amount) = none)
      (hlast : s.leaves.head? = some (P.commit pre amount)) :
      Step P s .deposit
        { s with
          bal := applyAll s.bal [⟨.wallet payer, .seenAcct (P.commit pre amount), r⟩]
          seen := upd s.seen (P.commit pre amount) (some payer) }
  /-- Op 55, 7 accounts at c9128a8 (+1 trailing tree while active ≠ 0): append a self-paid leaf, the escrowed fee to
  the fee sink (`feeSink`: the fee wallet, or the Float when none is set or the wallet cannot take it), the rest of the pending
  account (its rent) to the depositor. -/
  | append (s : State) (leaf : Leaf) (p : Pending)
      (hp   : s.pendings leaf = some p)
      (hself : p.relayer = none)
      (hc   : 0 < s.pendingCount)
      (hesc : p.charged = 0 ∨ (p.charged : Int) ≤ s.bal (.pendAcct leaf))
      (t : Tree)
      (htree : s.trees s.active = some t ∧ canPush t)
      (sink  : Acct)
      (hsink : feeOk41 s sink)
      (hdet  : sink = feeSink P s s.bal p.charged) :
      Step P s .append
        { s with
          bal := applyAll s.bal [⟨.pendAcct leaf, sink, p.charged⟩,
            ⟨.pendAcct leaf, .wallet p.payer, (s.bal (.pendAcct leaf) - p.charged).toNat⟩]
          contrib := s.contrib + feeC sink p.charged
          leaves := leaf :: s.leaves
          trees := upd s.trees s.active (some (t.push P leaf))
          active := nextActive s.active t
          pendingCount := s.pendingCount - 1
          pendings := upd s.pendings leaf none }
  /-- Op 55, 9 accounts at c9128a8 (+1 trailing tree): append a relayed leaf. K to the stored relayer, the rest of
  the budget to the depositor, the contribution to the fee sink (`feeOk41`), the remaining pending lamports (its rent) to the relayer. -/
  | appendRelay (s : State) (leaf : Leaf) (p : Pending) (rl : Addr) (add : Nat)
      (hp   : s.pendings leaf = some p)
      (hrl  : p.relayer = some rl)
      (hc   : 0 < s.pendingCount)
      (hsig : p.units + add ≤ P.maxDepTx)
      (hk   : kDep P (p.units + add) ≤ p.budget)
      (hesc : ((p.charged + p.budget : Nat) : Int) ≤ s.bal (.pendAcct leaf))
      (t : Tree)
      (htree : s.trees s.active = some t ∧ canPush t)
      (sink  : Acct)
      (hsink : feeOk41 s sink)
      (hdet  : sink = feeSink P s (applyAll s.bal [⟨.pendAcct leaf, .wallet rl, kDep P (p.units + add)⟩,
          ⟨.pendAcct leaf, .wallet p.payer, p.budget - kDep P (p.units + add)⟩]) p.charged) :
      Step P s .append
        { s with
          bal := applyAll s.bal
            [⟨.pendAcct leaf, .wallet rl, kDep P (p.units + add)⟩,
             ⟨.pendAcct leaf, .wallet p.payer, p.budget - kDep P (p.units + add)⟩,
             ⟨.pendAcct leaf, sink, p.charged⟩,
             ⟨.pendAcct leaf, .wallet rl, (s.bal (.pendAcct leaf) - p.charged - p.budget).toNat⟩]
          contrib := s.contrib + feeC sink p.charged
          leaves := leaf :: s.leaves
          trees := upd s.trees s.active (some (t.push P leaf))
          active := nextActive s.active t
          pendingCount := s.pendingCount - 1
          pendings := upd s.pendings leaf none }
  /-- Op 56, 4 accounts: refund a self-paid pending deposit that has no slot left. -/
  | refund (s : State) (leaf : Leaf) (p : Pending)
      (hp    : s.pendings leaf = some p)
      (hself : p.relayer = none)
      (hfull : refundOpen s)
      (hpool : (P.poolRent : Int) + p.amount ≤ s.bal .pool)
      (htr   : p.amount ≤ s.tracked)
      (hc    : 0 < s.pendingCount) :
      Step P s .refund
        { s with
          bal := applyAll s.bal
            [⟨.pool, .wallet p.payer, p.amount⟩,
             ⟨.pendAcct leaf, .wallet p.payer, (s.bal (.pendAcct leaf)).toNat⟩]
          pendingCount := s.pendingCount - 1
          pendings := upd s.pendings leaf none
          gOut := s.gOut + p.amount
          tracked := s.tracked - p.amount }
  /-- Op 56, 5 accounts: cancel a relayed pending. The relayer gets the seen rent plus the counted
  signature fees (`extra` = this instruction's signers when the relayer signs) and the pending rent. -/
  | refundRelay (s : State) (leaf : Leaf) (p : Pending) (rl : Addr) (extra : Nat)
      (hp    : s.pendings leaf = some p)
      (hrl   : p.relayer = some rl)
      (hfull : refundOpen s)
      (hpool : (P.poolRent : Int) + p.amount ≤ s.bal .pool)
      (htr   : p.amount ≤ s.tracked)
      (hc    : 0 < s.pendingCount)
      (hx    : extra ≤ 2)
      (hb    : kDep P (p.units + extra) ≤ p.charged + p.budget)
      (hesc  : ((p.charged + p.budget : Nat) : Int) ≤ s.bal (.pendAcct leaf)) :
      Step P s .refund
        { s with
          bal := applyAll s.bal
            [⟨.pool, .wallet p.payer, p.amount⟩,
             ⟨.pendAcct leaf, .wallet p.payer, p.charged + p.budget - kDep P (p.units + extra)⟩,
             ⟨.pendAcct leaf, .wallet rl, kDep P (p.units + extra)⟩,
             ⟨.pendAcct leaf, .wallet rl, (s.bal (.pendAcct leaf) - p.charged - p.budget).toNat⟩]
          pendingCount := s.pendingCount - 1
          pendings := upd s.pendings leaf none
          gOut := s.gOut + p.amount
          tracked := s.tracked - p.amount }
  /-- Op 43, role 5: the payer funds the query buffer, which is the stake. -/
  | createStake (s : State) (sid : SessId) (r : Nat)
      (hnew : s.stakes sid = false) :
      Step P s .createStake
        { s with
          bal := applyAll s.bal [⟨.wallet sid.payer, .stake sid, r⟩]
          stakes := upd s.stakes sid true }
  /-- Op 43, role 3: session birth with its declaration. Root in the ring; float admission reserves `rest`;
  the fee snapshot is Config `contrib` for every kind (P3a); `birth_ok` by kind, with `cap` the session's
  signature cap (the capped one for a relayed or fee-only birth, P1b); the deadline is Config's (P2). G17 fix:
  the declaration includes the nullifier hash `dNf`; birth reads its tombstone (a[8] pinned, Custom 185) and
  sets `late` iff it already has status 2. Nothing ties `dNf` to an input yet: op 39 checks it against the
  proof. r3 D3: birth refuses a declared nullifier that is already paid (`G_BORN_PAID`, Custom 193), so the
  stored `late` flag is false. -/
  | openSession (s : State) (sid : SessId) (root : Root) (short rest : Nat)
      (dTop : Bool) (dRecip : Addr) (dAmount cap txc0 : Nat) (dNf : Nf) (k : Nat) (t : Tree)
      (hstake : s.stakes sid = true)
      (hnone  : s.sessions sid = none)
      (hring  : s.trees k = some t ∧ root ∈ t.ring)
      (hcapc  : P.closeSigs ≤ cap)
      (hbirth : birthOk P sid.payer dTop dRecip dAmount s.cfgContrib cap)
      (hdl    : P.dlMin ≤ s.cfgDeadline ∧ s.cfgDeadline ≤ P.dlMax)
      (hadmit : short + rest = 0 ∨ (P.floorF : Int) + s.reserved + short + rest ≤ s.bal .float)
      (hafter : (short : Int) ≤ s.bal .float)
      (hfresh : s.nullifiers dNf = none)
      (hpause : dTop = true → s.paused = false) :
      Step P s .openSession
        { s with
          bal := applyAll s.bal [⟨.float, .sessRent sid, short⟩]
          reserved := s.reserved + rest
          outstanding := s.outstanding + short
          sessions := upd s.sessions sid
            (some { root := root, birthRing := t.ring, birthLeaves := t.leaves, born := s.slot,
                    promise := rest, stmt := none, finalized := false, charged := s.cfgContrib,
                    dTop := dTop, dRecip := dRecip, dAmount := dAmount, dNf := dNf, cap := cap, txc := txc0,
                    rec3 := short, rec1 := 0, rec4 := 0, p1Open := false, cacheOpen := false, paid := false,
                    late := (s.nullifiers dNf).isSome, unpayable := false, pauseRefused := false,
                    deadline := s.cfgDeadline, tree := k }) }
  /-- Op 43, roles 0/1/2 (`toPhase1`, before attach): the float fronts rent out of this session's promise, and
  the session records the fronted amount. Role 4 (the cache, `toPhase1 = false`) is retired (P1a, check 27). -/
  | drawRole (s : State) (sid : SessId) (sess : Session) (toPhase1 : Bool) (amt : Nat)
      (hs    : s.sessions sid = some sess)
      (hphase : (toPhase1 = true → sess.stmt = none) ∧ (toPhase1 = false → sess.stmt.isSome = true))
      (hdraw : amt = 0 ∨ (amt ≤ sess.promise ∧ amt ≤ s.reserved ∧ (P.floorF : Int) + s.reserved ≤ s.bal .float))
      (hafter : (amt : Int) ≤ s.bal .float)
      (hrole4 : toPhase1 = true) :
      Step P s .drawRole
        { s with
          bal := applyAll s.bal [⟨.float, if toPhase1 then .phase1 sid else .cache sid, amt⟩]
          reserved := s.reserved - amt
          outstanding := s.outstanding + amt
          sessions := upd s.sessions sid (some (if toPhase1 then
              { sess with promise := sess.promise - amt, rec1 := sess.rec1 + amt, p1Open := true }
            else
              { sess with promise := sess.promise - amt, rec4 := sess.rec4 + amt, cacheOpen := true })) }
  /-- Op 39: accept the verified setup, record the statement, take the recorded phase-1 fronting off
  `outstanding`, sweep the live phase-1 balance to the float, and release the whole leftover promise from
  `reserved` (P1a: no cache follows). G17 fix: the proof's nullifier must be the declared one (`hdnf`,
  Custom 180); attach does not read the tombstone and does not touch `late`. -/
  | attach (s : State) (sid : SessId) (sess : Session) (st : Stmt)
      (hs    : s.sessions sid = some sess)
      (hna   : sess.stmt = none)
      (hv    : P.verify st)
      (hroot : st.root = sess.root)
      (hmax  : st.amount ≤ s.maxPub)
      (hdecl : st.topup = sess.dTop ∧ st.recipient = sess.dRecip ∧ st.amount = sess.dAmount)
      (hpay  : payable (kindOf P sid.payer st.topup st.recipient) st.amount sess.charged)
      (hp1   : sess.p1Open = true)
      (hout  : sess.rec1 ≤ s.outstanding)
      (hdnf  : st.nf = sess.dNf)
      (hrel  : sess.promise ≤ s.reserved) :
      Step P s .attach
        { s with
          bal := applyAll s.bal [⟨.phase1 sid, .float, (s.bal (.phase1 sid)).toNat⟩]
          outstanding := s.outstanding - sess.rec1
          reserved := s.reserved - sess.promise
          sessions := upd s.sessions sid (some { sess with
            stmt := some st
            promise := 0
            rec1 := 0
            p1Open := false }) }
  /-- Op 40: mark finalized; refuse a nullifier that already paid. It runs the same recipient checks as op 41
  (`require_payable`, `G_TOPUP_RECIPIENT`, check 21 or `G_FEE_ONLY_ACCOUNT`) and does not read the recipient's
  owner (r3 D1): a session whose recipient became pool-owned can still finalize, and only a finalized session
  can have its unpayable bit set by op 41 (`payoutRecord`). -/
  | finalize (s : State) (sid : SessId) (sess : Session) (st : Stmt)
      (hs   : s.sessions sid = some sess)
      (hst  : sess.stmt = some st)
      (ht   : s.slot ≤ sess.born + sess.deadline)
      (hnf  : s.nullifiers st.nf = none)
      (hmax : st.amount ≤ s.maxPub)
      (hpay : payable (kindOf P sid.payer st.topup st.recipient) st.amount sess.charged)
      (hrcp : st.topup = true → st.recipient = sid.payer) :
      Step P s .finalize
        { s with sessions := upd s.sessions sid (some { sess with finalized := true }) }
  /-- `note_tx`: a counted instruction (ops 43 non-stake, 46, 20-22, 30-36, 39, 40, 41) adds this
  transaction's signer count `k` (G12 fix; `tx_signer_count`) to the session's count once. -/
  | noteTx (s : State) (sid : SessId) (sess : Session) (k : Nat)
      (hs : s.sessions sid = some sess) :
      Step P s .noteTx
        { s with sessions := upd s.sessions sid (some { sess with txc := sess.txc + k }) }
  /-- Op 41, exit (pub_sign = 0): direct, relayed or fee-only (P3a/P3b). Zero amounts are refused
  (`G_ZERO_SPEND`). The pool releases `amount`: `toRecip` to the recipient, `kExit` to the session payer and
  `toFloat` to the float (counted as contributions). -/
  | payoutExit (s : State) (sid : SessId) (sess : Session) (st : Stmt) (r : Nat)
      (hs    : s.sessions sid = some sess)
      (hst   : sess.stmt = some st)
      (hfin  : sess.finalized = true)
      (htop  : st.topup = false)
      (hnf   : s.nullifiers st.nf = none)
      (ht    : s.slot ≤ sess.born + sess.deadline)
      (hmax  : st.amount ≤ s.maxPub)
      (hpay  : sess.charged ≤ st.amount)
      (hr    : r ≤ P.rent33)
      (hfee  : kindOf P sid.payer st.topup st.recipient = .relayed → kExit P sid sess st r + sess.charged ≤ st.amount)
      (t : Tree)
      (htree : s.trees s.active = some t ∧ canPush t)
      (hpool : (P.poolRent : Int) + st.amount ≤ s.bal .pool)
      (htr   : st.amount ≤ s.tracked)
      (hpos  : 0 < st.amount)
      (hown  : kindOf P sid.payer st.topup st.recipient ≠ .feeOnly → s.progOwned st.recipient = false)
      (hpr   : sess.pauseRefused = false)
      (sink  : Acct)
      (hsink : feeOk41 s sink)
      (hdet  : sink = feeSink P s (applyAll s.bal [⟨.wallet sid.payer, .nullAcct st.nf, r⟩]) (toFloat P sid sess st r)) :
      Step P s .payout
        { s with
          bal := applyAll s.bal
            [⟨.wallet sid.payer, .nullAcct st.nf, r⟩,
             ⟨.pool, .wallet st.recipient, toRecip P sid sess st r⟩,
             ⟨.pool, .wallet sid.payer, kExit P sid sess st r⟩,
             ⟨.pool, sink, toFloat P sid sess st r⟩]
          contrib := s.contrib + feeC sink (toFloat P sid sess st r)
          leaves := st.cOut :: s.leaves
          trees := upd s.trees s.active (some (t.push P st.cOut))
          active := nextActive s.active t
          nullifiers := upd s.nullifiers st.nf (some sid)
          sessions := upd s.sessions sid (some { sess with paid := true })
          paidLog := st.nf :: s.paidLog
          gOut := s.gOut + (st.amount : Int)
          tracked := s.tracked - st.amount }
  /-- Op 41 on a finalized session inside its deadline whose bound recipient the pool program owns (r3 D1). The
  instruction succeeds and pays nothing: it sets the session's unpayable bit. Fee-only is excluded (its payee is
  the float). The Rust also runs the other op 41 checks first; the model leaves them out, which only allows more. -/
  | payoutRecord (s : State) (sid : SessId) (sess : Session) (st : Stmt)
      (hs   : s.sessions sid = some sess)
      (hst  : sess.stmt = some st)
      (hfin : sess.finalized = true)
      (ht   : s.slot ≤ sess.born + sess.deadline)
      (hk   : kindOf P sid.payer st.topup st.recipient ≠ .feeOnly)
      (hown : s.progOwned st.recipient = true)
      (hpr  : sess.pauseRefused = false)
      (hnp  : st.topup = true → s.paused = false) :
      Step P s .payout
        { s with sessions := upd s.sessions sid (some { sess with unpayable := true }) }
  /-- Op 41 on a finalized top-up inside its deadline while the pool is paused (V7 B2, lifecycle.rs 2049-2058).
  The instruction succeeds and moves nothing: it sets the session's `PAUSE_REFUSED_BIT`. A session whose note's
  tombstone already names it (it paid; V7-B2-L1) takes the idempotent `Ok` instead, which is `idle`. The checks
  before the branch are kept: attached, deadline, amount cap, payable, recipient = payer, finalized, bit clear. -/
  | payoutPauseRecord (s : State) (sid : SessId) (sess : Session) (st : Stmt)
      (hs   : s.sessions sid = some sess)
      (hst  : sess.stmt = some st)
      (hfin : sess.finalized = true)
      (htop : st.topup = true)
      (ht   : s.slot ≤ sess.born + sess.deadline)
      (hmax : st.amount ≤ s.maxPub)
      (hrcp : st.recipient = sid.payer)
      (hpay : 0 < st.amount + sess.charged)
      (hpr  : sess.pauseRefused = false)
      (hpsd : s.paused = true)
      (hnp  : s.nullifiers st.nf ≠ some sid) :
      Step P s .payout
        { s with sessions := upd s.sessions sid (some { sess with pauseRefused := true }) }
  /-- Op 41, public top-up (pub_sign = 1): the payer pays the amount into the pool and the fee into the float
  (P3a); the recipient must be the payer; amount + fee > 0 (`G_ZERO_SPEND`). -/
  | payoutTopup (s : State) (sid : SessId) (sess : Session) (st : Stmt) (r : Nat)
      (hs    : s.sessions sid = some sess)
      (hst   : sess.stmt = some st)
      (hfin  : sess.finalized = true)
      (htop  : st.topup = true)
      (hnf   : s.nullifiers st.nf = none)
      (ht    : s.slot ≤ sess.born + sess.deadline)
      (hmax  : st.amount ≤ s.maxPub)
      (hrcp  : st.recipient = sid.payer)
      (t : Tree)
      (htree : s.trees s.active = some t ∧ canPush t)
      (hvcap : st.amount = 0 ∨ s.tracked + st.amount ≤ s.valueCap)
      (hpay  : 0 < st.amount + sess.charged)
      (hown  : s.progOwned st.recipient = false)
      (hpr   : sess.pauseRefused = false)
      (hopen : s.paused = false)
      (sink  : Acct)
      (hsink : feeOk41 s sink)
      (hdet  : sink = feeSink P s (applyAll s.bal [⟨.wallet sid.payer, .nullAcct st.nf, r⟩]) sess.charged) :
      Step P s .payout
        { s with
          bal := applyAll s.bal
            [⟨.wallet sid.payer, .nullAcct st.nf, r⟩, ⟨.wallet sid.payer, .pool, st.amount⟩,
             ⟨.wallet sid.payer, sink, sess.charged⟩]
          contrib := s.contrib + feeC sink sess.charged
          leaves := st.cOut :: s.leaves
          trees := upd s.trees s.active (some (t.push P st.cOut))
          active := nextActive s.active t
          nullifiers := upd s.nullifiers st.nf (some sid)
          sessions := upd s.sessions sid (some { sess with paid := true })
          paidLog := st.nf :: s.paidLog
          gIn := s.gIn + st.amount
          tracked := s.tracked + st.amount }
  /-- Op 42 (G2 fix): the session must be attached and its own bound nullifier must have a tombstone
  (this session's, or the winner's on a lost race). G8 fix: a role the program no longer owns is skipped
  and keeps whatever was donated to it. G9 fix: the stake goes to the float when the session never
  finalized and the tombstone names it. -/
  | close (s : State) (sid : SessId) (sess : Session) (st : Stmt) (o : SessId)
      (hs   : s.sessions sid = some sess)
      (hst  : sess.stmt = some st)
      (hpd  : s.nullifiers st.nf = some o)
      (hrel : sess.promise ≤ s.reserved)
      (hout : recTot sess ≤ s.outstanding) :
      Step P s .close
        { s with
          bal := applyAll s.bal
            [⟨.sessRent sid, .float, (s.bal (.sessRent sid)).toNat⟩,
             ⟨.phase1 sid, .float, swAmt sess.p1Open (s.bal (.phase1 sid))⟩,
             ⟨.cache sid, .float, swAmt sess.cacheOpen (s.bal (.cache sid))⟩,
             ⟨.stake sid, if closeForfeit sid sess o then .float else .wallet sid.payer, (s.bal (.stake sid)).toNat⟩]
          reserved := s.reserved - sess.promise
          outstanding := s.outstanding - recTot sess
          sessions := upd s.sessions sid none
          stakes := upd s.stakes sid false }
  /-- Op 45 (G1 fix): before the deadline only a lost race or the payer's signature may reclaim. G8 fix: a
  role the program no longer owns is skipped. G9/G14/G17/G18: the stake rule `stakeBack`; r3 D1: or `ownedBack`. `nfh` is the caller's
  nullifier hash; G19 fix (e78165b): every session refuses any hash but the one it declared at birth
  (`G_RECLAIM_DECLARED`, Custom 186, 1864), attached or not. -/
  | reclaim (s : State) (sid : SessId) (sess : Session) (signer : Addr) (nfh : Nf)
      (hs   : s.sessions sid = some sess)
      (htime : lostRace s sid sess nfh ∨ sess.born + sess.deadline < s.slot ∨ signer = sid.payer)
      (hrel : sess.promise ≤ s.reserved)
      (hout : recTot sess ≤ s.outstanding)
      (hbind : nfh = sess.dNf) :
      Step P s (.reclaim signer)
        { s with
          bal := applyAll s.bal
            [⟨.sessRent sid, .float, (s.bal (.sessRent sid)).toNat⟩,
             ⟨.phase1 sid, .float, swAmt sess.p1Open (s.bal (.phase1 sid))⟩,
             ⟨.cache sid, .float, swAmt sess.cacheOpen (s.bal (.cache sid))⟩,
             ⟨.stake sid, if reclaimBack P s sid sess nfh then .wallet sid.payer else .float,
              (s.bal (.stake sid)).toNat⟩]
          reserved := s.reserved - sess.promise
          outstanding := s.outstanding - recTot sess
          sessions := upd s.sessions sid none
          stakes := upd s.stakes sid false }
  /-- Op 48: anyone tops up the float. -/
  | topUp (s : State) (payer : Addr) (amt : Nat) (hpos : 0 < amt) :
      Step P s .topUp { s with bal := applyAll s.bal [⟨.wallet payer, .float, amt⟩] }
  /-- Ops 51/61/62 action 0: schedule a move into the free slot, eta = now + 48 h. -/
  | moveSchedule (s : State) (signer : Addr) (kind : Nat) (dest : Acct) (amt : Nat)
      (hgov  : signer = s.gov)
      (hfree : s.move = none)
      (hkind : kind = 51 ∨ kind = 61 ∨ kind = 62)
      (hamt  : (kind = 51 → 0 < amt) ∧ (kind ≠ 51 → amt = 0))
      (hdest : dest ≠ .float)
      (hpd   : kind = 62 → dest ≠ .pool) :
      Step P s .moveSchedule { s with move := some ⟨kind, dest, s.now + P.timelock, s.now, amt⟩ }
  /-- Ops 51/61/62 action 2: cancel the slot if it holds this op's move (or is empty). -/
  | moveCancel (s : State) (signer : Addr) (kind : Nat)
      (hgov : signer = s.gov)
      (hk   : ∀ m, s.move = some m → m.kind = kind) :
      Step P s (.moveCancel kind) { s with move := none }
  /-- Op 51 action 1: pay the scheduled principal after the wait; floors are checked now. -/
  | moveActivate51 (s : State) (signer : Addr) (m : Move)
      (hgov : signer = s.gov)
      (hm   : s.move = some m)
      (hk   : m.kind = 51)
      (heta : 0 < m.eta)
      (hnow : m.eta ≤ s.now)
      (hpos : 0 < m.amount)
      (hkeep : (P.floorF : Int) + s.reserved + s.contrib + m.amount ≤ s.bal .float) :
      Step P s .moveActivate
        { s with
          bal := applyAll s.bal [⟨.float, m.dest, m.amount⟩]
          move := none
          gift := s.gift + (if m.dest = .pool then (m.amount : Int) else 0) }
  /-- Op 61 action 1: move contributions, never below floor + reserved. -/
  | moveActivate61 (s : State) (signer : Addr) (m : Move)
      (hgov : signer = s.gov)
      (hm   : s.move = some m)
      (hk   : m.kind = 61)
      (heta : 0 < m.eta)
      (hnow : m.eta ≤ s.now)
      (htake : 0 < min s.contrib (s.bal .float - P.floorF - s.reserved).toNat) :
      Step P s .moveActivate
        { s with
          bal := applyAll s.bal [⟨.float, m.dest, min s.contrib (s.bal .float - P.floorF - s.reserved).toNat⟩]
          contrib := s.contrib - min s.contrib (s.bal .float - P.floorF - s.reserved).toNat
          move := none
          gift := s.gift + (if m.dest = .pool then ((min s.contrib (s.bal .float - P.floorF - s.reserved).toNat : Nat) : Int) else 0) }
  /-- Op 62 action 1 (G7 fix): migrate the float above rent and the untracked pool surplus, only with no
  session reserved or fronted. -/
  | moveActivate62 (s : State) (signer : Addr) (m : Move)
      (hgov : signer = s.gov)
      (hm   : s.move = some m)
      (hk   : m.kind = 62)
      (heta : 0 < m.eta)
      (hnow : m.eta ≤ s.now)
      (hdp  : m.dest ≠ .pool)
      (hres : s.reserved = 0)
      (hout : s.outstanding = 0)
      (hamt : (P.floorF : Int) < s.bal .float ∨ (P.poolRent : Int) + s.tracked < s.bal .pool) :
      Step P s .moveActivate
        { s with
          bal := applyAll s.bal
            [⟨.float, m.dest, (s.bal .float - P.floorF).toNat⟩,
             ⟨.pool, m.dest, (s.bal .pool - P.poolRent - s.tracked).toNat⟩]
          contrib := 0
          move := none
          gift := s.gift - ((s.bal .pool - P.poolRent - s.tracked).toNat : Int) }
  /-- Op 60 action 0, lower or equal: applies now. -/
  | setContribNow (s : State) (signer : Addr) (c : Nat)
      (hgov : signer = s.gov) (hle : c ≤ s.cfgContrib) (hmax : c ≤ P.maxContrib) :
      Step P s .setContrib { s with cfgContrib := c, pendContrib := none }
  /-- Op 60 action 0, raise: waits 48 h. -/
  | setContribSchedule (s : State) (signer : Addr) (c : Nat)
      (hgov : signer = s.gov) (hgt : s.cfgContrib < c) (hmax : c ≤ P.maxContrib) :
      Step P s .setContrib { s with pendContrib := some (c, s.now + P.timelock) }
  /-- Op 60 action 1. -/
  | setContribActivate (s : State) (signer : Addr) (c : Nat) (eta : Int)
      (hgov : signer = s.gov) (hp : s.pendContrib = some (c, eta))
      (hgt : s.cfgContrib < c) (heta : 0 < eta) (hnow : eta ≤ s.now) :
      Step P s .setContrib { s with cfgContrib := c, pendContrib := none }
  /-- Op 60 action 2. -/
  | setContribCancel (s : State) (signer : Addr) (hgov : signer = s.gov) :
      Step P s .setContrib { s with pendContrib := none }
  /-- Op 63 action 0 (P2 `deadline_change`): schedule a deadline in [750, 9000], replacing any pending one;
  every direction waits 48 h. -/
  | setDeadlineSchedule (s : State) (signer : Addr) (d : Nat)
      (hgov : signer = s.gov) (hv : P.dlMin ≤ d ∧ d ≤ P.dlMax) :
      Step P s .setDeadline { s with pendDeadline := some (d, s.now + P.timelock) }
  /-- Op 63 action 1: activate the pending value after its eta; bounds checked again. -/
  | setDeadlineActivate (s : State) (signer : Addr) (d : Nat) (eta : Int)
      (hgov : signer = s.gov) (hp : s.pendDeadline = some (d, eta)) (hd0 : d ≠ 0) (heta : 0 < eta)
      (hnow : eta ≤ s.now) (hv : P.dlMin ≤ d ∧ d ≤ P.dlMax) :
      Step P s .setDeadline { s with cfgDeadline := d, pendDeadline := none }
  /-- Op 63 action 2. -/
  | setDeadlineCancel (s : State) (signer : Addr) (hgov : signer = s.gov) :
      Step P s .setDeadline { s with pendDeadline := none }
  /-- Ops 57 (pause, `on = true`) and 58 (unpause, `on = false`), signed by the governance vault
  (`set_paused`, lifecycle.rs 1123): write Config [180] and nothing else; no lamports move, at once, no expiry. -/
  | setPaused (s : State) (signer : Addr) (on : Bool) (hgov : signer = s.gov) :
      Step P s .setPause { s with paused := on }
  /-- Op 65 `open_next_tree` (V7 rollover, lifecycle.rs:1356-1392 at c9128a8), permissionless: the active tree is valid,
  unsealed, has no standby and is at least 60% full (`may_open`); tree `active + 1` does not exist yet (its PDA
  must be an empty System account, `G_BAD_NEW_TREE`). The payer pays the rent shortfall `short` (its own lamports, `hfund`: the System
  transfer at :1375 fails otherwise; the amount itself, rent minus what the PDA already holds, is abstract) into the new
  tree's account; the new tree is empty with the active tree's capacity; the active tree's standby flag is set. -/
  | openTree (s : State) (payer : Addr) (t : Tree) (short : Nat)
      (ht   : s.trees s.active = some t)
      (hns  : t.sealed = false)
      (hmay : mayOpen t)
      (hnew : s.trees (s.active + 1) = none)
      (hfund : (short : Int) ≤ s.bal (.wallet payer)) :
      Step P s .openTree
        { s with
          bal := applyAll s.bal [⟨.wallet payer, .tree (s.active + 1), short⟩]
          trees := upd (upd s.trees (s.active + 1) (some (freshTree P t.cap))) s.active
            (some { t with standby := true }) }
  /-- Op 66 `set_fee_destination` (V7 7.7, lifecycle.rs:1400-1413 at c9128a8), signed by the governance vault: write
  Config's fee wallet (`none` = zero = the Float) and nothing else. A nonzero address must be passed as a third account
  that is System-owned and data-less (`s.plain`, account state, true now but not forever) and on the ed25519 curve
  (`P.onCurve`, static, which no model PDA's address satisfies, `P.pdaNotKey`) (`fee_wallet_ok` :1417 at c9128a8). -/
  | setFeeDest (s : State) (signer : Addr) (d : Option Addr)
      (hgov : signer = s.gov) (hok : ∀ w, d = some w → P.onCurve w ∧ s.plain w = true) :
      Step P s .setFeeDest { s with feeDest := d }
  /-- The clock moves forward. -/
  | tick (s : State) (now' : Int) (slot' : Nat) (h1 : s.now ≤ now') (h2 : s.slot ≤ slot') :
      Step P s .tick { s with now := now', slot := slot' }
  /-- A System transfer from any wallet into any account (Solana lets anyone credit any account). -/
  | donate (s : State) (src : Addr) (dst : Acct) (amt : Nat) :
      Step P s .donate
        { s with
          bal := applyAll s.bal [⟨.wallet src, dst, amt⟩]
          gift := s.gift + (if dst = .pool then (amt : Int) else 0) }
  /-- The key holder of `a` assigns that System account to the pool program (System `assign`; Solana lets any
  signer pick any owner for its own empty account), or `a` is a pool PDA that an op creates. Op 41 then pays
  nothing to it as a recipient and records that instead (`payoutRecord`). -/
  | assign (s : State) (a : Addr) :
      Step P s .assign { s with progOwned := upd s.progOwned a true }
  /-- The reverse (the r3 toggle): a pool PDA is swept and goes back to System. Allowed for any address. -/
  | unassign (s : State) (a : Addr) :
      Step P s .assign { s with progOwned := upd s.progOwned a false }
  /-- The key holder of `a` changes its account's kind (System `assign` to a program, `allocate` data, or close and
  re-create): `plain` flips either way at any time, with no pool instruction (r29 reviewer F-1 / pool L-3). -/
  | replumb (s : State) (a : Addr) (b : Bool) :
      Step P s .assign { s with plain := upd s.plain a b }
  /-- A rejected instruction, or an idempotent retry: nothing changes. -/
  | idle (s : State) (op : Op) : Step P s op s

/-- A freshly initialised pool (ops 47 + 54). -/
structure Init (P : Params) (s : State) : Prop where
  pool   : s.bal .pool = P.poolRent
  float  : s.bal .float = P.floorF
  res    : s.reserved = 0
  out    : s.outstanding = 0
  contr  : s.contrib = 0
  trk    : s.tracked = 0
  leaves : s.leaves = []
  tree0  : s.trees 0 = some (freshTree P P.capacity)
  trees  : ∀ k, k ≠ 0 → s.trees k = none
  active : s.active = 0
  fee    : s.feeDest = none
  pend   : s.pendingCount = 0
  pends  : ∀ l, s.pendings l = none
  seen   : ∀ l, s.seen l = none
  nulls  : ∀ n, s.nullifiers n = none
  sess   : ∀ i, s.sessions i = none
  move   : s.move = none
  cfg    : s.cfgContrib ≤ P.maxContrib
  pcfg   : s.pendContrib = none
  dl     : P.dlMin ≤ s.cfgDeadline ∧ s.cfgDeadline ≤ P.dlMax
  pdl    : s.pendDeadline = none
  zero   : ∀ i, s.bal (.sessRent i) = 0 ∧ s.bal (.phase1 i) = 0 ∧ s.bal (.cache i) = 0
  zeroP  : ∀ l, s.bal (.pendAcct l) = 0
  paid   : s.paidLog = []
  dep    : s.depLog = []
  gin    : s.gIn = 0
  gout   : s.gOut = 0
  gift   : s.gift = 0
  paused : s.paused = false

inductive Reach (P : Params) : State → Prop where
  | init (s : State) (h : Init P s) : Reach P s
  | step (s s' : State) (op : Op) (hr : Reach P s) (h : Step P s op s') : Reach P s'

/-- Any number of steps (for "forever" statements). -/
inductive Star (P : Params) : State → State → Prop where
  | refl (s : State) : Star P s s
  | step (s s' s'' : State) (op : Op) (h : Step P s op s') (hr : Star P s' s'') : Star P s s''

/-- The Rust constants at 5a3b3f4. Rent figures at 6,960 lamports per byte with the 128-byte account
overhead: float 64 B = 1,336,320; pool 104 B = 1,614,720; a 33-byte account = 1,120,560 (all three are
the figures REPORT-REVIEWER-FIXES.md prints). Hash and verifier stay abstract. -/
def rustParams (commit : Pre → Nat → Leaf) (rootOf : List Leaf → Root) (verify : Stmt → Prop) (floatAddr : Addr) :
    Params where
  commit := commit
  rootOf := rootOf
  verify := verify
  floorF := 1_336_320
  poolRent := 1_614_720
  rent33 := 1_120_560
  rent0 := 890_880
  baseFee := 5_000
  maxDepTx := 4
  closeSigs := 1
  dlMin := 750
  dlMax := 9_000
  floatAddr := floatAddr
  timelock := 172_800
  ringLen := 256
  capacity := 1_048_576
  minDeposit := 10_000_000
  maxContrib := 1_000_000
  -- One concrete witness for the abstract address facts: every PDA at the float's address, every other address a key.
  pdaAddr := fun _ => floatAddr
  onCurve := fun a => a ≠ floatAddr
  pdaNotKey := fun _ _ h => h rfl
  floatPda := rfl

end LeanPool
