import LanternReference.GetBuilderWithdrawals

namespace Lantern.Reference.GetPendingPartialWithdrawals

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Validator BeaconState Withdrawal getPendingPartialWithdrawals
  getCurrentEpoch getValidator getBalance getBalanceAfterWithdrawals credentialAddress
  PendingPartialWithdrawal isEligibleForPartialWithdrawals
  TransitionError AccessorError appendWithdrawal liftArith liftAccessor)
open GetIndexForNewBuilder (toEthLibPreset u64At_lt slotsPerEpoch)
open WithdrawalAppend (addressAt word withdrawalAt)
open GetBuilderWithdrawals (listBytes maxCount Answer)

set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

inductive Era where
  | electra | fulu | gloas
  deriving Repr, DecidableEq

def fork : Era → EthLib.Base.Fork
  | .electra => .pectra
  | .fulu => .fusaka
  | .gloas => .glamsterdam

theorem supported (k : Era) : .pectra ≤ fork k := by cases k <;> decide

inductive Mode where
  | modern | gloas | modernMin | gloasMin
  deriving Repr, DecidableEq

def Mode.preset : Mode → Preset
  | .modern | .gloas => .mainnet
  | _ => .minimal

structure Args where
  era : Era
  funds : Nat
  preset : Preset
  state : Nat
  number : Nat
  prior : Nat
  scratch : Nat
  out : Nat
  offset : Nat
  validators : Nat
  start : Nat
  queued : Nat
  slot : Nat
  used : Nat
  first : Nat
  capacity : Nat
  deriving Repr

def select : Preset → Era → Mode
  | .mainnet, .gloas => .gloas
  | .mainnet, _ => .modern
  | .minimal, .gloas => .gloasMin
  | .minimal, _ => .modernMin

def Args.mode (a : Args) := select a.preset a.era
theorem modePreset (a : Args) : a.mode.preset = a.preset := by
  unfold Args.mode
  cases a.preset <;> cases a.era <;> rfl

def validatorsOffset (p : Preset) := if p = .mainnet then 0x80128 else 0x1128
def cursorOffset (p : Preset) (k : Era) :=
  (if p = .mainnet then 0x29c2c8 else 0x28c8) + if k = .gloas then 16 else 0
def queueBase (a : Args) := a.state + a.start
def pending (a : Args) (k : Nat) := queueBase a + k*24
def target (m : Memory) (a : Args) (k : Nat) := u64At m (pending a k)
def requested (m : Memory) (a : Args) (k : Nat) := u64At m (pending a k+8)
def readyAt (m : Memory) (a : Args) (k : Nat) := u64At m (pending a k+16)

def queue (m : Memory) (a : Args) : Nat → Nat → List PendingPartialWithdrawal
  | 0, _ => []
  | n+1, k => ⟨UInt64.ofNat (target m a k),UInt64.ofNat (requested m a k),
      UInt64.ofNat (readyAt m a k)⟩ :: queue m a n (k+1)

def cursorAddr (a : Args) := a.state + cursorOffset a.preset a.era
def pool (a : Args) := a.state + a.funds
def account (a : Args) (i : Nat) := pool a + i*8
def argsList (a : Args) := [a.state,a.number,a.prior,a.scratch,a.out]
def field (a : Args) := a.state + validatorsOffset a.preset
def base (a : Args) := a.state + a.offset
def source (a : Args) (i : Nat) := base a + i*128
def dest (a : Args) (i : Nat) := a.out + i*48
def limit (a : Args) := maxCount a.preset-1
def portion (a : Args) := (toEthLibPreset a.preset).MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat
def bound (a : Args) := min (a.used+portion a) (limit a)
def visits (a : Args) := a.queued
def need (a : Args) := 8 + listBytes a.preset
def extent (a : Args) := 16 + listBytes a.preset
def epoch (a : Args) := a.slot / slotsPerEpoch a.preset
def Readable (a : Args) (q : Address) :=
  Within (a.state+48) 8 q ∨ Within (field a) 24 q ∨ Within (base a) (128*a.validators) q ∨
  Within a.number 8 q ∨ Within a.prior (24+a.used*48) q ∨ Within a.scratch 8 q ∨
  Within (cursorAddr a) 16 q ∨ Within (pool a) (8*a.validators) q ∨
  Within (queueBase a) (24*a.queued) q
def Writable (a : Args) := Within a.out (extent a)

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state (validatorsOffset a.preset+24)
  stateAligned : a.state%8 = 0
  numFit : Fits a.number 8
  numAligned : a.number%8 = 0
  priorFit : Fits a.prior (24+a.used*48)
  priorAligned : a.prior%8 = 0
  scratchFit : Fits a.scratch 8
  scratchAligned : a.scratch%8 = 0
  outFit : Fits a.out (extent a)
  outAligned : a.out%8 = 0
  off : u64At m (field a) = a.offset
  length : u64At m (field a+8) = a.validators
  funds : u64At m (field a+16) = a.funds
  money : Fits (pool a) (8*a.validators)
  fundsAligned : a.funds%8 = 0
  cursorFit : Fits (cursorAddr a) 16
  pendingFit : Fits (queueBase a) (24*a.queued)
  pendingAligned : a.start%8 = 0
  count : u64At m (cursorAddr a+8) = a.queued
  cursor : u64At m (cursorAddr a) = a.start
  clock : u64At m (a.state+48) = a.slot
  index : u64At m a.number = a.first
  priorSize : u64At m (a.prior+16) = a.used
  size : u64At m a.scratch = a.capacity
  rows : Fits (base a) (128*a.validators)
  aligned : a.offset%8 = 0
  separate : ∀ q, Readable a q → ¬ Writable a q

variable {m : Memory} {a : Args}
theorem Entry.firstLt (h : Entry m a) : a.first < 2^64 := h.index ▸ u64At_lt m _
theorem Entry.startLt (h : Entry m a) : a.start < 2^64 := h.cursor ▸ u64At_lt m _
theorem Entry.queuedLt (h : Entry m a) : a.queued < 2^64 := h.count ▸ u64At_lt m _
theorem Entry.slotLt (h : Entry m a) : a.slot < 2^64 := h.clock ▸ u64At_lt m _
theorem Entry.usedLt (h : Entry m a) : a.used < 2^64 := h.priorSize ▸ u64At_lt m _
theorem Entry.validatorsLt (h : Entry m a) : a.validators < 2^64 := h.length ▸ u64At_lt m _
theorem Entry.capLt (h : Entry m a) : a.capacity < 2^64 := h.size ▸ u64At_lt m _

def prior (m : Memory) (a : Args) : Array Withdrawal :=
  Array.ofFn fun i : Fin a.used => withdrawalAt m (a.prior+24+i.val*48)
theorem priorSize (m : Memory) (a : Args) : (prior m a).size = a.used := Array.size_ofFn

abbrev Pre (a : Args) := BeaconState (toEthLibPreset a.preset) (fork a.era)
def balance (m : Memory) (a : Args) (i : Nat) := u64At m (account a i)
def exitAt (m : Memory) (a : Args) (i : Nat) := u64At m (source a i+112)
def recipient (m : Memory) (a : Args) (i : Nat) := addressAt m (source a i+60)
def effective (m : Memory) (a : Args) (i : Nat) := u64At m (source a i+80)
structure Matches (m : Memory) (a : Args) (s : Pre a) : Prop where
  slot : s.slot.toNat = a.slot
  pending : (s.pendingPartialWithdrawals (supported a.era)).data.toList = queue m a (visits a) 0
  size : s.validators.data.size = a.validators
  funds : s.balances.data.size = a.validators
  balances : ∀ i (h : i < s.balances.data.size), (s.balances.data[i]'h).toNat = balance m a i
  rows : ∀ i (h : i < s.validators.data.size),
    let b := s.validators.data[i]'h
    b.effectiveBalance.toNat = effective m a i ∧
    b.exitEpoch.toNat = exitAt m a i ∧ credentialAddress b.withdrawalCredentials = recipient m a i

def named (i : Nat) := UInt64.ofNat i

def add (i : Nat) (sum : UInt64) (w : Withdrawal) : Except AccessorError UInt64 :=
  if w.validatorIndex = named i then liftArith (EthLib.Base.Uint64.addChecked sum w.amount)
  else .ok sum

def withdrawn (m : Memory) (a : Args) (i : Nat) (ws : Array Withdrawal) :=
  ((prior m a).toList ++ ws.toList).foldlM (add i) (0 : UInt64)

def remaining (m : Memory) (a : Args) (i : Nat) (sum : UInt64) :=
  liftArith (EthLib.Base.Uint64.subChecked (UInt64.ofNat (balance m a i)) sum)

def eligible (m : Memory) (a : Args) (i : Nat) (amount : UInt64) :=
  exitAt m a i = 2^64-1 ∧ 32000000000 ≤ effective m a i ∧ 32000000000 < amount.toNat

instance (m : Memory) (a : Args) (i : Nat) (amount : UInt64) :
    Decidable (eligible m a i amount) := by unfold eligible;infer_instance

def take (m : Memory) (a : Args) (k : Nat) (amount : UInt64) :=
  min (amount - 32000000000) (UInt64.ofNat (requested m a k))

def loop (m : Memory) (a : Args) : Nat → Array Withdrawal → UInt64 → Nat → Answer
  | 0, ws, next, processed => .ok (ws,next,processed)
  | fuel+1, ws, next, k => do
    if epoch a < readyAt m a k ∨ bound a ≤ a.used + ws.size then return (ws,next,k)
    let i := target m a k
    if a.validators ≤ i then throw (.accessor (.indexOutOfRange (UInt64.ofNat i)))
    let sum ← liftAccessor (withdrawn m a i ws)
    let amount ← liftAccessor (remaining m a i sum)
    if eligible m a i amount then
      let (ws,next) ← liftAccessor (appendWithdrawal ws next (named i) (recipient m a i) (take m a k amount))
      loop m a fuel ws next (k+1)
    else loop m a fuel ws next (k+1)

def expected (m : Memory) (a : Args) : Answer :=
  if a.used ≤ bound a then loop m a (visits a) #[] (UInt64.ofNat a.first) 0
  else .error (.priorWithdrawalsAtLimit a.used (bound a))

variable {s : Pre a}

theorem rest (hs : Matches m a s)
    (fuel : Nat) (ws : Array Withdrawal) (next : UInt64) (k : Nat) :
    getPendingPartialWithdrawals.loop s (prior m a) (getCurrentEpoch s)
      (bound a) (queue m a fuel k) ws next k = loop m a fuel ws next k := by
  induction fuel generalizing ws next k with
  | zero => rw [queue,getPendingPartialWithdrawals.loop,loop];rfl
  | succ fuel ih =>
    rw [queue,getPendingPartialWithdrawals.loop,loop,priorSize]
    have time : (getCurrentEpoch s < UInt64.ofNat (readyAt m a k)) = (epoch a < readyAt m a k) := by
      simp only [UInt64.lt_iff_toNat_lt,getCurrentEpoch,EthLib.Consensus.computeEpochAtSlot,
        UInt64.toNat_div,hs.slot,epoch,slotsPerEpoch,readyAt,WithdrawalAppend.u64exact]
    simp only [time]
    by_cases stop : epoch a < readyAt m a k ∨ bound a ≤ a.used + ws.size
    · simp only [ite_eq_left stop]
    simp only [ite_eq_right stop]
    let i := target m a k
    have small : i < 2^64 := u64At_lt _ _
    have ix := UInt64.toNat_ofNat_of_lt' small
    by_cases endOf : a.validators ≤ i
    · have bad : getValidator s (UInt64.ofNat i) =
          .error (.indexOutOfRange (UInt64.ofNat i)) := by
        unfold getValidator
        rw [Array.getElem?_eq_none (by rw [ix,hs.size];exact endOf)]
      rw [bad,ite_eq_left endOf]
      rfl
    have ok : i < s.validators.data.size := by rw [hs.size];omega
    let b := s.validators.data[i]'ok
    have row : getValidator s (UInt64.ofNat i) = .ok b := by
      unfold getValidator
      rw [ix,Array.getElem?_eq_getElem ok]
    obtain ⟨eff,exitEq,addr⟩ :
        b.effectiveBalance.toNat = effective m a i ∧ b.exitEpoch.toNat = exitAt m a i ∧
        credentialAddress b.withdrawalCredentials = recipient m a i := hs.rows i ok
    have funds : getBalance s (UInt64.ofNat i) = .ok (UInt64.ofNat (balance m a i)) := by
      have hi : i < s.balances.data.size := by rw [hs.funds];omega
      unfold getBalance
      rw [ix,Array.getElem?_eq_getElem hi,← hs.balances i hi,UInt64.ofNat_toNat]
    have pay : getBalanceAfterWithdrawals s (UInt64.ofNat i)
        (prior m a ++ ws) = (do
          let sum ← withdrawn m a i ws
          remaining m a i sum) := by
      unfold getBalanceAfterWithdrawals
      simp only [← Array.foldlM_toList,Array.toList_append,funds]
      rfl
    have minimum : (toEthLibPreset a.preset).MIN_ACTIVATION_BALANCE = 32000000000 := by cases a.preset <;> rfl
    have okEq (x : UInt64) : (isEligibleForPartialWithdrawals (toEthLibPreset a.preset) b x = true) =
        eligible m a i x := by
      simp only [isEligibleForPartialWithdrawals,minimum,Bool.and_eq_true,decide_eq_true_eq,
        beq_iff_eq,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,and_assoc,eligible]
      rw [← UInt64.toNat_inj,eff,exitEq]
      rfl
    simp only [ite_eq_right endOf,row,pay,liftAccessor,Except.mapError,bind,Except.bind,
      addr,minimum,okEq,named,take,i]
    cases h : withdrawn m a (target m a k) ws with
    | error err => rfl
    | ok sum =>
      simp only
      cases r : remaining m a (target m a k) sum with
      | error err => rfl
      | ok x =>
        simp only
        split
        · cases appendWithdrawal ws next (UInt64.ofNat (target m a k)) (recipient m a (target m a k))
            (min (x - 32000000000) (UInt64.ofNat (requested m a k))) with
          | error err => rfl
          | ok p => exact ih p.1 p.2 _
        · exact ih ws next _

theorem agreement (_he : Entry m a) (hs : Matches m a s) :
    getPendingPartialWithdrawals s (supported a.era) (UInt64.ofNat a.first) (prior m a) = expected m a := by
  have room : EthLib.Base.Uint64.subChecked (toEthLibPreset a.preset).MAX_WITHDRAWALS_PER_PAYLOAD 1 =
      .ok (UInt64.ofNat (limit a)) := by unfold limit maxCount;cases a.preset <;> rfl
  have val : (UInt64.ofNat (limit a)).toNat = limit a := by unfold limit maxCount;cases a.preset <;> rfl
  unfold getPendingPartialWithdrawals
  simp only [room,liftAccessor,liftArith,bind,Except.bind,Except.mapError,EthLib.Base.ensure,priorSize,
    val,expected,hs.pending,bound,portion]
  by_cases ok : a.used ≤ bound a
  · unfold bound portion at ok
    simp [ok]
    exact rest hs _ _ _ _
  · unfold bound portion at ok
    simp [ok]

structure Published (m : Memory) (a : Args) (b : Memory)
    (ws : Array Withdrawal) (next : UInt64) (processed : Nat) : Prop where
  index : HoldsU64 b a.out next.toNat
  done : HoldsU64 b (a.out+8) processed
  bytes : HoldsU64 b (a.out+16) (listBytes a.preset)
  off : HoldsU64 b (a.out+24) 24
  count : HoldsU64 b (a.out+32) ws.size
  rows : ∀ i (hi : i < ws.size), ∀ j, j < 6 →
    HoldsU64 b (dest a i+40+j*8) (word ws[i] j)
  untouched : ∀ q, ¬Within a.out (40+ws.size*48) q → b q = m q

def Post (m : Memory) (a : Args) (st : Nat) (b : Memory) : Answer → Prop
  | .ok (ws,next,processed) => st = Status.OK ∧ Published m a b ws next processed
  | .error (.priorWithdrawalsAtLimit _ _) => st = Status.INVALID_WITHDRAWALS_LIMIT ∧ b = m
  | .error (.accessor (.indexOutOfRange _)) => st = Status.INVALID_VALIDATOR_INDEX
  | .error (.accessor (.arith (.underflow _ _))) => st = Status.INVALID_OVERFLOW
  | .error (.accessor (.arith .overflow)) => st = Status.INVALID_OVERFLOW
  | _ => False

structure Result (m : Memory) (a : Args) (st : Nat) (b : Memory) : Prop where
  outcome : if need a ≤ a.capacity then Post m a st b (expected m a)
    else st = Status.BUFFER_TOO_SMALL ∧ b = m
  ethlib : ∀ s : Pre a, Matches m a s →
    getPendingPartialWithdrawals s (supported a.era) (UInt64.ofNat a.first) (prior m a) = expected m a

def spec : Spec Args where
  name := "lantern_get_pending_partial_withdrawals"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := Result
  sufficient := fun _ a => need a ≤ a.capacity
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ enough res
  change Result m a st b at res
  have h := res.outcome
  rw [ite_eq_left (show need a ≤ a.capacity from enough)] at h
  unfold Post at h
  split at h
  · rw [h.1];decide
  · rw [h.1];decide
  · rw [h];decide
  · rw [h];decide
  · rw [h];decide
  · exact h.elim

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.GetPendingPartialWithdrawals
