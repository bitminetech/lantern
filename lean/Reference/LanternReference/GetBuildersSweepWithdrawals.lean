import LanternReference.GetBuilderWithdrawals

namespace Lantern.Reference.GetBuildersSweepWithdrawals

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Builder BeaconState Withdrawal getBuildersSweepWithdrawals
  convertBuilderIndexToValidatorIndex getCurrentEpoch getBuilder getBuilderBalanceAfterWithdrawals
  TransitionError AccessorError appendWithdrawal liftArith liftAccessor)
open GetIndexForNewBuilder (toEthLibPreset buildersOffset u64At_lt slotsPerEpoch)
open WithdrawalAppend (addressAt word withdrawalAt)
open GetBuilderWithdrawals (listBytes maxCount Answer)

set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

structure Args where
  preset : Preset
  state : Nat
  number : Nat
  prior : Nat
  scratch : Nat
  out : Nat
  offset : Nat
  builders : Nat
  start : Nat
  slot : Nat
  used : Nat
  first : Nat
  capacity : Nat
  deriving Repr

def argsList (a : Args) := [a.state,a.number,a.prior,a.scratch,a.out]
def field (a : Args) := a.state + buildersOffset a.preset
def base (a : Args) := a.state + a.offset
def source (a : Args) (i : Nat) := base a + i*96
def dest (a : Args) (i : Nat) := a.out + i*48
def limit (a : Args) := maxCount a.preset - 1
def visits (a : Args) := min a.builders (toEthLibPreset a.preset).MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat
def need (a : Args) := 8 + listBytes a.preset
def extent (a : Args) := 16 + listBytes a.preset
def epoch (a : Args) := a.slot / slotsPerEpoch a.preset
def Readable (a : Args) (q : Address) :=
  Within (a.state+48) 8 q ∨ Within (field a) 24 q ∨ Within (base a) (96*a.builders) q ∨
  Within a.number 8 q ∨ Within a.prior (24+a.used*48) q ∨ Within a.scratch 8 q
def Writable (a : Args) := Within a.out (extent a)

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state (buildersOffset a.preset+24)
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
  length : u64At m (field a+8) = a.builders
  cursor : u64At m (field a+16) = a.start
  clock : u64At m (a.state+48) = a.slot
  index : u64At m a.number = a.first
  priorSize : u64At m (a.prior+16) = a.used
  size : u64At m a.scratch = a.capacity
  rows : Fits (base a) (96*a.builders)
  aligned : a.offset%8 = 0
  separate : ∀ q, Readable a q → ¬ Writable a q

variable {m : Memory} {a : Args}
theorem Entry.firstLt (h : Entry m a) : a.first < 2^64 := h.index ▸ u64At_lt m _
theorem Entry.startLt (h : Entry m a) : a.start < 2^64 := h.cursor ▸ u64At_lt m _
theorem Entry.slotLt (h : Entry m a) : a.slot < 2^64 := h.clock ▸ u64At_lt m _
theorem Entry.usedLt (h : Entry m a) : a.used < 2^64 := h.priorSize ▸ u64At_lt m _
theorem Entry.buildersLt (h : Entry m a) : a.builders < 2^64 := h.length ▸ u64At_lt m _
theorem Entry.capLt (h : Entry m a) : a.capacity < 2^64 := h.size ▸ u64At_lt m _

def prior (m : Memory) (a : Args) : Array Withdrawal :=
  Array.ofFn fun i : Fin a.used => withdrawalAt m (a.prior+24+i.val*48)
theorem priorSize (m : Memory) (a : Args) : (prior m a).size = a.used := Array.size_ofFn

abbrev Pre (a : Args) := BeaconState (toEthLibPreset a.preset) .glamsterdam
def balance (m : Memory) (a : Args) (i : Nat) := u64At m (source a i+72)
def due (m : Memory) (a : Args) (i : Nat) := u64At m (source a i+88)
def recipient (m : Memory) (a : Args) (i : Nat) := addressAt m (source a i+49)

structure Matches (m : Memory) (a : Args) (s : Pre a) : Prop where
  slot : s.slot.toNat = a.slot
  start : (s.nextWithdrawalBuilderIndex (by decide)).toNat = a.start
  size : (s.builders (by decide)).data.size = a.builders
  rows : ∀ i (h : i < (s.builders (by decide)).data.size),
    let b := (s.builders (by decide)).data[i]'h
    b.balance.toNat = balance m a i ∧ b.withdrawableEpoch.toNat = due m a i ∧
      b.executionAddress = recipient m a i

def named (i : Nat) := convertBuilderIndexToValidatorIndex (UInt64.ofNat i)
def add (i : Nat) (sum : UInt64) (w : Withdrawal) : Except AccessorError UInt64 :=
  if w.validatorIndex = named i then liftArith (EthLib.Base.Uint64.addChecked sum w.amount)
  else .ok sum

def withdrawn (m : Memory) (a : Args) (i : Nat) (ws : Array Withdrawal) :=
  ((prior m a).toList ++ ws.toList).foldlM (add i) (0 : UInt64)

def remaining (m : Memory) (a : Args) (i : Nat) (sum : UInt64) :=
  EthLib.Base.Uint64.saturatingSub (UInt64.ofNat (balance m a i)) sum

def advance (i n : Nat) := if i+1 < n then i+1 else 0
def loop (m : Memory) (a : Args) : Nat → Array Withdrawal → UInt64 → Nat → Nat → Answer
  | 0, ws, next, _, processed => .ok (ws,next,processed)
  | fuel+1, ws, next, i, processed => do
    if limit a ≤ a.used + ws.size then return (ws,next,processed)
    if a.builders ≤ i then throw (.accessor (.builderIndexOutOfRange (UInt64.ofNat i)))
    let sum ← liftAccessor (withdrawn m a i ws)
    let amount := remaining m a i sum
    let (ws,next) ←
      if due m a i ≤ epoch a ∧ 0 < amount then
        liftAccessor (appendWithdrawal ws next (named i) (recipient m a i) amount)
      else pure (ws,next)
    loop m a fuel ws next (advance i a.builders) (processed+1)

def expected (m : Memory) (a : Args) : Answer :=
  if a.used ≤ limit a then loop m a (visits a) #[] (UInt64.ofNat a.first) a.start 0
  else .error (.priorWithdrawalsAtLimit a.used (limit a))


variable {s : Pre a}

theorem advanceEq {i n : Nat} (hi : i < n) : (i+1)%n = advance i n := by
  unfold advance
  split
  · exact Nat.mod_eq_of_lt (by omega)
  rw [show i+1 = n by omega,Nat.mod_self]

theorem rest (he : Entry m a) (hs : Matches m a s) (lim : UInt64) (val : lim.toNat = limit a)
    (fuel : Nat) (ws : Array Withdrawal) (next : UInt64) (i processed : Nat) (small : i < 2^64) :
    getBuildersSweepWithdrawals.loop s (by decide) (prior m a) (getCurrentEpoch s)
      a.builders lim fuel ws next (UInt64.ofNat i) processed =
      loop m a fuel ws next i processed := by
  induction fuel generalizing ws next i processed with
  | zero => rw [getBuildersSweepWithdrawals.loop,loop];rfl
  | succ fuel ih =>
    rw [getBuildersSweepWithdrawals.loop,loop,val,priorSize]
    by_cases full : limit a ≤ a.used + ws.size
    · simp only [ite_eq_left full]
    simp only [ite_eq_right full]
    have ix := UInt64.toNat_ofNat_of_lt' small
    by_cases endOf : a.builders ≤ i
    · have bad : getBuilder s (by decide) (UInt64.ofNat i) =
          .error (.builderIndexOutOfRange (UInt64.ofNat i)) := by
        unfold getBuilder
        rw [Array.getElem?_eq_none (by rw [ix,hs.size];exact endOf)]
      rw [bad,ite_eq_left endOf]
      rfl
    have ok : i < (s.builders (by decide)).data.size := by rw [hs.size];omega
    let b := (s.builders (by decide)).data[i]'ok
    have row : getBuilder s (by decide) (UInt64.ofNat i) = .ok b := by
      unfold getBuilder
      rw [ix,Array.getElem?_eq_getElem ok]
    obtain ⟨bal,dueEq,addr⟩ : b.balance.toNat = balance m a i ∧
        b.withdrawableEpoch.toNat = due m a i ∧ b.executionAddress = recipient m a i := hs.rows i ok
    have pay : getBuilderBalanceAfterWithdrawals s (by decide) (UInt64.ofNat i)
        (prior m a ++ ws) = (do
          let sum ← withdrawn m a i ws
          pure (remaining m a i sum)) := by
      unfold getBuilderBalanceAfterWithdrawals
      simp only [← Array.foldlM_toList,Array.toList_append,row]
      simp only [withdrawn,remaining,← bal,UInt64.ofNat_toNat,bind,Except.bind,pure,Except.pure]
      rfl
    have whenDue : (b.withdrawableEpoch ≤ getCurrentEpoch s) = (due m a i ≤ epoch a) := by
      simp only [UInt64.le_iff_toNat_le,dueEq,getCurrentEpoch,EthLib.Consensus.computeEpochAtSlot,
        UInt64.toNat_div,hs.slot,epoch,slotsPerEpoch]
    have cap := he.buildersLt
    have step : EthLib.Base.Uint64.addChecked (UInt64.ofNat i) 1 = .ok (UInt64.ofNat (i+1)) := by
      rw [EthLib.Base.Uint64.addChecked,ix,show (1 : UInt64).toNat = 1 from rfl,ite_eq_left (by omega),UInt64.ofNat_add];rfl
    have mod : ((UInt64.ofNat (i+1)).toNat % a.builders).toUInt64 =
        UInt64.ofNat (advance i a.builders) := by
      rw [UInt64.toNat_ofNat_of_lt' (show i+1 < 2^64 by omega),advanceEq (by omega)]
    have lt : advance i a.builders < 2^64 := by unfold advance;split <;> omega
    simp only [ite_eq_right endOf,row,pay,step,mod,liftAccessor,liftArith,Except.mapError,bind,Except.bind,
      whenDue,addr,pure,Except.pure]
    cases h : withdrawn m a i ws with
    | error err => rfl
    | ok sum =>
      simp only [named]
      split
      · cases appendWithdrawal ws next (convertBuilderIndexToValidatorIndex (UInt64.ofNat i))
          (recipient m a i) (remaining m a i sum) with
        | error err => rfl
        | ok p => exact ih p.1 p.2 _ _ lt
      · exact ih ws next _ _ lt


theorem agreement (he : Entry m a) (hs : Matches m a s) :
    getBuildersSweepWithdrawals s (by decide) (UInt64.ofNat a.first) (prior m a) = expected m a := by
  have lim : EthLib.Base.Uint64.subChecked (toEthLibPreset a.preset).MAX_WITHDRAWALS_PER_PAYLOAD 1 =
      .ok (UInt64.ofNat (limit a)) := by unfold limit maxCount;cases a.preset <;> rfl
  have val : (UInt64.ofNat (limit a)).toNat = limit a := by unfold limit maxCount;cases a.preset <;> rfl
  have start : s.nextWithdrawalBuilderIndex (by decide) = UInt64.ofNat a.start := by
    rw [← hs.start,UInt64.ofNat_toNat]
  unfold getBuildersSweepWithdrawals
  simp only [lim,liftAccessor,liftArith,bind,Except.bind,Except.mapError,EthLib.Base.ensure,priorSize,
    val,expected,hs.size,start]
  by_cases ok : a.used ≤ limit a
  · simp only [ite_eq_left ok]
    exact rest he hs _ val _ _ _ _ _ he.startLt
  · simp only [ite_eq_right ok]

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
  | .error (.accessor (.builderIndexOutOfRange _)) => st = Status.INVALID_VALIDATOR_INDEX
  | .error (.accessor (.arith .overflow)) => st = Status.INVALID_OVERFLOW
  | _ => False

structure Result (m : Memory) (a : Args) (st : Nat) (b : Memory) : Prop where
  outcome : if need a ≤ a.capacity then Post m a st b (expected m a)
    else st = Status.BUFFER_TOO_SMALL ∧ b = m
  ethlib : ∀ s : Pre a, Matches m a s →
    getBuildersSweepWithdrawals s (by decide) (UInt64.ofNat a.first) (prior m a) = expected m a

def spec : Spec Args where
  name := "lantern_get_builders_sweep_withdrawals"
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
  · exact h.elim

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.GetBuildersSweepWithdrawals
