import LanternReference.AddBuilderToRegistry
import LanternReference.WithdrawalAppend

namespace Lantern.Reference.GetBuilderWithdrawals

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BuilderPendingWithdrawal BeaconState Withdrawal getBuilderWithdrawals
  convertBuilderIndexToValidatorIndex TransitionError appendWithdrawal)
open GetIndexForNewBuilder (toEthLibPreset u64At_lt)
open WithdrawalAppend (addressAt word)
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

structure Args where
  preset : Preset
  state : Nat
  number : Nat
  prior : Nat
  out : Nat
  offset : Nat
  queued : Nat
  used : Nat
  first : Nat
  deriving Repr

def argsList (a : Args) := [a.state,a.number,a.prior,a.out]
def field (a : Args) := a.state + AddBuilderToRegistry.lastField a.preset
def base (a : Args) := a.state + a.offset
def source (a : Args) (i : Nat) := base a + i*40
def dest (a : Args) (i : Nat) := a.out + i*48
def maxCount (p : Preset) := (toEthLibPreset p).MAX_WITHDRAWALS_PER_PAYLOAD.toNat
def limit (a : Args) := maxCount a.preset - 1
def count (a : Args) := min (limit a - a.used) a.queued
def listBytes (p : Preset) := 24 + maxCount p * 48
def extent (a : Args) := 16 + listBytes a.preset
def Readable (a : Args) (q : Address) :=
  Within (field a) 16 q ∨ Within a.number 8 q ∨ Within (a.prior+16) 8 q ∨
    Within (base a) (40*a.queued) q
def Writable (a : Args) := Within a.out (extent a)

structure Entry (m : Memory) (a : Args) : Prop where
  headerFit : Fits (field a) 16
  stateAligned : a.state%8 = 0
  keyFit : Fits a.number 8
  keyAligned : a.number%8 = 0
  priorFit : Fits a.prior 24
  priorAligned : a.prior%8 = 0
  outFit : Fits a.out (extent a)
  outAligned : a.out%8 = 0
  start : u64At m (field a) = a.offset
  length : u64At m (field a+8) = a.queued
  index : u64At m a.number = a.first
  priorSize : u64At m (a.prior+16) = a.used
  rows : Fits (base a) (40*a.queued)
  aligned : a.offset%8 = 0
  separate : ∀ q, Readable a q → ¬ Writable a q

variable {m : Memory} {a : Args} {i : Nat}
theorem Entry.firstLt (h : Entry m a) : a.first < 2^64 := h.index ▸ u64At_lt m _
theorem Entry.usedLt (h : Entry m a) : a.used < 2^64 := h.priorSize ▸ u64At_lt m _
theorem Entry.queuedLt (h : Entry m a) : a.queued < 2^64 := h.length ▸ u64At_lt m _

def pending (m : Memory) (a : Args) (i : Nat) : BuilderPendingWithdrawal :=
  ⟨addressAt m (source a i), UInt64.ofNat (u64At m (source a i+24)),
    UInt64.ofNat (u64At m (source a i+32))⟩

def row (m : Memory) (a : Args) (i : Nat) : Withdrawal :=
  let p := pending m a i
  ⟨UInt64.ofNat (a.first+i),convertBuilderIndexToValidatorIndex p.builderIndex,p.feeRecipient,p.amount⟩

def values (m : Memory) (a : Args) : Nat → Array Withdrawal
  | 0 => #[]
  | i+1 => (values m a i).push (row m a i)

theorem size (m : Memory) (a : Args) (i : Nat) : (values m a i).size = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [values,Array.size_push,ih]

abbrev Pre (a : Args) := BeaconState (toEthLibPreset a.preset) .glamsterdam
def Matches (m : Memory) (a : Args) (i : Nat) (q : List BuilderPendingWithdrawal) :=
  i+q.length = a.queued ∧ ∀ j (h : j < q.length), q[j]'h = pending m a (i+j)
abbrev Answer := Except TransitionError (Array Withdrawal × UInt64 × Nat)

def paid (m : Memory) (a : Args) : Answer :=
  if a.first + count a < 2^64 then
    .ok (values m a (count a),UInt64.ofNat (a.first+count a),count a)
  else .error (.accessor (.arith .overflow))

def expected (m : Memory) (a : Args) : Answer :=
  if a.used ≤ limit a then paid m a else .error (.priorWithdrawalsAtLimit a.used (limit a))

theorem sweep (prior : Array Withdrawal) (hp : prior.size = a.used)
    (max : UInt64) (hm : max.toNat = limit a) (q : List BuilderPendingWithdrawal)
    (i : Nat) (matchQ : Matches m a i q) (hi : i ≤ count a) (small : a.first+i < 2^64) :
    getBuilderWithdrawals.loop prior max q (values m a i) (UInt64.ofNat (a.first+i)) i = paid m a := by
  induction q generalizing i with
  | nil =>
    have eq : i = count a := by have := matchQ.1;rw [List.length_nil] at this;unfold count at *;omega
    rw [getBuilderWithdrawals.loop,paid,ite_eq_left (by omega),eq]
    rfl
  | cons p q ih =>
    have len := matchQ.1
    rw [List.length_cons] at len
    rw [getBuilderWithdrawals.loop,hm,hp,size]
    split
    · have eq : i = count a := by unfold count at *;omega
      rw [paid,ite_eq_left (by omega),eq]
      rfl
    · have more : i+1 ≤ count a := by unfold count;omega
      have eq : p = pending m a i := matchQ.2 0 (by simp)
      subst p
      have tail : Matches m a (i+1) q := by
        refine ⟨by omega,fun j hj => ?_⟩
        rw [show i+1+j = i+(j+1) by omega]
        exact matchQ.2 (j+1) (by simp;omega)
      by_cases next : a.first+i+1 < 2^64
      · have step : UInt64.ofNat (a.first+i) + 1 = UInt64.ofNat (a.first+(i+1)) := by
          rw [← Nat.add_assoc,UInt64.ofNat_add (a.first+i) 1];rfl
        simp only [appendWithdrawal,EthLib.Base.Uint64.addChecked,UInt64.toNat_ofNat_of_lt' small,
          show (1 : UInt64).toNat = 1 from rfl,ite_eq_left next,step,
          EthLib.Consensus.liftAccessor,EthLib.Consensus.liftArith,bind,Except.bind,Except.mapError,pure,Except.pure]
        exact ih (i+1) tail more (by omega)
      · rw [paid,ite_eq_right (by omega)]
        simp only [appendWithdrawal,EthLib.Base.Uint64.addChecked,UInt64.toNat_ofNat_of_lt' small,
          show (1 : UInt64).toNat = 1 from rfl,ite_eq_right next,
          EthLib.Consensus.liftAccessor,EthLib.Consensus.liftArith,bind,Except.bind,Except.mapError]

theorem agreement (he : Entry m a) (s : Pre a) (prior : Array Withdrawal)
    (matchQ : Matches m a 0 (s.builderPendingWithdrawals (by decide)).data.toList)
    (hp : prior.size = a.used) :
    getBuilderWithdrawals s (by decide) (UInt64.ofNat a.first) prior = expected m a := by
  have lim : EthLib.Base.Uint64.subChecked (toEthLibPreset a.preset).MAX_WITHDRAWALS_PER_PAYLOAD 1 =
      .ok (UInt64.ofNat (limit a)) := by unfold limit maxCount;cases a.preset <;> rfl
  have val : (UInt64.ofNat (limit a)).toNat = limit a := by unfold limit maxCount;cases a.preset <;> rfl
  unfold getBuilderWithdrawals
  simp only [lim,EthLib.Consensus.liftAccessor,EthLib.Consensus.liftArith,bind,
    Except.bind,Except.mapError,EthLib.Base.ensure,hp,val,expected]
  by_cases h : a.used ≤ limit a
  · simp only [ite_eq_left h]
    exact sweep prior hp _ val _ 0 matchQ (Nat.zero_le _) he.firstLt
  · simp only [ite_eq_right h]


def mark (a : Args) : Nat :=
  if a.used ≤ limit a then
    if a.first + count a < 2^64 then Status.OK else Status.INVALID_OVERFLOW
  else Status.INVALID_WITHDRAWALS_LIMIT

def good (a : Args) := a.used ≤ limit a ∧ a.first + count a < 2^64
instance (a : Args) : Decidable (good a) := by unfold good;infer_instance

def header (a : Args) : Nat → Nat
  | 0 => a.first + count a
  | 1 => count a
  | 2 => listBytes a.preset
  | 3 => 24
  | _ => count a

structure Published (m : Memory) (a : Args) (b : Memory) : Prop where
  fields : ∀ j, j < 5 → HoldsU64 b (a.out+j*8) (header a j)
  rows : ∀ i, i < count a → ∀ j, j < 6 →
    HoldsU64 b (dest a i+40+j*8) (word (row m a i) j)
  untouched : ∀ q, ¬Within a.out (40+count a*48) q → b q = m q

structure Result (m : Memory) (a : Args) (st : Nat) (b : Memory) : Prop where
  status : st = mark a
  data : if good a then Published m a b else b = m
  ethlib : ∀ (s : Pre a) (prior : Array Withdrawal),
    Matches m a 0 (s.builderPendingWithdrawals (by decide)).data.toList →
    prior.size = a.used →
    getBuilderWithdrawals s (by decide) (UInt64.ofNat a.first) prior = expected m a

def spec : Spec Args where
  name := "lantern_get_builder_withdrawals"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := Result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ _ res
  change Result m a st b at res
  rw [res.status,mark]
  (repeat' split) <;> decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.GetBuilderWithdrawals
