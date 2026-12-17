import EthLib.Consensus.Transition.EpochRewards
import LanternReference.AppendPendingDeposit
import LanternReference.EpochReset
import LanternReference.IsActiveValidator

namespace Lantern.Reference.GetEligibleValidatorIndices

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconState Validator getEligibleValidatorIndices)
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)
export AppendPendingDeposit (readCongr)
export NodeBuilders (toEthLibPreset fixedBytes)
export ComputeEpochAtSlot (log2SlotsPerEpoch)

/-- The slot and registry are views of the input state. Entry binds both to memory. -/
structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  out : Nat
  extent : Nat
  room : Nat
  offset : Nat
  slot : UInt64
  items : Array Validator

def argsList (a : Args) := [a.state,a.out]
def Args.count (a : Args) := a.items.size

abbrev Shape := Preset
def shape (a : Args) := a.preset
def valRef : Shape → Nat
  | .mainnet => 0x80128
  | .minimal => 0x1128

def headAt (a : Args) := a.state+valRef (shape a)
def cursor (a : Args) (i : Nat) := a.state+a.offset+128*i
def cell (a : Args) (k : Nat) := a.out+24+8*k
def need (a : Args) := 24+8*a.count
def current (a : Args) := a.slot.toNat >>> log2SlotsPerEpoch (shape a)
def prev (a : Args) := current a - 1
def item (a : Args) (i : Nat) := a.items[i]?.getD
  (IsActiveValidator.validatorAt (fun _ => 0) 0)
def act (a : Args) (i : Nat) := (item a i).activationEpoch.toNat
def leaveEpoch (a : Args) (i : Nat) := (item a i).exitEpoch.toNat
def slashed (a : Args) (i : Nat) := (item a i).slashed
def withdraw (a : Args) (i : Nat) := (item a i).withdrawableEpoch.toNat
def selected (a : Args) (i : Nat) : Bool :=
  (decide (act a i ≤ prev a) && decide (prev a < leaveEpoch a i)) ||
    (slashed a i && decide (prev a+1 < withdraw a i))
def indices (a : Args) (n : Nat) := (List.range n).filter (selected a)
def used (a : Args) (n : Nat) := (indices a n).length

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  outFit : Fits a.out a.room
  stateAligned : a.state % 8 = 0
  outAligned : a.out % 8 = 0
  apart : Apart a.state a.extent a.out a.room
  header : 8 ≤ a.room
  fixed : fixedBytes a.preset a.fork ≤ a.offset
  aligned : a.offset % 8 = 0
  fits : a.offset+128*a.count ≤ a.extent
  extentEq : u64At m a.state = a.extent
  sizeEq : u64At m a.out = a.room
  slotEq : u64At m (a.state+48) = a.slot.toNat
  offsetEq : u64At m (headAt a) = a.offset
  countEq : u64At m (headAt a+8) = a.count
  records : ∀ i, i < a.count → IsActiveValidator.validatorAt m (cursor a i) = item a i

def Readable (a : Args) (q : Address) := Within a.state a.extent q ∨ Within a.out 8 q
def Writable (a : Args) (q : Address) :=
  need a ≤ a.room ∧ Within (a.out+8) (16+8*used a a.count) q

abbrev StateAt (a : Args) := BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork)

def Stored (a : Args) (l : List Nat) (f : Memory) :=
  ∀ j (hj : j < l.length), HoldsU64 f (cell a j) l[j]

/-- Success publishes the complete ETHLIB list. A short buffer is unchanged. -/
def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  (status = 0 ∧ need a ≤ a.room ∧ HoldsU64 f (a.out+8) 24 ∧
    HoldsU64 f (a.out+16) (used a a.count) ∧ Stored a (indices a a.count) f ∧
    ∀ s : StateAt a, s.slot = a.slot → s.validators.data = a.items →
      getEligibleValidatorIndices s = .ok ((indices a a.count).map UInt64.ofNat)) ∨
  (status = 1 ∧ a.room < need a ∧ f = m)

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_get_eligible_validator_indices"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ a => need a ≤ a.room
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ cap h
  change result m a status f at h
  rcases h with ⟨rfl,_⟩ | ⟨_,bad,_⟩
  · decide
  · exact False.elim (Nat.not_lt_of_le cap bad)

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.GetEligibleValidatorIndices
