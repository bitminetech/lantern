import LanternReference.EpochReset
import LanternReference.AppendPendingDeposit
import EthLib.Consensus.Participation

namespace Lantern.Reference.SetOrAppendList

open Lantern.Models Lantern.Contract
open EthLib.Consensus EthLib.Serialization.Ssz
export GetCurrentEpoch (u64At_lt)
export EpochReset (Write)

/-- The first four fields are the pointer arguments. The remaining fields
record the code profile, accessible extent and decoded list layout. -/
structure Args where
  state : Nat
  part : Nat
  index : Nat
  value : Nat
  preset : Lantern.Models.Preset
  fork : Lantern.Models.Fork
  extent : Nat
  field : Nat
  nextField : Nat
  stride : Nat
  start : Nat
  count : Nat
  stop : Nat
  pos : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.part,a.index,a.value]
def header (a : Args) := a.state + a.field
def endRef (a : Args) := a.state + a.nextField
def offset (a : Args) := a.start + a.pos * a.stride
def dst (a : Args) := a.state + offset a
def room (a : Args) := a.stop - offset a
def maxEntries (a : Args) := (NodePending.toEthLibPreset a.preset).VALIDATOR_REGISTRY_LIMIT.toNat
def limit (a : Args) := forkLimit .glamsterdam (forkToEthLib a.fork) (maxEntries a) none
def capped (a : Args) := decide (a.fork ≠ .gloas)
def bound (cap : Bool) : Nat := if cap then 2^40 else 2^64-1
def newCount (a : Args) := if a.pos = a.count then a.count+1 else a.count
def sufficient (a : Args) : Prop :=
  a.pos ≠ a.count ∨ (a.pos < bound (capped a) ∧ a.stride ≤ room a)
instance (a : Args) : Decidable (sufficient a) := by unfold sufficient;infer_instance

/-- The selected PartRef is in the fixed fields, with its boundary taken
from another PartRef or the size at offset zero. A valid index may equal
the count even when the part is full. No room assumption is made. -/
structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  partFit : Fits a.part 24
  indexFit : Fits a.index 8
  valueFit : Fits a.value a.stride
  stateAligned : a.state % 8 = 0
  partAligned : a.part % 8 = 0
  indexAligned : a.index % 8 = 0
  valueAligned : a.value % 8 = 0
  partApart : Apart a.state a.extent a.part 24
  indexApart : Apart a.state a.extent a.index 8
  valueApart : Apart a.state a.extent a.value a.stride
  fieldAligned : a.field % 8 = 0
  nextAligned : a.nextField % 8 = 0
  startAligned : a.start % 8 = 0
  stopAligned : a.stop % 8 = 0
  afterSize : 8 ≤ a.field
  fixed : a.field+16 ≤ a.start
  nextFixed : a.nextField+8 ≤ a.start
  separate : a.nextField+8 ≤ a.field ∨ a.field+16 ≤ a.nextField
  shape : a.stride = 1 ∨ (a.stride % 8 = 0 ∧ 8 ≤ a.stride)
  position : a.pos ≤ a.count
  live : a.start + a.count * a.stride ≤ a.stop
  fits : a.stop ≤ a.extent
  bounded : withinBound (limit a) a.count
  sizeEq : u64At m a.state = a.extent
  fieldEq : u64At m a.part = a.field
  nextEq : u64At m (a.part+8) = a.nextField
  strideEq : u64At m (a.part+16) = a.stride
  posEq : u64At m a.index = a.pos
  startEq : u64At m (header a) = a.start
  countEq : u64At m (header a+8) = a.count
  stopEq : u64At m (endRef a) = a.stop

def Readable (a : Args) (q : Address) :=
  Within a.state a.extent q ∨ Within a.part 24 q ∨ Within a.index 8 q ∨ Within a.value a.stride q

def Writable (a : Args) (q : Address) :=
  sufficient a ∧ ((a.pos = a.count ∧ Within (header a+8) 8 q) ∨ Within (dst a) a.stride q)

def Copied (m f : Memory) (a : Args) :=
  ∀ j, j < a.stride → byteAt f (dst a+j) = byteAt m (a.value+j)

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if sufficient a then status = Status.OK ∧ HoldsU64 f (header a+8) (newCount a) ∧ Copied m f a
  else status = Status.BUFFER_TOO_SMALL

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_set_or_append_list"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.state a.extent
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ => sufficient
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st f _ ok res
  change result m a st f at res
  change sufficient a at ok
  rw [result,ite_eq_left ok] at res
  rw [res.1];decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SetOrAppendList
