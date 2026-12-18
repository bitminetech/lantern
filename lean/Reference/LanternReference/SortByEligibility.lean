import EthLib.Consensus.Transition.Upgrade
import LanternReference.SeenSize

namespace Lantern.Reference.SortByEligibility
open Lantern.Models Lantern.Contract
open EthLib.Consensus (ValidatorIndex Epoch Validator)

/-- Lexicographic order on the two unsigned 64-bit fields. -/
def key (epochs : Nat → Epoch) (i : ValidatorIndex) :=
  (epochs i.toNat).toNat * 2^64 + i.toNat

def sort (epochs : Nat → Epoch) (xs : List ValidatorIndex) :=
  xs.mergeSort (fun i j => key epochs i ≤ key epochs j)

structure Args where
  entries : Nat
  count : Nat
  xs : List ValidatorIndex
  table : Nat
  countV : Nat
  epochs : Nat → Epoch

def argsList (a : Args) := [a.entries,a.count,a.table]

def cell (a : Args) (i : Nat) := a.entries+8*i

def slot (a : Args) (i : Nat) := a.table+128*i+96

def Stored (m : Memory) (a : Args) (xs : List ValidatorIndex) :=
  ∀ i (h : i < xs.length), u64At m (cell a i) = xs[i].toNat

structure Entry (m : Memory) (a : Args) : Prop where
  entriesFit : Fits a.entries (8*a.xs.length)
  countFit : Fits a.count 8
  entriesAligned : a.entries % 8 = 0
  countAligned : a.count % 8 = 0
  apart : Apart a.entries (8*a.xs.length) a.count 8
  tableFit : Fits a.table (128*a.countV)
  tableAligned : a.table % 8 = 0
  separate : Apart a.entries (8*a.xs.length) a.table (128*a.countV)
  inputs : Apart a.count 8 a.table (128*a.countV)
  indices : ∀ i ∈ a.xs, i.toNat < a.countV
  fields : ∀ i, i < a.countV → u64At m (slot a i) = (a.epochs i).toNat
  size : u64At m a.count = a.xs.length
  data : Stored m a a.xs

def Writable (a : Args) (p : Address) := Within a.entries (8*a.xs.length) p

def Readable (a : Args) (p : Address) := Writable a p ∨ Within a.count 8 p ∨ Within a.table (128*a.countV) p

def result (_ : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ Stored m' a (sort a.epochs a.xs)

def budget (a : Args) := 256 * (a.xs.length+1) * (a.xs.length+1)

def spec : Spec Args where
  name := "lantern_sort_by_eligibility"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ => Writable
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SortByEligibility
