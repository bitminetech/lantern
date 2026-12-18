import LanternReference.SrLayout

namespace Lantern.Reference.StateCacheSize

open Lantern.Models Lantern.Contract

/-- Only validators and size are passed as arguments. The read-only table
address is resolved from the linked instruction operands. -/
structure Args where
  preset : Preset
  fork : Fork
  validators : Nat
  size : Nat
  count : Nat
  table : Nat

def argsList (a : Args) := [a.validators,a.size]

def Args.plan (a : Args) : SrLayout.Args :=
  ⟨a.preset,a.fork,a.validators,a.table,a.size,0,a.count⟩

def required (a : Args) : Nat :=
  let rows := SrLayout.tableFor a.preset a.fork
  SrLayout.finish a.count (SrLayout.header rows) rows

abbrev Entry (m : Memory) (a : Args) := SrLayout.Entry m a.plan
abbrev Readable (a : Args) := SrLayout.Readable a.plan
abbrev Writable (a : Args) := Within a.size 8

def result (_ : Memory) (a : Args) (v : Nat) (b : Memory) :=
  v = Status.OK ∧ HoldsU64 b a.size (required a)

def budget (a : Args) := 16 + SrLayout.budget a.plan

def spec : Spec Args where
  name := "lantern_state_cache_size"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_sr_layout"]
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 128
    | _, _, _ => 32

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

end Lantern.Reference.StateCacheSize
