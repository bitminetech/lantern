import LanternReference.ConsensusEquality

namespace Lantern.Reference.ProduceDiffer

open Lantern.Models Lantern.Contract
open ConsensusEquality (root words)

abbrev Args := ConsensusEquality.Args
abbrev argsList := ConsensusEquality.argsList
abbrev Entry := ConsensusEquality.Entry 32

/-- The caller embeds the 20-byte execution address into a root by
adding twelve zero bytes. Full roots are already in this format. -/
def ref (m : Memory) (a : Args) : Nat :=
  if root m a.left = root m a.right then 0 else 1

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = if words m a.left a.right 4 then 0 else 1 := by
  simp only [ref,ConsensusEquality.root_eq]

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_produce_differ"
  entry := Entry
  readable := fun _ a x => Within a.left 32 x ∨ Within a.right 32 x
  writable := fun _ a x => Within a.out 8 x
  state := fun _ _ _ => False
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

end Lantern.Reference.ProduceDiffer
