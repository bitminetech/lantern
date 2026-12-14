import LanternReference.ConsensusEquality

namespace Lantern.Reference.E1vSame

open Lantern.Models Lantern.Contract
open ConsensusEquality (scalar root words)

abbrev Args := ConsensusEquality.Args
abbrev argsList := ConsensusEquality.argsList
abbrev Entry := ConsensusEquality.Entry 72

def value (m : Memory) (p : Nat) : EthLib.Consensus.Eth1Data :=
  ⟨root m p,scalar m (p+32),root m (p+40)⟩

def reference (l r : EthLib.Consensus.Eth1Data) : Nat := if l = r then 1 else 0

def ref (m : Memory) (a : Args) := reference (value m a.left) (value m a.right)

theorem value_eq (m : Memory) (l r : Nat) :
    value m l = value m r ↔ words m l r 9 = true := by
  simp only [value, EthLib.Consensus.Eth1Data.mk.injEq,
    ConsensusEquality.scalar_eq, ConsensusEquality.root_eq, words, Bool.and_eq_true,
    decide_eq_true_eq, and_true, Nat.add_assoc, and_assoc]
  <;> rfl

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = if words m a.left a.right 9 then 1 else 0 := by
  simp only [ref,reference,value_eq]

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_e1v_same"
  entry := Entry
  readable := fun _ a x => Within a.left 72 x ∨ Within a.right 72 x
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

end Lantern.Reference.E1vSame
