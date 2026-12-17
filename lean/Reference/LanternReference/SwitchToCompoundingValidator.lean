import LanternReference.QueueExcessActiveBalance

namespace Lantern.Reference.SwitchToCompoundingValidator

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Validator switchToCompoundingValidator)
export QueueExcessActiveBalance (Args Shape Entry argsList shape head balRef base header valRef prevCount
  offset dst room src cell threshold limit space Readable Good StateAt Key pending Write readCongr u64At_lt)

def credential (a : Args) := src a + 48
def sufficient (a : Args) := space a
instance (a : Args) : Decidable (sufficient a) := by unfold sufficient;infer_instance

def Writable (a : Args) (q : Address) :=
  (space a ∧ Within (credential a) 1 q) ∨ QueueExcessActiveBalance.Writable a q

def Matches (m f : Memory) (a : Args) : Prop :=
  ∀ (s : StateAt a) (era : .pectra ≤ forkToEthLib a.fork) (v : Validator),
    s.balances.data[a.pos]? = some (UInt64.ofNat a.balance) →
    s.validators.data[a.pos]? = some v → Key m a v →
    (s.pendingDeposits era).data.size = a.count →
    ∃ t, switchToCompoundingValidator s era (UInt64.ofNat a.pos) = .ok t ∧
      (∃ u, t.validators.data[a.pos]? = some u ∧ Key f a u) ∧
      t.balances.data[a.pos]? = some (UInt64.ofNat (u64At f (cell a))) ∧
      (t.pendingDeposits era).data =
        (if threshold < a.balance then (s.pendingDeposits era).data.push (pending f (dst a))
          else (s.pendingDeposits era).data) ∧
      HoldsU64 f (prevCount a) (t.pendingDeposits era).data.size

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if sufficient a then status = 0 ∧ Matches m f a else status = 1 ∧ f = m

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_switch_to_compounding_validator"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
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
  intro m a status f _ hs h
  change result m a status f at h
  change sufficient a at hs
  rw [result,ite_eq_left hs] at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SwitchToCompoundingValidator
