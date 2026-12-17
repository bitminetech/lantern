import LanternReference.SeenSize
import EthLib.Consensus.ForkChoice.PayloadVotes

namespace Lantern.Reference.ShouldBuildOnFull

open Lantern.Models Lantern.Contract
open EthLib.Base

structure Args where
  preset : Preset
  view : Nat
  out : Nat
  head : UInt64
  requested : UInt64
  full : Bool
  late : Bool
  missing : Bool
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  viewFit : Fits a.view 40
  outFit : Fits a.out 8
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  apart : Apart a.out 8 a.view 40
  headEq : u64At m a.view = a.head.toNat
  requestedEq : u64At m (a.view+8) = a.requested.toNat
  fullEq : u64At m (a.view+16) = a.full.toNat
  lateEq : u64At m (a.view+24) = a.late.toNat
  missingEq : u64At m (a.view+32) = a.missing.toNat

def Readable (a : Args) (q : Address) := Within a.view 40 q
def Writable (a : Args) (q : Address) := Within a.out 8 q

def decision (a : Args) : Except EthLib.Consensus.ForkChoiceError Bool := do
  let next ← (Uint64.addChecked a.head 1).mapError .arith
  if next ≠ a.requested then return a.full
  if !a.full then return false
  if a.late then return false
  if a.missing then return false
  return true

section
open EthLib.Consensus

/-- Resolving the head and the two short-circuited committee queries gives
    precisely the Gloas decision, including the checked successor. -/
theorem agrees {p : EthLib.Consensus.Preset} {f : EthLib.Base.Fork}
    (store : Store p f) (g : .glamsterdam ≤ f) (node : ForkChoiceNode)
    (block : BeaconBlock p f) (a : Args)
    (found : store.block node.root = .ok block)
    (slot : block.slot = a.head)
    (status : node.payloadStatus = if a.full then .full else .empty)
    (late : a.head.toNat+1 = a.requested.toNat → a.full = true →
      store.payloadTimeliness g node.root false = .ok a.late)
    (missing : a.head.toNat+1 = a.requested.toNat → a.full = true → a.late = false →
      store.payloadDataAvailability g node.root false = .ok a.missing) :
    store.shouldBuildOnFull g node a.requested = decision a := by
  unfold Store.shouldBuildOnFull decision
  cases hf : a.full <;> simp [status, hf, found, slot, Bind.bind, Except.bind, Except.mapError,
    Uint64.addChecked, pure, Except.pure]
  all_goals split <;> simp_all
  rename_i next hnext
  split
  · next same =>
      have prev : a.head.toNat + 1 = a.requested.toNat := by
        by_cases h : a.head.toNat + 1 < 18446744073709551616
        · rw [ite_eq_left h] at hnext
          change (Except.ok (a.head+1) : Except ForkChoiceError UInt64) = .ok next at hnext
          rw [← same, ← Except.ok.inj hnext, UInt64.toNat_add]
          exact (Nat.mod_eq_of_lt h).symm
        · rw [ite_eq_right h] at hnext
          contradiction
      rw [late prev]
      cases hl : a.late
      · rw [missing prev hl]
      · rfl
  · rfl
end

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  match decision a with
  | .ok b => status = Status.OK ∧ HoldsU64 f a.out b.toNat
  | .error _ => status = Status.INVALID_OVERFLOW ∧ f = m

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_should_build_on_full"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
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
  intro m a status f _ _ h
  change result m a status f at h
  unfold result at h
  split at h <;> rw [h.1] <;> decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ShouldBuildOnFull
