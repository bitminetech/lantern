import LanternReference.MergeTransitionBlock

namespace Lantern.Reference.ExecutionEnabled

open Lantern.Contract Lantern.Models EthLib.Consensus
export Lantern.Reference.MergeTransitionBlock (Args argsList Entry Readable Writable Represents
  represented bodyAt payloadZero payloadBase payloadPart payloadOffset)
export Lantern.Reference.IsMergeTransitionComplete (ethPreset headerPart headerBase headerOffset
  headerAt headerZero stateAt)

set_option maxHeartbeats 1000000

def ref (m : Memory) (a : Args) : Nat :=
  if isExecutionEnabled (stateAt m a.toArgs) (bodyAt m a) (by decide) then 1 else 0


open Classical in
theorem eval {m : Memory} {a : Args} (he : Entry m a)
    {st : BeaconState (ethPreset a.preset) .bellatrix}
    {b : BeaconBlockBody (ethPreset a.preset) .bellatrix} (h : Represents m a st b) :
    (if isExecutionEnabled st b (by decide) then 1 else 0 : Nat) =
    if headerZero m a.toArgs then (if payloadZero m a then 0 else 1) else 1 := by
  have block := MergeTransitionBlock.eval he h
  have comp := IsMergeTransitionComplete.flag_eq he.toEntry
  rw [IsMergeTransitionComplete.pinned_projection m a.toArgs st h.1] at comp
  unfold isExecutionEnabled
  by_cases hz : headerZero m a.toArgs
  · rw [ite_eq_left hz] at comp block ⊢
    have off : isMergeTransitionComplete st (by decide) = false := by
      split at comp
      · contradiction
      · next hn => exact Bool.eq_false_iff.mpr hn
    rw [off,Bool.or_false];exact block
  · rw [ite_eq_right hz] at comp ⊢
    have on : isMergeTransitionComplete st (by decide) = true := by
      split at comp
      · assumption
      · contradiction
    simp [on]

open Classical in
theorem refEq {m : Memory} {a : Args} (he : Entry m a) :
    ref m a = if headerZero m a.toArgs then (if payloadZero m a then 0 else 1) else 1 :=
  eval he (represented he)

theorem agrees {m : Memory} {a : Args} (he : Entry m a)
    {st : BeaconState (ethPreset a.preset) .bellatrix}
    {b : BeaconBlockBody (ethPreset a.preset) .bellatrix} (h : Represents m a st b) :
    ref m a = if isExecutionEnabled st b (by decide) then 1 else 0 :=
  (refEq he).trans (eval he h).symm

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = 0 ∧ HoldsU64 f a.out (ref m a) ∧
  ∀ st b, Represents m a st b → ref m a = if isExecutionEnabled st b (by decide) then 1 else 0

def spec : Spec Args where
  name := "lantern_is_execution_enabled"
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
  intro m a s f _ _ h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ExecutionEnabled
