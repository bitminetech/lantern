import LanternReference.MetricsObserve

namespace Lantern.Reference.AppMetObs
open Lantern.Models Lantern.Contract

/-- The linked destination is public image metadata. Only the histogram,
selector and sample pointers are passed to the bridge. -/
structure Args where
  plan : MetricsObserve.Args
  target : Address

abbrev argsList (a : Args) := MetricsObserve.argsList a.plan
abbrev Entry (m : Memory) (a : Args) := MetricsObserve.Entry m a.plan
abbrev Readable (a : Args) := MetricsObserve.readable (fun _ => 0) a.plan
abbrev Writable (a : Args) := MetricsObserve.writable (fun _ => 0) a.plan
abbrev result (m : Memory) (a : Args) := MetricsObserve.result m a.plan

def spec : Spec Args where
  name := "lantern_app_met_obs"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ => Writable
  result := result
  sufficient := fun _ _ => True
  secret := fun _ => Writable
  callees := ["lantern_metrics_observe"]
  stackBound
    | .x86_64, _, _ => 24
    | _, _, _ => 16

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s b _ _ h
  change result m a s b at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.AppMetObs
