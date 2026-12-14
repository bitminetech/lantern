import LanternReference.AppStoreSlot

/-! The node uses the same Store time projection and error translation as the app. -/
namespace Lantern.Reference.NodeStoreSlot

open Lantern.Contract

abbrev Args := AppStoreSlot.Args
abbrev argsList := AppStoreSlot.argsList
abbrev Entry := AppStoreSlot.Entry

/-- The node borrows the Store time view and publishes a slot for every readable view. -/
def spec : Spec Args :=
  { AppStoreSlot.spec with name := "lantern_node_store_slot" }

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

/-- The two named slot contracts have identical guarantee fields. -/
theorem equalOfApp {isa : Lantern.Models.Isa} {bound : Memory → Args → Nat} {machine : Machine Args}
    (shared : AppStoreSlot.spec.Equal isa bound machine) : spec.Equal isa bound machine := by
  intro e m a entry admitted
  obtain ⟨existsRun, everyRun⟩ := shared e m a entry admitted
  refine ⟨existsRun, ?_⟩
  intro f run executed
  obtain ⟨g, returned⟩ := everyRun f run executed
  exact ⟨⟨g.result, g.writes, g.reads, g.unchanged, g.rollback, g.noFailedEffects,
    g.calls, g.stack, g.steps, g.effects⟩, returned⟩

theorem capacity : spec.CapacityRulesOutTooSmall :=
  AppStoreSlot.capacity

end Lantern.Reference.NodeStoreSlot
