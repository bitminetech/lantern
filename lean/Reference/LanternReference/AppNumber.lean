import LanternReference.AppDecimal

namespace Lantern.Reference.AppNumber

open Lantern.Models Lantern.Contract

abbrev Args := AppDecimal.Args
abbrev Entry := AppDecimal.Entry
abbrev argsList := AppDecimal.argsList
abbrev reference := AppDecimal.reference
abbrev ref := AppDecimal.ref
abbrev result := AppDecimal.result
abbrev ControlTrace := AppDecimal.ControlTrace

def spec : Spec Args := { AppDecimal.spec with name := "lantern_app_number" }

theorem capacity : spec.CapacityRulesOutTooSmall := AppDecimal.capacity

theorem equal_of_decimal {isa : Isa} {bound : Memory → Args → Nat} {machine : Machine Args}
    (h : AppDecimal.spec.Equal isa bound machine) : spec.Equal isa bound machine := by
  intro e m a entry admitted
  obtain ⟨terminates, correct⟩ := h e m a entry admitted
  refine ⟨terminates, fun f run exec => ?_⟩
  obtain ⟨g, returned⟩ := correct f run exec
  exact ⟨⟨g.result, g.writes, g.reads, g.unchanged, g.rollback, g.noFailedEffects,
    g.calls, g.stack, g.steps, g.effects⟩, returned⟩

end Lantern.Reference.AppNumber
