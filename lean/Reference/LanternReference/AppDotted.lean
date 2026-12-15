import LanternReference.AppIpv4

namespace Lantern.Reference.AppDotted

open Lantern.Models Lantern.Contract

abbrev Args := AppIpv4.Args
abbrev Entry := AppIpv4.Entry
abbrev argsList := AppIpv4.argsList
abbrev reference := AppIpv4.reference
abbrev ref := AppIpv4.ref
abbrev result := AppIpv4.result
abbrev ControlTrace := AppIpv4.ControlTrace

def spec : Spec Args := { AppIpv4.spec with name := "lantern_app_dotted" }

theorem capacity : spec.CapacityRulesOutTooSmall := AppIpv4.capacity

theorem equal_of_ipv4 {isa : Isa} {bound : Memory → Args → Nat} {machine : Machine Args}
    (h : AppIpv4.spec.Equal isa bound machine) : spec.Equal isa bound machine := by
  intro e m a entry admitted
  obtain ⟨terminates, correct⟩ := h e m a entry admitted
  refine ⟨terminates, fun f run exec => ?_⟩
  obtain ⟨g, returned⟩ := correct f run exec
  exact ⟨⟨g.result, g.writes, g.reads, g.unchanged, g.rollback, g.noFailedEffects,
    g.calls, g.stack, g.steps, g.effects⟩, returned⟩

end Lantern.Reference.AppDotted
