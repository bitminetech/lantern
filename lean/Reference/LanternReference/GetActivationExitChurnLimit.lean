import LanternReference.ActivationChurn

namespace Lantern.Reference.GetActivationExitChurnLimit

abbrev Args := ActivationChurn.Args
abbrev spec := ActivationChurn.spec .balance

theorem capacity : spec.CapacityRulesOutTooSmall := ActivationChurn.capacity .balance

end Lantern.Reference.GetActivationExitChurnLimit
