import LanternReference.ActivationChurn

namespace Lantern.Reference.GetActivationChurnLimit

abbrev Args := ActivationChurn.Args
abbrev spec := ActivationChurn.spec .exit

theorem capacity : spec.CapacityRulesOutTooSmall := ActivationChurn.capacity .exit

end Lantern.Reference.GetActivationChurnLimit
