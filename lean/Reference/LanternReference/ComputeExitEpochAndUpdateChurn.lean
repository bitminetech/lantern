import LanternReference.ChurnUpdate

namespace Lantern.Reference.ComputeExitEpochAndUpdateChurn

abbrev Args := ChurnUpdate.Args
abbrev spec := ChurnUpdate.spec .exit

theorem capacity : spec.CapacityRulesOutTooSmall := ChurnUpdate.capacity .exit

end Lantern.Reference.ComputeExitEpochAndUpdateChurn
