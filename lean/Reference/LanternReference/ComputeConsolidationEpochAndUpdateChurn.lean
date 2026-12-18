import LanternReference.ChurnUpdate

namespace Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn

abbrev Args := ChurnUpdate.Args
abbrev spec := ChurnUpdate.spec .consolidation

theorem capacity : spec.CapacityRulesOutTooSmall := ChurnUpdate.capacity .consolidation

end Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn
