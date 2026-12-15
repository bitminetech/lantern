import LanternReference.EpochReset

namespace Lantern.Reference.ProcessSlashingsReset

abbrev Args := EpochReset.Args
abbrev spec := EpochReset.spec .slashings
abbrev ref := EpochReset.ref .slashings
abbrev ControlTrace := EpochReset.ControlTrace .slashings
theorem capacity : spec.CapacityRulesOutTooSmall := EpochReset.capacity .slashings

end Lantern.Reference.ProcessSlashingsReset
