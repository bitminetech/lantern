import LanternReference.EpochReset

namespace Lantern.Reference.ProcessEth1DataReset

abbrev Args := EpochReset.Args
abbrev spec := EpochReset.spec .votes
abbrev ref := EpochReset.ref .votes
abbrev ControlTrace := EpochReset.ControlTrace .votes
theorem capacity : spec.CapacityRulesOutTooSmall := EpochReset.capacity .votes

end Lantern.Reference.ProcessEth1DataReset
