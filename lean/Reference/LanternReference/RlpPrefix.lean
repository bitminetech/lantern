import LanternReference.RlpHeader

namespace Lantern.Reference.RlpPrefix

abbrev Args := RlpHeader.Args
abbrev spec := RlpHeader.spec false
abbrev ControlTrace := RlpHeader.ControlTrace
theorem capacity : spec.CapacityRulesOutTooSmall := RlpHeader.capacity false

end Lantern.Reference.RlpPrefix
