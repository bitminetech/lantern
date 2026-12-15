import LanternReference.RlpHeader

namespace Lantern.Reference.RlpHead

abbrev Args := RlpHeader.Args
abbrev spec := RlpHeader.spec true
abbrev ControlTrace := RlpHeader.ControlTrace
theorem capacity : spec.CapacityRulesOutTooSmall := RlpHeader.capacity true

end Lantern.Reference.RlpHead
