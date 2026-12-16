import LanternReference.SeenProbe

namespace Lantern.Reference.SeenFindKey

abbrev Args := SeenProbe.Args
abbrev ControlTrace := SeenProbe.ControlTrace .find
abbrev ref := SeenProbe.lookup
abbrev spec := SeenProbe.spec .find
theorem capacity : spec.CapacityRulesOutTooSmall := SeenProbe.capacity _

end Lantern.Reference.SeenFindKey
