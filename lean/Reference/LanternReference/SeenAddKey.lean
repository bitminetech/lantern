import LanternReference.SeenProbe

namespace Lantern.Reference.SeenAddKey

abbrev Args := SeenProbe.Args
abbrev ControlTrace := SeenProbe.ControlTrace .add
abbrev ref := SeenProbe.insert
abbrev spec := SeenProbe.spec .add
theorem capacity : spec.CapacityRulesOutTooSmall := SeenProbe.capacity _

end Lantern.Reference.SeenAddKey
