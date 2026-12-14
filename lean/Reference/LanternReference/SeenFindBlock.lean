import LanternReference.RootLookup

namespace Lantern.Reference.SeenFindBlock

abbrev Args := RootLookup.Args
abbrev spec := RootLookup.spec .seen
abbrev ref := RootLookup.ref
theorem capacity : spec.CapacityRulesOutTooSmall := RootLookup.capacity .seen

end Lantern.Reference.SeenFindBlock
