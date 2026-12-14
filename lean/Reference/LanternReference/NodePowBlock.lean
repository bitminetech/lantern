import LanternReference.RootLookup

namespace Lantern.Reference.NodePowBlock

abbrev Args := RootLookup.Args
abbrev spec := RootLookup.spec .pow
abbrev ref := RootLookup.ref
theorem capacity : spec.CapacityRulesOutTooSmall := RootLookup.capacity .pow

end Lantern.Reference.NodePowBlock
