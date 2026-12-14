import LanternReference.NodeForkLimit

namespace Lantern.Reference.NodeMaxBlocks

abbrev Args := NodeForkLimit.Args
abbrev spec := NodeForkLimit.spec .blocks
abbrev ref := NodeForkLimit.ref .blocks
theorem capacity : spec.CapacityRulesOutTooSmall := NodeForkLimit.capacity .blocks

end Lantern.Reference.NodeMaxBlocks
