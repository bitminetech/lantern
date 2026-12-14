import LanternReference.NodeSegmentEnd

namespace Lantern.Reference.NodeSegEnd

abbrev Args := NodeSegmentEnd.Args
abbrev spec := NodeSegmentEnd.spec .blocks
abbrev ref := NodeSegmentEnd.ref
theorem capacity : spec.CapacityRulesOutTooSmall := NodeSegmentEnd.capacity .blocks

end Lantern.Reference.NodeSegEnd
