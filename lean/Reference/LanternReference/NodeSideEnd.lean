import LanternReference.NodeSegmentEnd

namespace Lantern.Reference.NodeSideEnd

abbrev Args := NodeSegmentEnd.Args
abbrev spec := NodeSegmentEnd.spec .sidecars
abbrev ref := NodeSegmentEnd.ref
theorem capacity : spec.CapacityRulesOutTooSmall := NodeSegmentEnd.capacity .sidecars

end Lantern.Reference.NodeSideEnd
