import LanternReference.NodeForkLimit

namespace Lantern.Reference.NodeMaxBlobs

abbrev Args := NodeForkLimit.Args
abbrev spec := NodeForkLimit.spec .blobs
abbrev ref := NodeForkLimit.ref .blobs
theorem capacity : spec.CapacityRulesOutTooSmall := NodeForkLimit.capacity .blobs

end Lantern.Reference.NodeMaxBlobs
