import LanternReference.NodeFindHandle

namespace Lantern.Reference.AppBufFind

abbrev Args := NodeFindHandle.Args
abbrev spec := NodeFindHandle.spec .buffer
abbrev ref := NodeFindHandle.ref
theorem capacity : spec.CapacityRulesOutTooSmall := NodeFindHandle.capacity .buffer

end Lantern.Reference.AppBufFind
