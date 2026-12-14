import LanternReference.NodeFindHandle

namespace Lantern.Reference.NodeFindMessage

abbrev Args := NodeFindHandle.Args
abbrev spec := NodeFindHandle.spec .message
abbrev ref := NodeFindHandle.ref
theorem capacity : spec.CapacityRulesOutTooSmall := NodeFindHandle.capacity .message

end Lantern.Reference.NodeFindMessage
