import LanternReference.NodeFindHandle

namespace Lantern.Reference.NodeFindStream

abbrev Args := NodeFindHandle.Args
abbrev spec := NodeFindHandle.spec .stream
abbrev ref := NodeFindHandle.ref
theorem capacity : spec.CapacityRulesOutTooSmall := NodeFindHandle.capacity .stream

end Lantern.Reference.NodeFindStream
