import LanternReference.NodeFindHandle

namespace Lantern.Reference.NodeFindPeer

abbrev Args := NodeFindHandle.Args
abbrev spec := NodeFindHandle.spec .peer
abbrev ref := NodeFindHandle.ref
theorem capacity : spec.CapacityRulesOutTooSmall := NodeFindHandle.capacity .peer

end Lantern.Reference.NodeFindPeer
