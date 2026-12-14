import LanternReference.NodeRequestLimit

namespace Lantern.Reference.NodeMaxPayloads

abbrev Args := NodeRequestLimit.Args
abbrev spec := NodeRequestLimit.spec .payloads
abbrev ref := NodeRequestLimit.ref .payloads
theorem capacity : spec.CapacityRulesOutTooSmall := NodeRequestLimit.capacity .payloads

end Lantern.Reference.NodeMaxPayloads
