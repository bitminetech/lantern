import LanternReference.AppConnectionSlot

namespace Lantern.Reference.AppApiSlot

abbrev Args := AppConnectionSlot.Args
abbrev spec := AppConnectionSlot.spec .api
abbrev ref := AppConnectionSlot.ref
theorem capacity : spec.CapacityRulesOutTooSmall := AppConnectionSlot.capacity .api

end Lantern.Reference.AppApiSlot
