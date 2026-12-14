import LanternReference.AppConnectionSlot

namespace Lantern.Reference.AppMetSlot

abbrev Args := AppConnectionSlot.Args
abbrev spec := AppConnectionSlot.spec .met
abbrev ref := AppConnectionSlot.ref
theorem capacity : spec.CapacityRulesOutTooSmall := AppConnectionSlot.capacity .met

end Lantern.Reference.AppMetSlot
