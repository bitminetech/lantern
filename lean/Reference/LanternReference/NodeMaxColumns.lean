import LanternReference.NodeRequestLimit

namespace Lantern.Reference.NodeMaxColumns

abbrev Args := NodeRequestLimit.Args
abbrev spec := NodeRequestLimit.spec .columns
abbrev ref := NodeRequestLimit.ref .columns
theorem capacity : spec.CapacityRulesOutTooSmall := NodeRequestLimit.capacity .columns

end Lantern.Reference.NodeMaxColumns
