import LanternReference.AppHandle

namespace Lantern.Reference.AppBuilderHandle

abbrev Args := AppHandle.Args
abbrev spec := AppHandle.spec .builder
abbrev ref := AppHandle.ref
theorem capacity : spec.CapacityRulesOutTooSmall := AppHandle.capacity .builder

end Lantern.Reference.AppBuilderHandle
