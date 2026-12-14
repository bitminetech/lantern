import LanternReference.AppHandle

namespace Lantern.Reference.AppEngineHandle

abbrev Args := AppHandle.Args
abbrev spec := AppHandle.spec .engine
abbrev ref := AppHandle.ref
theorem capacity : spec.CapacityRulesOutTooSmall := AppHandle.capacity .engine

end Lantern.Reference.AppEngineHandle
