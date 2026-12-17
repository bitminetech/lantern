import LanternReference.AppMetClose

namespace Lantern.Reference.AppApiClose

/-- Both services use the same CLOSE record and slot mode. The caller
checks the service-specific generation and reserves the action. -/
abbrev Args := AppMetClose.Args
abbrev ref := AppMetClose.ref
def spec := { AppMetClose.spec with name := "lantern_app_api_close" }

theorem capacity : spec.CapacityRulesOutTooSmall := AppMetClose.capacity

end Lantern.Reference.AppApiClose
