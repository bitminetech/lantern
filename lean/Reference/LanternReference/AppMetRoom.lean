import LanternReference.AppApiRoom

namespace Lantern.Reference.AppMetRoom

/-- Both shell action lists use the same three input words and byte offset.
The service selects the list and owns its flush operation. -/
abbrev Args := AppApiRoom.Args
abbrev ref := AppApiRoom.ref
abbrev code := AppApiRoom.code
def spec := { AppApiRoom.spec with name := "lantern_app_met_room" }

theorem capacity : spec.CapacityRulesOutTooSmall := AppApiRoom.capacity

end Lantern.Reference.AppMetRoom
