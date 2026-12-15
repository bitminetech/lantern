import LanternReference.AppPath

namespace Lantern.Reference.AppDbFile

/-- The caller selects the data directory. The same path layout and join
operation apply to both directory arguments. -/
abbrev Args := AppPath.Args
abbrev ControlTrace := AppPath.ControlTrace
def spec : Lantern.Contract.Spec Args := { AppPath.spec with name := "lantern_app_db_file" }

theorem capacity : spec.CapacityRulesOutTooSmall := AppPath.capacity

end Lantern.Reference.AppDbFile
