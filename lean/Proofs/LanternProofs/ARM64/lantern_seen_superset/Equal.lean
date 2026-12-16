import LanternReference.SeenSuperset
import LanternProofs.ARM64.SeenSuperset

namespace Lantern.ARM64.lantern_seen_superset

abbrev machine := Lantern.ARM64.SeenSuperset.machine
abbrev stepBound := Lantern.ARM64.SeenSuperset.stepBound

theorem equal : Lantern.Reference.SeenSuperset.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SeenSuperset.equal

theorem publicTrace : Lantern.Reference.SeenSuperset.spec.PublicTrace machine :=
  Lantern.ARM64.SeenSuperset.publicTrace

theorem controlTrace : Lantern.Reference.SeenSuperset.ControlTrace machine
    Lantern.ARM64.SeenSuperset.controlExecution :=
  Lantern.ARM64.SeenSuperset.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenSuperset.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SeenSuperset.nonVacuity

end Lantern.ARM64.lantern_seen_superset
