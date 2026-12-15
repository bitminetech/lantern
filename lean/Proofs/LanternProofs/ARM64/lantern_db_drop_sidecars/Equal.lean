import LanternReference.DbDropSidecars
import LanternProofs.ARM64.DbDropSidecars

namespace Lantern.ARM64.lantern_db_drop_sidecars

abbrev machine := Lantern.ARM64.DbDropSidecars.machine
abbrev stepBound := Lantern.ARM64.DbDropSidecars.stepBound

theorem equal : Lantern.Reference.DbDropSidecars.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.DbDropSidecars.equal

theorem publicTrace : Lantern.Reference.DbDropSidecars.spec.PublicTrace machine :=
  Lantern.ARM64.DbDropSidecars.publicTrace

theorem controlTrace : Lantern.Reference.DbDropSidecars.ControlTrace machine
    Lantern.ARM64.DbDropSidecars.controlExecution :=
  Lantern.ARM64.DbDropSidecars.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbDropSidecars.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.DbDropSidecars.nonVacuity

end Lantern.ARM64.lantern_db_drop_sidecars
