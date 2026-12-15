import LanternReference.DbFind
import LanternProofs.ARM64.DbFind

namespace Lantern.ARM64.lantern_db_find

abbrev machine := Lantern.ARM64.DbFind.machine
abbrev stepBound := Lantern.ARM64.DbFind.stepBound

theorem equal : Lantern.Reference.DbFind.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.DbFind.equal

theorem publicTrace : Lantern.Reference.DbFind.spec.PublicTrace machine :=
  Lantern.ARM64.DbFind.publicTrace

theorem controlTrace : Lantern.Reference.DbFind.ControlTrace machine
    Lantern.ARM64.DbFind.controlExecution :=
  Lantern.ARM64.DbFind.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.DbFind.nonVacuity

end Lantern.ARM64.lantern_db_find
