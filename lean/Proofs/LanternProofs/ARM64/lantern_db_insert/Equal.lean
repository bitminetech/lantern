import LanternReference.DbInsert
import LanternProofs.ARM64.DbInsert

namespace Lantern.ARM64.lantern_db_insert

abbrev machine := Lantern.ARM64.DbInsert.machine
abbrev stepBound := Lantern.ARM64.DbInsert.stepBound

theorem equal : Lantern.Reference.DbInsert.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.DbInsert.equal

theorem publicTrace : Lantern.Reference.DbInsert.spec.PublicTrace machine :=
  Lantern.ARM64.DbInsert.publicTrace

theorem controlTrace : Lantern.Reference.DbInsert.ControlTrace machine
    Lantern.ARM64.DbInsert.controlExecution :=
  Lantern.ARM64.DbInsert.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbInsert.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.DbInsert.nonVacuity

end Lantern.ARM64.lantern_db_insert
