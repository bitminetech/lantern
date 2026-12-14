import LanternReference.DbInsert
import LanternProofs.X86_64.DbInsert

namespace Lantern.X86_64.lantern_db_insert

abbrev machine := Lantern.X86_64.DbInsert.machine
abbrev stepBound := Lantern.X86_64.DbInsert.stepBound

theorem equal : Lantern.Reference.DbInsert.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.DbInsert.equal

theorem publicTrace : Lantern.Reference.DbInsert.spec.PublicTrace machine :=
  Lantern.X86_64.DbInsert.publicTrace

theorem controlTrace : Lantern.Reference.DbInsert.ControlTrace machine
    Lantern.X86_64.DbInsert.controlExecution :=
  Lantern.X86_64.DbInsert.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbInsert.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.DbInsert.nonVacuity

end Lantern.X86_64.lantern_db_insert
