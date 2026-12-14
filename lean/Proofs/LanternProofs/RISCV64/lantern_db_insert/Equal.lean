import LanternReference.DbInsert
import LanternProofs.RISCV64.DbInsert

noncomputable section

namespace Lantern.RISCV64.lantern_db_insert

abbrev machine := Lantern.RISCV64.DbInsert.machine
abbrev stepBound := Lantern.RISCV64.DbInsert.stepBound

theorem equal : Lantern.Reference.DbInsert.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.DbInsert.equal

theorem publicTrace : Lantern.Reference.DbInsert.spec.PublicTrace machine :=
  Lantern.RISCV64.DbInsert.publicTrace

theorem controlTrace : Lantern.Reference.DbInsert.ControlTrace machine
    Lantern.RISCV64.DbInsert.controlExecution :=
  Lantern.RISCV64.DbInsert.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbInsert.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.DbInsert.nonVacuity

end Lantern.RISCV64.lantern_db_insert
