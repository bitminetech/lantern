import LanternReference.DbWord
import LanternProofs.RISCV64.DbWord

noncomputable section

namespace Lantern.RISCV64.lantern_db_word

abbrev machine := Lantern.RISCV64.DbWord.machine
abbrev stepBound := Lantern.RISCV64.DbWord.stepBound

theorem equal : Lantern.Reference.DbWord.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.DbWord.equal

theorem publicTrace : Lantern.Reference.DbWord.spec.PublicTrace machine :=
  Lantern.RISCV64.DbWord.publicTrace

theorem controlTrace : Lantern.Reference.DbWord.ControlTrace machine
    Lantern.RISCV64.DbWord.controlExecution :=
  Lantern.RISCV64.DbWord.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbWord.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.DbWord.nonVacuity

end Lantern.RISCV64.lantern_db_word
