import LanternReference.DbFind
import LanternProofs.RISCV64.DbFind

noncomputable section

namespace Lantern.RISCV64.lantern_db_find

abbrev machine := Lantern.RISCV64.DbFind.machine
abbrev stepBound := Lantern.RISCV64.DbFind.stepBound

theorem equal : Lantern.Reference.DbFind.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.DbFind.equal

theorem publicTrace : Lantern.Reference.DbFind.spec.PublicTrace machine :=
  Lantern.RISCV64.DbFind.publicTrace

theorem controlTrace : Lantern.Reference.DbFind.ControlTrace machine
    Lantern.RISCV64.DbFind.controlExecution :=
  Lantern.RISCV64.DbFind.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.DbFind.nonVacuity

end Lantern.RISCV64.lantern_db_find
