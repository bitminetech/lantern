import LanternReference.DbDiffer
import LanternProofs.RISCV64.DbDiffer.Equal

noncomputable section

namespace Lantern.RISCV64.lantern_db_differ

abbrev machine := Lantern.RISCV64.DbDiffer.machine
abbrev stepBound := Lantern.RISCV64.DbDiffer.stepBound

theorem equal : Lantern.Reference.DbDiffer.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.DbDiffer.equal

theorem publicTrace : Lantern.Reference.DbDiffer.spec.PublicTrace machine :=
  Lantern.RISCV64.DbDiffer.publicTrace

theorem controlTrace : Lantern.Reference.DbDiffer.ControlTrace machine
    Lantern.RISCV64.DbDiffer.controlExecution :=
  Lantern.RISCV64.DbDiffer.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbDiffer.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.DbDiffer.nonVacuity

end Lantern.RISCV64.lantern_db_differ
