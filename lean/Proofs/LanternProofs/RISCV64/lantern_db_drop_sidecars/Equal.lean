import LanternReference.DbDropSidecars
import LanternProofs.RISCV64.DbDropSidecars

noncomputable section

namespace Lantern.RISCV64.lantern_db_drop_sidecars

abbrev machine := Lantern.RISCV64.DbDropSidecars.machine
abbrev stepBound := Lantern.RISCV64.DbDropSidecars.stepBound

theorem equal : Lantern.Reference.DbDropSidecars.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.DbDropSidecars.equal

theorem publicTrace : Lantern.Reference.DbDropSidecars.spec.PublicTrace machine :=
  Lantern.RISCV64.DbDropSidecars.publicTrace

theorem controlTrace : Lantern.Reference.DbDropSidecars.ControlTrace machine
    Lantern.RISCV64.DbDropSidecars.controlExecution :=
  Lantern.RISCV64.DbDropSidecars.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbDropSidecars.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.DbDropSidecars.nonVacuity

end Lantern.RISCV64.lantern_db_drop_sidecars
