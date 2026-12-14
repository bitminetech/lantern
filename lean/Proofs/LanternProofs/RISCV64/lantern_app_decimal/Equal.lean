import LanternReference.AppDecimal
import LanternProofs.RISCV64.AppDecimal

noncomputable section

namespace Lantern.RISCV64.lantern_app_decimal

abbrev machine := Lantern.RISCV64.AppDecimal.machine
abbrev stepBound := Lantern.RISCV64.AppDecimal.stepBound

theorem equal : Lantern.Reference.AppDecimal.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppDecimal.equal

theorem publicTrace : Lantern.Reference.AppDecimal.spec.PublicTrace machine :=
  Lantern.RISCV64.AppDecimal.publicTrace

theorem controlTrace : Lantern.Reference.AppDecimal.ControlTrace machine
    Lantern.RISCV64.AppDecimal.controlExecution :=
  Lantern.RISCV64.AppDecimal.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDecimal.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppDecimal.nonVacuity

end Lantern.RISCV64.lantern_app_decimal
