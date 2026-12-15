import LanternReference.AppDigits
import LanternProofs.RISCV64.AppDigits

noncomputable section

namespace Lantern.RISCV64.lantern_app_digits

abbrev machine := Lantern.RISCV64.AppDigits.machine
abbrev stepBound := Lantern.RISCV64.AppDigits.stepBound

theorem equal : Lantern.Reference.AppDigits.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppDigits.equal

theorem publicTrace : Lantern.Reference.AppDigits.spec.PublicTrace machine :=
  Lantern.RISCV64.AppDigits.publicTrace

theorem controlTrace : Lantern.Reference.AppDigits.ControlTrace machine
    Lantern.RISCV64.AppDigits.controlExecution :=
  Lantern.RISCV64.AppDigits.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDigits.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppDigits.nonVacuity

end Lantern.RISCV64.lantern_app_digits
