import LanternReference.AppLineText
import LanternProofs.RISCV64.AppLineText

noncomputable section

namespace Lantern.RISCV64.lantern_app_line_text

abbrev machine := Lantern.RISCV64.AppLineText.machine
abbrev stepBound := Lantern.RISCV64.AppLineText.stepBound

theorem equal : Lantern.Reference.AppLineText.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppLineText.equal

theorem publicTrace : Lantern.Reference.AppLineText.spec.PublicTrace machine :=
  Lantern.RISCV64.AppLineText.publicTrace

theorem controlTrace : Lantern.Reference.AppLineText.ControlTrace machine
    Lantern.RISCV64.AppLineText.controlExecution :=
  Lantern.RISCV64.AppLineText.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineText.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppLineText.nonVacuity

end Lantern.RISCV64.lantern_app_line_text
