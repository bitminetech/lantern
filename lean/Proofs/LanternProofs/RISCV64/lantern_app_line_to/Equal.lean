import LanternReference.AppLineTo
import LanternProofs.RISCV64.AppLineTo

noncomputable section

namespace Lantern.RISCV64.lantern_app_line_to

abbrev machine := Lantern.RISCV64.AppLineTo.machine
abbrev stepBound := Lantern.RISCV64.AppLineTo.stepBound

theorem equal : Lantern.Reference.AppLineTo.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppLineTo.equal

theorem publicTrace : Lantern.Reference.AppLineTo.spec.PublicTrace machine :=
  Lantern.RISCV64.AppLineTo.publicTrace

theorem controlTrace : Lantern.Reference.AppLineTo.ControlTrace machine
    Lantern.RISCV64.AppLineTo.controlExecution :=
  Lantern.RISCV64.AppLineTo.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineTo.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppLineTo.nonVacuity

end Lantern.RISCV64.lantern_app_line_to
