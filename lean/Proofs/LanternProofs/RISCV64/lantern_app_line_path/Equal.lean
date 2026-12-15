import LanternReference.AppLinePath
import LanternProofs.RISCV64.AppLinePath

noncomputable section

namespace Lantern.RISCV64.lantern_app_line_path

abbrev machine := Lantern.RISCV64.AppLinePath.machine
abbrev stepBound := Lantern.RISCV64.AppLinePath.stepBound

theorem equal : Lantern.Reference.AppLinePath.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppLinePath.equal

theorem publicTrace : Lantern.Reference.AppLinePath.spec.PublicTrace machine :=
  Lantern.RISCV64.AppLinePath.publicTrace

theorem controlTrace : Lantern.Reference.AppLinePath.ControlTrace machine
    Lantern.RISCV64.AppLinePath.controlExecution :=
  Lantern.RISCV64.AppLinePath.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLinePath.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppLinePath.nonVacuity

end Lantern.RISCV64.lantern_app_line_path
