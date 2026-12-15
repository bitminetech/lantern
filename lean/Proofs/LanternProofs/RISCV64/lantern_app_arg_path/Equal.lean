import LanternReference.AppArgPath
import LanternProofs.RISCV64.AppArgPath

noncomputable section

namespace Lantern.RISCV64.lantern_app_arg_path

abbrev machine := Lantern.RISCV64.AppArgPath.machine
abbrev stepBound := Lantern.RISCV64.AppArgPath.stepBound

theorem equal : Lantern.Reference.AppArgPath.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppArgPath.equal

theorem publicTrace : Lantern.Reference.AppArgPath.spec.PublicTrace machine :=
  Lantern.RISCV64.AppArgPath.publicTrace

theorem controlTrace : Lantern.Reference.AppArgPath.ControlTrace machine
    Lantern.RISCV64.AppArgPath.controlExecution :=
  Lantern.RISCV64.AppArgPath.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppArgPath.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppArgPath.nonVacuity

end Lantern.RISCV64.lantern_app_arg_path
