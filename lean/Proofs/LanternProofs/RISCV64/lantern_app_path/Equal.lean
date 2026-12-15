import LanternReference.AppPath
import LanternProofs.RISCV64.AppPath

noncomputable section

namespace Lantern.RISCV64.lantern_app_path

abbrev machine := Lantern.RISCV64.AppPath.machine
abbrev stepBound := Lantern.RISCV64.AppPath.stepBound

theorem equal : Lantern.Reference.AppPath.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppPath.equal

theorem publicTrace : Lantern.Reference.AppPath.spec.PublicTrace machine :=
  Lantern.RISCV64.AppPath.publicTrace

theorem controlTrace : Lantern.Reference.AppPath.ControlTrace machine
    Lantern.RISCV64.AppPath.controlExecution :=
  Lantern.RISCV64.AppPath.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppPath.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppPath.nonVacuity

end Lantern.RISCV64.lantern_app_path
