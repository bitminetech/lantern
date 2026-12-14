import LanternReference.AppSpace
import LanternProofs.RISCV64.AppSpace

noncomputable section

namespace Lantern.RISCV64.lantern_app_space

abbrev machine := Lantern.RISCV64.AppSpace.machine
abbrev stepBound := Lantern.RISCV64.AppSpace.stepBound

theorem equal : Lantern.Reference.AppSpace.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppSpace.equal

theorem publicTrace : Lantern.Reference.AppSpace.spec.PublicTrace machine :=
  Lantern.RISCV64.AppSpace.publicTrace

theorem controlTrace : Lantern.Reference.AppSpace.ControlTrace machine
    Lantern.RISCV64.AppSpace.controlExecution :=
  Lantern.RISCV64.AppSpace.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppSpace.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppSpace.nonVacuity

end Lantern.RISCV64.lantern_app_space
