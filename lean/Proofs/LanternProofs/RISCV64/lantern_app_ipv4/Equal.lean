import LanternReference.AppIpv4
import LanternProofs.RISCV64.AppIpv4

noncomputable section

namespace Lantern.RISCV64.lantern_app_ipv4

abbrev machine := Lantern.RISCV64.AppIpv4.machine
abbrev stepBound := Lantern.RISCV64.AppIpv4.stepBound

theorem equal : Lantern.Reference.AppIpv4.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppIpv4.equal

theorem publicTrace : Lantern.Reference.AppIpv4.spec.PublicTrace machine :=
  Lantern.RISCV64.AppIpv4.publicTrace

theorem controlTrace : Lantern.Reference.AppIpv4.ControlTrace machine
    Lantern.RISCV64.AppIpv4.controlExecution :=
  Lantern.RISCV64.AppIpv4.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppIpv4.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppIpv4.nonVacuity

end Lantern.RISCV64.lantern_app_ipv4
