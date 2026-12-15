import LanternReference.AppIpv4
import LanternProofs.ARM64.AppIpv4

namespace Lantern.ARM64.lantern_app_ipv4

abbrev machine := Lantern.ARM64.AppIpv4.machine
abbrev stepBound := Lantern.ARM64.AppIpv4.stepBound

theorem equal : Lantern.Reference.AppIpv4.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppIpv4.equal

theorem publicTrace : Lantern.Reference.AppIpv4.spec.PublicTrace machine :=
  Lantern.ARM64.AppIpv4.publicTrace

theorem controlTrace : Lantern.Reference.AppIpv4.ControlTrace machine
    Lantern.ARM64.AppIpv4.controlExecution :=
  Lantern.ARM64.AppIpv4.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppIpv4.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppIpv4.nonVacuity

end Lantern.ARM64.lantern_app_ipv4
