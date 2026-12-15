import LanternReference.AppIpv4
import LanternProofs.X86_64.AppIpv4

namespace Lantern.X86_64.lantern_app_ipv4

abbrev machine := Lantern.X86_64.AppIpv4.machine
abbrev stepBound := Lantern.X86_64.AppIpv4.stepBound

theorem equal : Lantern.Reference.AppIpv4.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppIpv4.equal

theorem publicTrace : Lantern.Reference.AppIpv4.spec.PublicTrace machine :=
  Lantern.X86_64.AppIpv4.publicTrace

theorem controlTrace : Lantern.Reference.AppIpv4.ControlTrace machine
    Lantern.X86_64.AppIpv4.controlExecution :=
  Lantern.X86_64.AppIpv4.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppIpv4.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppIpv4.nonVacuity

end Lantern.X86_64.lantern_app_ipv4
