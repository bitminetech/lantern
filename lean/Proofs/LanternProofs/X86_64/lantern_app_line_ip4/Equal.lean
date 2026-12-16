import LanternReference.AppLineIp4
import LanternProofs.X86_64.AppLineIp4.Equal

namespace Lantern.X86_64.lantern_app_line_ip4

abbrev machine := Lantern.X86_64.AppLineIp4.machine
abbrev stepBound := Lantern.X86_64.AppLineIp4.stepBound

theorem equal : Lantern.Reference.AppLineIp4.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppLineIp4.equal

theorem publicTrace : Lantern.Reference.AppLineIp4.spec.PublicTrace machine :=
  Lantern.X86_64.AppLineIp4.publicTrace

theorem controlTrace : Lantern.Reference.AppLineIp4.ControlTrace machine
    Lantern.X86_64.AppLineIp4.controlExecution :=
  Lantern.X86_64.AppLineIp4.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineIp4.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppLineIp4.nonVacuity

end Lantern.X86_64.lantern_app_line_ip4
