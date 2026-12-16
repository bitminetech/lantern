import LanternReference.AppLineIp4
import LanternProofs.ARM64.AppLineIp4.Equal

namespace Lantern.ARM64.lantern_app_line_ip4

abbrev machine := Lantern.ARM64.AppLineIp4.machine
abbrev stepBound := Lantern.ARM64.AppLineIp4.stepBound

theorem equal : Lantern.Reference.AppLineIp4.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppLineIp4.equal

theorem publicTrace : Lantern.Reference.AppLineIp4.spec.PublicTrace machine :=
  Lantern.ARM64.AppLineIp4.publicTrace

theorem controlTrace : Lantern.Reference.AppLineIp4.ControlTrace machine
    Lantern.ARM64.AppLineIp4.controlExecution :=
  Lantern.ARM64.AppLineIp4.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineIp4.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppLineIp4.nonVacuity

end Lantern.ARM64.lantern_app_line_ip4
