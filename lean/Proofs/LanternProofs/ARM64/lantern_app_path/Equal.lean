import LanternReference.AppPath
import LanternProofs.ARM64.AppPath

namespace Lantern.ARM64.lantern_app_path

abbrev machine := Lantern.ARM64.AppPath.machine
abbrev stepBound := Lantern.ARM64.AppPath.stepBound

theorem equal : Lantern.Reference.AppPath.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppPath.equal

theorem publicTrace : Lantern.Reference.AppPath.spec.PublicTrace machine :=
  Lantern.ARM64.AppPath.publicTrace

theorem controlTrace : Lantern.Reference.AppPath.ControlTrace machine
    Lantern.ARM64.AppPath.controlExecution :=
  Lantern.ARM64.AppPath.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppPath.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppPath.nonVacuity

end Lantern.ARM64.lantern_app_path
