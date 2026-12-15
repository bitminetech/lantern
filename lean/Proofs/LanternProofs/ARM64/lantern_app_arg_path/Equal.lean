import LanternReference.AppArgPath
import LanternProofs.ARM64.AppArgPath

namespace Lantern.ARM64.lantern_app_arg_path

abbrev machine := Lantern.ARM64.AppArgPath.machine
abbrev stepBound := Lantern.ARM64.AppArgPath.stepBound

theorem equal : Lantern.Reference.AppArgPath.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppArgPath.equal

theorem publicTrace : Lantern.Reference.AppArgPath.spec.PublicTrace machine :=
  Lantern.ARM64.AppArgPath.publicTrace

theorem controlTrace : Lantern.Reference.AppArgPath.ControlTrace machine
    Lantern.ARM64.AppArgPath.controlExecution :=
  Lantern.ARM64.AppArgPath.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppArgPath.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppArgPath.nonVacuity

end Lantern.ARM64.lantern_app_arg_path
