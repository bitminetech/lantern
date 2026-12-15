import LanternReference.AppLinePath
import LanternProofs.ARM64.AppLinePath

namespace Lantern.ARM64.lantern_app_line_path

abbrev machine := Lantern.ARM64.AppLinePath.machine
abbrev stepBound := Lantern.ARM64.AppLinePath.stepBound

theorem equal : Lantern.Reference.AppLinePath.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppLinePath.equal

theorem publicTrace : Lantern.Reference.AppLinePath.spec.PublicTrace machine :=
  Lantern.ARM64.AppLinePath.publicTrace

theorem controlTrace : Lantern.Reference.AppLinePath.ControlTrace machine
    Lantern.ARM64.AppLinePath.controlExecution :=
  Lantern.ARM64.AppLinePath.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLinePath.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppLinePath.nonVacuity

end Lantern.ARM64.lantern_app_line_path
