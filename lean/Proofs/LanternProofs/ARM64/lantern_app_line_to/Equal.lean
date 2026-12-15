import LanternReference.AppLineTo
import LanternProofs.ARM64.AppLineTo

namespace Lantern.ARM64.lantern_app_line_to

abbrev machine := Lantern.ARM64.AppLineTo.machine
abbrev stepBound := Lantern.ARM64.AppLineTo.stepBound

theorem equal : Lantern.Reference.AppLineTo.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppLineTo.equal

theorem publicTrace : Lantern.Reference.AppLineTo.spec.PublicTrace machine :=
  Lantern.ARM64.AppLineTo.publicTrace

theorem controlTrace : Lantern.Reference.AppLineTo.ControlTrace machine
    Lantern.ARM64.AppLineTo.controlExecution :=
  Lantern.ARM64.AppLineTo.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineTo.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppLineTo.nonVacuity

end Lantern.ARM64.lantern_app_line_to
