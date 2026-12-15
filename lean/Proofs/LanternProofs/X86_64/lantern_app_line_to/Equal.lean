import LanternReference.AppLineTo
import LanternProofs.X86_64.AppLineTo

namespace Lantern.X86_64.lantern_app_line_to

abbrev machine := Lantern.X86_64.AppLineTo.machine
abbrev stepBound := Lantern.X86_64.AppLineTo.stepBound

theorem equal : Lantern.Reference.AppLineTo.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppLineTo.equal

theorem publicTrace : Lantern.Reference.AppLineTo.spec.PublicTrace machine :=
  Lantern.X86_64.AppLineTo.publicTrace

theorem controlTrace : Lantern.Reference.AppLineTo.ControlTrace machine
    Lantern.X86_64.AppLineTo.controlExecution :=
  Lantern.X86_64.AppLineTo.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineTo.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppLineTo.nonVacuity

end Lantern.X86_64.lantern_app_line_to
