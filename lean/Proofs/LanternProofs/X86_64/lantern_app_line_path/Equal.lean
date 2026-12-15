import LanternReference.AppLinePath
import LanternProofs.X86_64.AppLinePath

namespace Lantern.X86_64.lantern_app_line_path

abbrev machine := Lantern.X86_64.AppLinePath.machine
abbrev stepBound := Lantern.X86_64.AppLinePath.stepBound

theorem equal : Lantern.Reference.AppLinePath.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppLinePath.equal

theorem publicTrace : Lantern.Reference.AppLinePath.spec.PublicTrace machine :=
  Lantern.X86_64.AppLinePath.publicTrace

theorem controlTrace : Lantern.Reference.AppLinePath.ControlTrace machine
    Lantern.X86_64.AppLinePath.controlExecution :=
  Lantern.X86_64.AppLinePath.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLinePath.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppLinePath.nonVacuity

end Lantern.X86_64.lantern_app_line_path
