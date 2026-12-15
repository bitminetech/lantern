import LanternReference.AppArgPath
import LanternProofs.X86_64.AppArgPath

namespace Lantern.X86_64.lantern_app_arg_path

abbrev machine := Lantern.X86_64.AppArgPath.machine
abbrev stepBound := Lantern.X86_64.AppArgPath.stepBound

theorem equal : Lantern.Reference.AppArgPath.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppArgPath.equal

theorem publicTrace : Lantern.Reference.AppArgPath.spec.PublicTrace machine :=
  Lantern.X86_64.AppArgPath.publicTrace

theorem controlTrace : Lantern.Reference.AppArgPath.ControlTrace machine
    Lantern.X86_64.AppArgPath.controlExecution :=
  Lantern.X86_64.AppArgPath.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppArgPath.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppArgPath.nonVacuity

end Lantern.X86_64.lantern_app_arg_path
