import LanternReference.AppPath
import LanternProofs.X86_64.AppPath

namespace Lantern.X86_64.lantern_app_path

abbrev machine := Lantern.X86_64.AppPath.machine
abbrev stepBound := Lantern.X86_64.AppPath.stepBound

theorem equal : Lantern.Reference.AppPath.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppPath.equal

theorem publicTrace : Lantern.Reference.AppPath.spec.PublicTrace machine :=
  Lantern.X86_64.AppPath.publicTrace

theorem controlTrace : Lantern.Reference.AppPath.ControlTrace machine
    Lantern.X86_64.AppPath.controlExecution :=
  Lantern.X86_64.AppPath.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppPath.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppPath.nonVacuity

end Lantern.X86_64.lantern_app_path
