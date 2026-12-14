import LanternReference.AppNameIs
import LanternProofs.X86_64.AppNameIs

namespace Lantern.X86_64.lantern_app_name_is

abbrev machine := Lantern.X86_64.AppNameIs.machine
abbrev stepBound := Lantern.X86_64.AppNameIs.stepBound

theorem equal : Lantern.Reference.AppNameIs.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppNameIs.equal

theorem publicTrace : Lantern.Reference.AppNameIs.spec.PublicTrace machine :=
  Lantern.X86_64.AppNameIs.publicTrace

theorem controlTrace : Lantern.Reference.AppNameIs.ControlTrace machine
    Lantern.X86_64.AppNameIs.controlExecution :=
  Lantern.X86_64.AppNameIs.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppNameIs.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppNameIs.nonVacuity

end Lantern.X86_64.lantern_app_name_is
