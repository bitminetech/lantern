import LanternReference.AppMetObs
import LanternProofs.X86_64.AppMetObs

namespace Lantern.X86_64.lantern_app_met_obs

abbrev machine := Lantern.X86_64.AppMetObs.machine
abbrev stepBound := Lantern.X86_64.AppMetObs.stepBound

theorem equal : Lantern.Reference.AppMetObs.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppMetObs.equal

theorem publicTrace : Lantern.Reference.AppMetObs.spec.PublicTrace machine :=
  Lantern.X86_64.AppMetObs.publicTrace

theorem controlTrace : Lantern.Reference.AppMetObs.ControlTrace machine
    Lantern.X86_64.AppMetObs.controlExecution :=
  Lantern.X86_64.AppMetObs.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppMetObs.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppMetObs.nonVacuity

end Lantern.X86_64.lantern_app_met_obs
