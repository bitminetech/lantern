import LanternReference.AppMetObs
import LanternProofs.ARM64.AppMetObs

namespace Lantern.ARM64.lantern_app_met_obs

abbrev machine := Lantern.ARM64.AppMetObs.machine
abbrev stepBound := Lantern.ARM64.AppMetObs.stepBound

theorem equal : Lantern.Reference.AppMetObs.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppMetObs.equal

theorem publicTrace : Lantern.Reference.AppMetObs.spec.PublicTrace machine :=
  Lantern.ARM64.AppMetObs.publicTrace

theorem controlTrace : Lantern.Reference.AppMetObs.ControlTrace machine
    Lantern.ARM64.AppMetObs.controlExecution :=
  Lantern.ARM64.AppMetObs.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppMetObs.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppMetObs.nonVacuity

end Lantern.ARM64.lantern_app_met_obs
