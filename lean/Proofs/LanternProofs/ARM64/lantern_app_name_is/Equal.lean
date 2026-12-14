import LanternReference.AppNameIs
import LanternProofs.ARM64.AppNameIs

namespace Lantern.ARM64.lantern_app_name_is

abbrev machine := Lantern.ARM64.AppNameIs.machine
abbrev stepBound := Lantern.ARM64.AppNameIs.stepBound

theorem equal : Lantern.Reference.AppNameIs.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppNameIs.equal

theorem publicTrace : Lantern.Reference.AppNameIs.spec.PublicTrace machine :=
  Lantern.ARM64.AppNameIs.publicTrace

theorem controlTrace : Lantern.Reference.AppNameIs.ControlTrace machine
    Lantern.ARM64.AppNameIs.controlExecution :=
  Lantern.ARM64.AppNameIs.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppNameIs.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppNameIs.nonVacuity

end Lantern.ARM64.lantern_app_name_is
