import LanternReference.AppDvPut
import LanternProofs.ARM64.AppDvPut

namespace Lantern.ARM64.lantern_app_dv_put

abbrev machine := Lantern.ARM64.AppDvPut.machine
abbrev stepBound := Lantern.ARM64.AppDvPut.stepBound

theorem equal : Lantern.Reference.AppDvPut.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppDvPut.equal

theorem publicTrace : Lantern.Reference.AppDvPut.spec.PublicTrace machine :=
  Lantern.ARM64.AppDvPut.publicTrace

theorem controlTrace : Lantern.Reference.AppDvPut.ControlTrace machine
    Lantern.ARM64.AppDvPut.controlExecution :=
  Lantern.ARM64.AppDvPut.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDvPut.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppDvPut.nonVacuity

end Lantern.ARM64.lantern_app_dv_put
