import LanternReference.AppDvPut
import LanternProofs.X86_64.AppDvPut

namespace Lantern.X86_64.lantern_app_dv_put

abbrev machine := Lantern.X86_64.AppDvPut.machine
abbrev stepBound := Lantern.X86_64.AppDvPut.stepBound

theorem equal : Lantern.Reference.AppDvPut.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppDvPut.equal

theorem publicTrace : Lantern.Reference.AppDvPut.spec.PublicTrace machine :=
  Lantern.X86_64.AppDvPut.publicTrace

theorem controlTrace : Lantern.Reference.AppDvPut.ControlTrace machine
    Lantern.X86_64.AppDvPut.controlExecution :=
  Lantern.X86_64.AppDvPut.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDvPut.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppDvPut.nonVacuity

end Lantern.X86_64.lantern_app_dv_put
