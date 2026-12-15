import LanternReference.AppDvPut
import LanternProofs.RISCV64.AppDvPut

noncomputable section

namespace Lantern.RISCV64.lantern_app_dv_put

abbrev machine := Lantern.RISCV64.AppDvPut.machine
abbrev stepBound := Lantern.RISCV64.AppDvPut.stepBound

theorem equal : Lantern.Reference.AppDvPut.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppDvPut.equal

theorem publicTrace : Lantern.Reference.AppDvPut.spec.PublicTrace machine :=
  Lantern.RISCV64.AppDvPut.publicTrace

theorem controlTrace : Lantern.Reference.AppDvPut.ControlTrace machine
    Lantern.RISCV64.AppDvPut.controlExecution :=
  Lantern.RISCV64.AppDvPut.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDvPut.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppDvPut.nonVacuity

end Lantern.RISCV64.lantern_app_dv_put
