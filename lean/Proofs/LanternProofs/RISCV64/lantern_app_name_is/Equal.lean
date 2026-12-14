import LanternReference.AppNameIs
import LanternProofs.RISCV64.AppNameIs

noncomputable section

namespace Lantern.RISCV64.lantern_app_name_is

abbrev machine := Lantern.RISCV64.AppNameIs.machine
abbrev stepBound := Lantern.RISCV64.AppNameIs.stepBound

theorem equal : Lantern.Reference.AppNameIs.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppNameIs.equal

theorem publicTrace : Lantern.Reference.AppNameIs.spec.PublicTrace machine :=
  Lantern.RISCV64.AppNameIs.publicTrace

theorem controlTrace : Lantern.Reference.AppNameIs.ControlTrace machine
    Lantern.RISCV64.AppNameIs.controlExecution :=
  Lantern.RISCV64.AppNameIs.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppNameIs.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppNameIs.nonVacuity

end Lantern.RISCV64.lantern_app_name_is
