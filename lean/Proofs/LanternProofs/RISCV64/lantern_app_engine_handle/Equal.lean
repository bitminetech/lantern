import LanternReference.AppEngineHandle
import LanternProofs.RISCV64.AppHandle

noncomputable section

namespace Lantern.RISCV64.lantern_app_engine_handle

abbrev machine := Lantern.RISCV64.AppHandle.machine
abbrev stepBound := Lantern.RISCV64.AppHandle.stepBound

theorem equal : Lantern.Reference.AppEngineHandle.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppHandle.equal .engine

theorem publicTrace : Lantern.Reference.AppEngineHandle.spec.PublicTrace machine :=
  Lantern.RISCV64.AppHandle.publicTrace

theorem controlTrace : Lantern.Reference.AppHandle.ControlTrace .engine machine
    Lantern.RISCV64.AppHandle.controlExecution :=
  Lantern.RISCV64.AppHandle.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppEngineHandle.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppHandle.nonVacuity

end Lantern.RISCV64.lantern_app_engine_handle
