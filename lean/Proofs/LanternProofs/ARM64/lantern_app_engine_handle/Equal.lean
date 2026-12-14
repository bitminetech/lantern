import LanternReference.AppEngineHandle
import LanternProofs.ARM64.AppHandle

namespace Lantern.ARM64.lantern_app_engine_handle

abbrev machine := Lantern.ARM64.AppHandle.machine
abbrev stepBound := Lantern.ARM64.AppHandle.stepBound

theorem equal : Lantern.Reference.AppEngineHandle.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppHandle.equal .engine

theorem publicTrace : Lantern.Reference.AppEngineHandle.spec.PublicTrace machine :=
  Lantern.ARM64.AppHandle.publicTrace

theorem controlTrace : Lantern.Reference.AppHandle.ControlTrace .engine machine
    Lantern.ARM64.AppHandle.controlExecution :=
  Lantern.ARM64.AppHandle.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppEngineHandle.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppHandle.nonVacuity

end Lantern.ARM64.lantern_app_engine_handle
