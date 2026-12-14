import LanternReference.AppBuilderHandle
import LanternProofs.ARM64.AppHandle

namespace Lantern.ARM64.lantern_app_builder_handle

abbrev machine := Lantern.ARM64.AppHandle.machine
abbrev stepBound := Lantern.ARM64.AppHandle.stepBound

theorem equal : Lantern.Reference.AppBuilderHandle.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppHandle.equal .builder

theorem publicTrace : Lantern.Reference.AppBuilderHandle.spec.PublicTrace machine :=
  Lantern.ARM64.AppHandle.publicTrace

theorem controlTrace : Lantern.Reference.AppHandle.ControlTrace .builder machine
    Lantern.ARM64.AppHandle.controlExecution :=
  Lantern.ARM64.AppHandle.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppBuilderHandle.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppHandle.nonVacuity

end Lantern.ARM64.lantern_app_builder_handle
