import LanternReference.AppBuilderHandle
import LanternProofs.X86_64.AppHandle

namespace Lantern.X86_64.lantern_app_builder_handle

abbrev machine := Lantern.X86_64.AppHandle.machine
abbrev stepBound := Lantern.X86_64.AppHandle.stepBound

theorem equal : Lantern.Reference.AppBuilderHandle.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppHandle.equal .builder

theorem publicTrace : Lantern.Reference.AppBuilderHandle.spec.PublicTrace machine :=
  Lantern.X86_64.AppHandle.publicTrace

theorem controlTrace : Lantern.Reference.AppHandle.ControlTrace .builder machine
    Lantern.X86_64.AppHandle.controlExecution :=
  Lantern.X86_64.AppHandle.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppBuilderHandle.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppHandle.nonVacuity

end Lantern.X86_64.lantern_app_builder_handle
