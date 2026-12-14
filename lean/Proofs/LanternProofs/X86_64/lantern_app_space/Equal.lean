import LanternReference.AppSpace
import LanternProofs.X86_64.AppSpace

namespace Lantern.X86_64.lantern_app_space

abbrev machine := Lantern.X86_64.AppSpace.machine
abbrev stepBound := Lantern.X86_64.AppSpace.stepBound

theorem equal : Lantern.Reference.AppSpace.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppSpace.equal

theorem publicTrace : Lantern.Reference.AppSpace.spec.PublicTrace machine :=
  Lantern.X86_64.AppSpace.publicTrace

theorem controlTrace : Lantern.Reference.AppSpace.ControlTrace machine
    Lantern.X86_64.AppSpace.controlExecution :=
  Lantern.X86_64.AppSpace.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppSpace.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppSpace.nonVacuity

end Lantern.X86_64.lantern_app_space
