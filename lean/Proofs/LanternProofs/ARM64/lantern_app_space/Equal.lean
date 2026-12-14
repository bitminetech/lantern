import LanternReference.AppSpace
import LanternProofs.ARM64.AppSpace

namespace Lantern.ARM64.lantern_app_space

abbrev machine := Lantern.ARM64.AppSpace.machine
abbrev stepBound := Lantern.ARM64.AppSpace.stepBound

theorem equal : Lantern.Reference.AppSpace.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppSpace.equal

theorem publicTrace : Lantern.Reference.AppSpace.spec.PublicTrace machine :=
  Lantern.ARM64.AppSpace.publicTrace

theorem controlTrace : Lantern.Reference.AppSpace.ControlTrace machine
    Lantern.ARM64.AppSpace.controlExecution :=
  Lantern.ARM64.AppSpace.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppSpace.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppSpace.nonVacuity

end Lantern.ARM64.lantern_app_space
