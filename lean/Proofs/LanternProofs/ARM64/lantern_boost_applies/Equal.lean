import LanternReference.BoostApplies.Agreement
import LanternProofs.ARM64.BoostApplies

namespace Lantern.ARM64.lantern_boost_applies

abbrev machine := Lantern.ARM64.BoostApplies.machine
abbrev stepBound := Lantern.ARM64.BoostApplies.stepBound

theorem equal : Lantern.Reference.BoostApplies.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.BoostApplies.equal

theorem publicTrace : Lantern.Reference.BoostApplies.spec.PublicTrace machine :=
  Lantern.ARM64.BoostApplies.publicTrace

theorem controlTrace : Lantern.Reference.BoostApplies.ControlTrace machine
    Lantern.ARM64.BoostApplies.controlExecution :=
  Lantern.ARM64.BoostApplies.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BoostApplies.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.BoostApplies.nonVacuity

end Lantern.ARM64.lantern_boost_applies
