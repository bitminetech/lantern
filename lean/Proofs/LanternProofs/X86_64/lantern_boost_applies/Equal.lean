import LanternReference.BoostApplies.Agreement
import LanternProofs.X86_64.BoostApplies

namespace Lantern.X86_64.lantern_boost_applies

abbrev machine := Lantern.X86_64.BoostApplies.machine
abbrev stepBound := Lantern.X86_64.BoostApplies.stepBound

theorem equal : Lantern.Reference.BoostApplies.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.BoostApplies.equal

theorem publicTrace : Lantern.Reference.BoostApplies.spec.PublicTrace machine :=
  Lantern.X86_64.BoostApplies.publicTrace

theorem controlTrace : Lantern.Reference.BoostApplies.ControlTrace machine
    Lantern.X86_64.BoostApplies.controlExecution :=
  Lantern.X86_64.BoostApplies.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BoostApplies.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.BoostApplies.nonVacuity

end Lantern.X86_64.lantern_boost_applies
