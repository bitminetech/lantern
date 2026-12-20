import LanternReference.BoostApplies.Agreement
import LanternProofs.RISCV64.BoostApplies

noncomputable section

namespace Lantern.RISCV64.lantern_boost_applies

abbrev machine := Lantern.Proofs.RISCV64.BoostApplies.machine
abbrev stepBound := Lantern.Proofs.RISCV64.BoostApplies.stepBound

theorem equal : Lantern.Reference.BoostApplies.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.BoostApplies.equal

theorem publicTrace : Lantern.Reference.BoostApplies.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.BoostApplies.publicTrace

theorem controlTrace : Lantern.Reference.BoostApplies.ControlTrace machine
    Lantern.Proofs.RISCV64.BoostApplies.controlExecution :=
  Lantern.Proofs.RISCV64.BoostApplies.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BoostApplies.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.BoostApplies.nonVacuity

end Lantern.RISCV64.lantern_boost_applies
