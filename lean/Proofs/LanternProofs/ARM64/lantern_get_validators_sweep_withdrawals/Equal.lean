import LanternReference.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Public
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Witness

noncomputable section

namespace Lantern.ARM64.lantern_get_validators_sweep_withdrawals

abbrev machine := Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals.machine
abbrev stepBound := Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals.stepBound

theorem equal : Lantern.Reference.GetValidatorsSweepWithdrawals.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals.equal

theorem publicTrace : Lantern.Reference.GetValidatorsSweepWithdrawals.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetValidatorsSweepWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetValidatorsSweepWithdrawals.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetValidatorsSweepWithdrawals.spec.entry m a → Lantern.Reference.GetValidatorsSweepWithdrawals.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetValidatorsSweepWithdrawals.spec.readable m a p → ¬Lantern.Reference.GetValidatorsSweepWithdrawals.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals.controlExecution e f xs → Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals.controlTrace

end Lantern.ARM64.lantern_get_validators_sweep_withdrawals
