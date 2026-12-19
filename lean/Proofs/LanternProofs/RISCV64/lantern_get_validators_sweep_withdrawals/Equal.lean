import LanternReference.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Public
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_get_validators_sweep_withdrawals

abbrev machine := Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals.machine
abbrev stepBound := Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals.stepBound

theorem equal : Lantern.Reference.GetValidatorsSweepWithdrawals.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals.equal

theorem publicTrace : Lantern.Reference.GetValidatorsSweepWithdrawals.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetValidatorsSweepWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetValidatorsSweepWithdrawals.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetValidatorsSweepWithdrawals.spec.entry m a → Lantern.Reference.GetValidatorsSweepWithdrawals.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetValidatorsSweepWithdrawals.spec.readable m a p → ¬Lantern.Reference.GetValidatorsSweepWithdrawals.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals.controlExecution e f xs → Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals.controlTrace

end Lantern.RISCV64.lantern_get_validators_sweep_withdrawals
