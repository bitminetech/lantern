import LanternReference.ComputeExitEpochAndUpdateChurn
import LanternProofs.RISCV64.ChurnUpdate.Public
import LanternProofs.RISCV64.ChurnUpdate.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_compute_exit_epoch_and_update_churn

abbrev machine := Lantern.Proofs.RISCV64.ChurnUpdate.machine
abbrev stepBound := Lantern.Proofs.RISCV64.ChurnUpdate.stepBound

theorem equal : Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.ChurnUpdate.equal

theorem publicTrace : Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.ChurnUpdate.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.ChurnUpdate.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.ComputeExitEpochAndUpdateChurn.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.entry m a → Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.readable m a p → ¬Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.ChurnUpdate.controlExecution e f xs → Lantern.Proofs.RISCV64.ChurnUpdate.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.ChurnUpdate.controlTrace

end Lantern.RISCV64.lantern_compute_exit_epoch_and_update_churn
