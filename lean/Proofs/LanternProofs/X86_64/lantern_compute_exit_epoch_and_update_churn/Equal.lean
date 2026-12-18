import LanternReference.ComputeExitEpochAndUpdateChurn
import LanternProofs.X86_64.ChurnUpdate.Public
import LanternProofs.X86_64.ChurnUpdate.Witness

noncomputable section

namespace Lantern.X86_64.lantern_compute_exit_epoch_and_update_churn

abbrev machine := Lantern.Proofs.X86_64.ChurnUpdate.machine
abbrev stepBound := Lantern.Proofs.X86_64.ChurnUpdate.stepBound

theorem equal : Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.ChurnUpdate.equal

theorem publicTrace : Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.ChurnUpdate.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.ChurnUpdate.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.ComputeExitEpochAndUpdateChurn.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.entry m a → Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.readable m a p → ¬Lantern.Reference.ComputeExitEpochAndUpdateChurn.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.ChurnUpdate.controlExecution e f xs → Lantern.Proofs.X86_64.ChurnUpdate.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.ChurnUpdate.controlTrace

end Lantern.X86_64.lantern_compute_exit_epoch_and_update_churn
