import LanternReference.ComputeConsolidationEpochAndUpdateChurn
import LanternProofs.ARM64.ConsolidationUpdate.Public
import LanternProofs.ARM64.ConsolidationUpdate.Witness

noncomputable section

namespace Lantern.ARM64.lantern_compute_consolidation_epoch_and_update_churn

abbrev machine := Lantern.Proofs.ARM64.ConsolidationUpdate.machine
abbrev stepBound := Lantern.Proofs.ARM64.ConsolidationUpdate.stepBound

theorem equal : Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.ConsolidationUpdate.equal

theorem publicTrace : Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.ConsolidationUpdate.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.ConsolidationUpdate.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.entry m a → Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.readable m a p → ¬Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.ConsolidationUpdate.controlExecution e f xs → Lantern.Proofs.ARM64.ConsolidationUpdate.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.ConsolidationUpdate.controlTrace

end Lantern.ARM64.lantern_compute_consolidation_epoch_and_update_churn
