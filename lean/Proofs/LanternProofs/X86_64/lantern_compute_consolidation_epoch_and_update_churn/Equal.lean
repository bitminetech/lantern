import LanternReference.ComputeConsolidationEpochAndUpdateChurn
import LanternProofs.X86_64.ConsolidationUpdate.Public
import LanternProofs.X86_64.ConsolidationUpdate.Witness

noncomputable section

namespace Lantern.X86_64.lantern_compute_consolidation_epoch_and_update_churn

abbrev machine := Lantern.Proofs.X86_64.ConsolidationUpdate.machine
abbrev stepBound := Lantern.Proofs.X86_64.ConsolidationUpdate.stepBound

theorem equal : Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.ConsolidationUpdate.equal

theorem publicTrace : Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.ConsolidationUpdate.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.ConsolidationUpdate.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.entry m a → Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.readable m a p → ¬Lantern.Reference.ComputeConsolidationEpochAndUpdateChurn.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.ConsolidationUpdate.controlExecution e f xs → Lantern.Proofs.X86_64.ConsolidationUpdate.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.ConsolidationUpdate.controlTrace

end Lantern.X86_64.lantern_compute_consolidation_epoch_and_update_churn
