import LanternReference.ProcessPendingConsolidations
import LanternProofs.X86_64.ProcessPendingConsolidations.Public
import LanternProofs.X86_64.ProcessPendingConsolidations.Witness

noncomputable section

namespace Lantern.X86_64.lantern_process_pending_consolidations

abbrev machine := Lantern.Proofs.X86_64.ProcessPendingConsolidations.machine
abbrev stepBound := Lantern.Proofs.X86_64.ProcessPendingConsolidations.stepBound

theorem equal : Lantern.Reference.ProcessPendingConsolidations.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.ProcessPendingConsolidations.equal

theorem publicTrace : Lantern.Reference.ProcessPendingConsolidations.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.ProcessPendingConsolidations.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessPendingConsolidations.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.ProcessPendingConsolidations.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.ProcessPendingConsolidations.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.ProcessPendingConsolidations.spec.entry m a → Lantern.Reference.ProcessPendingConsolidations.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.ProcessPendingConsolidations.spec.readable m a p → ¬Lantern.Reference.ProcessPendingConsolidations.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.ProcessPendingConsolidations.controlExecution e f xs → Lantern.Proofs.X86_64.ProcessPendingConsolidations.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.ProcessPendingConsolidations.controlTrace

end Lantern.X86_64.lantern_process_pending_consolidations
