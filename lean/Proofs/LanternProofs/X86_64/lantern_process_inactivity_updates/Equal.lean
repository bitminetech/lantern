import LanternReference.ProcessInactivityUpdates
import LanternProofs.X86_64.ProcessInactivityUpdates.Public
import LanternProofs.X86_64.ProcessInactivityUpdates.Witness

noncomputable section

namespace Lantern.X86_64.lantern_process_inactivity_updates

abbrev machine := Lantern.Proofs.X86_64.ProcessInactivityUpdates.machine
abbrev stepBound := Lantern.Proofs.X86_64.ProcessInactivityUpdates.stepBound

theorem equal : Lantern.Reference.ProcessInactivityUpdates.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.ProcessInactivityUpdates.equal

theorem publicTrace : Lantern.Reference.ProcessInactivityUpdates.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.ProcessInactivityUpdates.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessInactivityUpdates.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.ProcessInactivityUpdates.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.ProcessInactivityUpdates.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.ProcessInactivityUpdates.spec.entry m a → Lantern.Reference.ProcessInactivityUpdates.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.ProcessInactivityUpdates.spec.readable m a p → ¬Lantern.Reference.ProcessInactivityUpdates.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.ProcessInactivityUpdates.controlExecution e f xs → Lantern.Proofs.X86_64.ProcessInactivityUpdates.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.ProcessInactivityUpdates.controlTrace

end Lantern.X86_64.lantern_process_inactivity_updates
