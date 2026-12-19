import LanternReference.ProcessInactivityUpdates
import LanternProofs.RISCV64.ProcessInactivityUpdates.Public
import LanternProofs.RISCV64.ProcessInactivityUpdates.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_process_inactivity_updates

abbrev machine := Lantern.Proofs.RISCV64.ProcessInactivityUpdates.machine
abbrev stepBound := Lantern.Proofs.RISCV64.ProcessInactivityUpdates.stepBound

theorem equal : Lantern.Reference.ProcessInactivityUpdates.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.ProcessInactivityUpdates.equal

theorem publicTrace : Lantern.Reference.ProcessInactivityUpdates.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.ProcessInactivityUpdates.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessInactivityUpdates.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.ProcessInactivityUpdates.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.ProcessInactivityUpdates.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.ProcessInactivityUpdates.spec.entry m a → Lantern.Reference.ProcessInactivityUpdates.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.ProcessInactivityUpdates.spec.readable m a p → ¬Lantern.Reference.ProcessInactivityUpdates.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.ProcessInactivityUpdates.controlExecution e f xs → Lantern.Proofs.RISCV64.ProcessInactivityUpdates.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.ProcessInactivityUpdates.controlTrace

end Lantern.RISCV64.lantern_process_inactivity_updates
