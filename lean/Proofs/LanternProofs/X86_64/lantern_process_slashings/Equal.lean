import LanternReference.ProcessSlashings
import LanternProofs.X86_64.ProcessSlashings.Public
import LanternProofs.X86_64.ProcessSlashings.Witness

noncomputable section

namespace Lantern.X86_64.lantern_process_slashings

abbrev machine := Lantern.Proofs.X86_64.ProcessSlashings.machine
abbrev stepBound := Lantern.Proofs.X86_64.ProcessSlashings.stepBound

theorem equal : Lantern.Reference.ProcessSlashings.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.ProcessSlashings.equal

theorem publicTrace : Lantern.Reference.ProcessSlashings.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.ProcessSlashings.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessSlashings.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.ProcessSlashings.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.ProcessSlashings.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.ProcessSlashings.spec.entry m a → Lantern.Reference.ProcessSlashings.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.ProcessSlashings.spec.readable m a p → ¬Lantern.Reference.ProcessSlashings.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.ProcessSlashings.controlExecution e f xs → Lantern.Proofs.X86_64.ProcessSlashings.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.ProcessSlashings.controlTrace

end Lantern.X86_64.lantern_process_slashings
