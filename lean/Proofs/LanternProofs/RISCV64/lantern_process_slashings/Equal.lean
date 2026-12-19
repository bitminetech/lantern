import LanternReference.ProcessSlashings
import LanternProofs.RISCV64.ProcessSlashings.Public
import LanternProofs.RISCV64.ProcessSlashings.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_process_slashings

abbrev machine := Lantern.Proofs.RISCV64.ProcessSlashings.machine
abbrev stepBound := Lantern.Proofs.RISCV64.ProcessSlashings.stepBound

theorem equal : Lantern.Reference.ProcessSlashings.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.ProcessSlashings.equal

theorem publicTrace : Lantern.Reference.ProcessSlashings.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.ProcessSlashings.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessSlashings.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.ProcessSlashings.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.ProcessSlashings.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.ProcessSlashings.spec.entry m a → Lantern.Reference.ProcessSlashings.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.ProcessSlashings.spec.readable m a p → ¬Lantern.Reference.ProcessSlashings.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.ProcessSlashings.controlExecution e f xs → Lantern.Proofs.RISCV64.ProcessSlashings.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.ProcessSlashings.controlTrace

end Lantern.RISCV64.lantern_process_slashings
