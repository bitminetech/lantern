import LanternReference.CheckpointBlock
import LanternProofs.RISCV64.CheckpointBlock.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_checkpoint_block

abbrev machine := Lantern.Proofs.RISCV64.CheckpointBlock.machine
abbrev stepBound := Lantern.Proofs.RISCV64.CheckpointBlock.stepBound

theorem equal : Lantern.Reference.CheckpointBlock.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.CheckpointBlock.equal

theorem publicTrace : Lantern.Reference.CheckpointBlock.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.CheckpointBlock.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CheckpointBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.CheckpointBlock.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.Ancestor.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.CheckpointBlock.spec.entry m a → Lantern.Reference.CheckpointBlock.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.CheckpointBlock.spec.readable m a p → ¬Lantern.Reference.CheckpointBlock.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.CheckpointBlock.controlExecution e f xs → Lantern.Proofs.RISCV64.CheckpointBlock.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.CheckpointBlock.controlTrace

end Lantern.RISCV64.lantern_checkpoint_block
