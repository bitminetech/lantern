import LanternReference.CheckpointBlock
import LanternProofs.X86_64.CheckpointBlock.Witness

noncomputable section

namespace Lantern.X86_64.lantern_checkpoint_block

abbrev machine := Lantern.Proofs.X86_64.CheckpointBlock.machine
abbrev stepBound := Lantern.Proofs.X86_64.CheckpointBlock.stepBound

theorem equal : Lantern.Reference.CheckpointBlock.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.CheckpointBlock.equal

theorem publicTrace : Lantern.Reference.CheckpointBlock.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.CheckpointBlock.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CheckpointBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.CheckpointBlock.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.Ancestor.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.CheckpointBlock.spec.entry m a → Lantern.Reference.CheckpointBlock.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.CheckpointBlock.spec.readable m a p → ¬Lantern.Reference.CheckpointBlock.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.CheckpointBlock.controlExecution e f xs → Lantern.Proofs.X86_64.CheckpointBlock.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.CheckpointBlock.controlTrace

end Lantern.X86_64.lantern_checkpoint_block
