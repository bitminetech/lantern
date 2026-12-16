import LanternReference.SeenAddBlock
import LanternProofs.X86_64.SeenAddBlock.Witness

noncomputable section

namespace Lantern.X86_64.lantern_seen_add_block

abbrev machine := Lantern.Proofs.X86_64.SeenAddBlock.machine
abbrev stepBound := Lantern.Proofs.X86_64.SeenAddBlock.stepBound

theorem equal : Lantern.Reference.SeenAddBlock.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.SeenAddBlock.equal

theorem publicTrace : Lantern.Reference.SeenAddBlock.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.SeenAddBlock.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenAddBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.SeenAddBlock.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.SeenAddBlock.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.SeenAddBlock.spec.entry m a → Lantern.Reference.SeenAddBlock.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.SeenAddBlock.spec.readable m a p → ¬Lantern.Reference.SeenAddBlock.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.SeenAddBlock.controlExecution e f xs → Lantern.Proofs.X86_64.SeenAddBlock.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.SeenAddBlock.controlTrace

end Lantern.X86_64.lantern_seen_add_block
