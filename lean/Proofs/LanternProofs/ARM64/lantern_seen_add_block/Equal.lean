import LanternReference.SeenAddBlock
import LanternProofs.ARM64.SeenAddBlock.Witness

noncomputable section

namespace Lantern.ARM64.lantern_seen_add_block

abbrev machine := Lantern.Proofs.ARM64.SeenAddBlock.machine
abbrev stepBound := Lantern.Proofs.ARM64.SeenAddBlock.stepBound

theorem equal : Lantern.Reference.SeenAddBlock.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.SeenAddBlock.equal

theorem publicTrace : Lantern.Reference.SeenAddBlock.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.SeenAddBlock.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenAddBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.SeenAddBlock.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.SeenAddBlock.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.SeenAddBlock.spec.entry m a → Lantern.Reference.SeenAddBlock.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.SeenAddBlock.spec.readable m a p → ¬Lantern.Reference.SeenAddBlock.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.SeenAddBlock.controlExecution e f xs → Lantern.Proofs.ARM64.SeenAddBlock.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.SeenAddBlock.controlTrace

end Lantern.ARM64.lantern_seen_add_block
