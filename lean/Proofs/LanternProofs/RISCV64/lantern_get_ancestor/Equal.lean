import LanternReference.GetAncestor
import LanternProofs.RISCV64.GetAncestor.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_get_ancestor

abbrev machine := Lantern.Proofs.RISCV64.GetAncestor.machine
abbrev stepBound := Lantern.Proofs.RISCV64.GetAncestor.stepBound

theorem equal : Lantern.Reference.GetAncestor.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.GetAncestor.equal

theorem publicTrace : Lantern.Reference.GetAncestor.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.GetAncestor.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetAncestor.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.GetAncestor.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.Ancestor.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetAncestor.spec.entry m a → Lantern.Reference.GetAncestor.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetAncestor.spec.readable m a p → ¬Lantern.Reference.GetAncestor.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.GetAncestor.controlExecution e f xs → Lantern.Proofs.RISCV64.GetAncestor.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.GetAncestor.controlTrace

end Lantern.RISCV64.lantern_get_ancestor
