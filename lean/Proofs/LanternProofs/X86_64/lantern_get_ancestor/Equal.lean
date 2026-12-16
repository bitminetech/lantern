import LanternReference.GetAncestor
import LanternProofs.X86_64.GetAncestor.Witness

noncomputable section

namespace Lantern.X86_64.lantern_get_ancestor

abbrev machine := Lantern.Proofs.X86_64.GetAncestor.machine
abbrev stepBound := Lantern.Proofs.X86_64.GetAncestor.stepBound

theorem equal : Lantern.Reference.GetAncestor.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.GetAncestor.equal

theorem publicTrace : Lantern.Reference.GetAncestor.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.GetAncestor.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetAncestor.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.GetAncestor.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.Ancestor.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetAncestor.spec.entry m a → Lantern.Reference.GetAncestor.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetAncestor.spec.readable m a p → ¬Lantern.Reference.GetAncestor.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.GetAncestor.controlExecution e f xs → Lantern.Proofs.X86_64.GetAncestor.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.GetAncestor.controlTrace

end Lantern.X86_64.lantern_get_ancestor
