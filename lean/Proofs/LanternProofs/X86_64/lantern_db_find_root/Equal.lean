import LanternReference.DbFindRoot
import LanternProofs.X86_64.DbFindRoot.Witness

noncomputable section

namespace Lantern.X86_64.lantern_db_find_root

abbrev machine := Lantern.Proofs.X86_64.DbFindRoot.machine
abbrev stepBound := Lantern.Proofs.X86_64.DbFindRoot.stepBound

theorem equal : Lantern.Reference.DbFindRoot.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.DbFindRoot.equal

theorem publicTrace : Lantern.Reference.DbFindRoot.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.DbFindRoot.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbFindRoot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.DbFindRoot.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.DbFindRoot.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.DbFindRoot.spec.entry m a → Lantern.Reference.DbFindRoot.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.DbFindRoot.spec.readable m a p → ¬Lantern.Reference.DbFindRoot.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.DbFindRoot.controlExecution e f xs → Lantern.Proofs.X86_64.DbFindRoot.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.DbFindRoot.controlTrace

end Lantern.X86_64.lantern_db_find_root
