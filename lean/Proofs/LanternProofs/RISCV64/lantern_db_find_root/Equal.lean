import LanternReference.DbFindRoot
import LanternProofs.RISCV64.DbFindRoot.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_db_find_root

abbrev machine := Lantern.Proofs.RISCV64.DbFindRoot.machine
abbrev stepBound := Lantern.Proofs.RISCV64.DbFindRoot.stepBound

theorem equal : Lantern.Reference.DbFindRoot.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.DbFindRoot.equal

theorem publicTrace : Lantern.Reference.DbFindRoot.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.DbFindRoot.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbFindRoot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.DbFindRoot.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.DbFindRoot.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.DbFindRoot.spec.entry m a → Lantern.Reference.DbFindRoot.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.DbFindRoot.spec.readable m a p → ¬Lantern.Reference.DbFindRoot.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.DbFindRoot.controlExecution e f xs → Lantern.Proofs.RISCV64.DbFindRoot.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.DbFindRoot.controlTrace

end Lantern.RISCV64.lantern_db_find_root
