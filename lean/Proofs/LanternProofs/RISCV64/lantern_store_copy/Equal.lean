import LanternReference.StoreCopy
import LanternProofs.RISCV64.StoreCopy.Public
import LanternProofs.RISCV64.StoreCopy.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_store_copy

abbrev machine := Lantern.Proofs.RISCV64.StoreCopy.machine
abbrev stepBound := Lantern.Proofs.RISCV64.StoreCopy.stepBound

theorem equal : Lantern.Reference.StoreCopy.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.StoreCopy.equal

theorem publicTrace : Lantern.Reference.StoreCopy.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.StoreCopy.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StoreCopy.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.StoreCopy.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.StoreCopy.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.StoreCopy.spec.entry m a → Lantern.Reference.StoreCopy.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.StoreCopy.spec.readable m a p → ¬Lantern.Reference.StoreCopy.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.StoreCopy.controlExecution e f xs → Lantern.Proofs.RISCV64.StoreCopy.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.StoreCopy.controlTrace

end Lantern.RISCV64.lantern_store_copy
