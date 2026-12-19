import LanternReference.StoreCopy
import LanternProofs.ARM64.StoreCopy.Public
import LanternProofs.ARM64.StoreCopy.Witness

noncomputable section

namespace Lantern.ARM64.lantern_store_copy

abbrev machine := Lantern.Proofs.ARM64.StoreCopy.machine
abbrev stepBound := Lantern.Proofs.ARM64.StoreCopy.stepBound

theorem equal : Lantern.Reference.StoreCopy.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.StoreCopy.equal

theorem publicTrace : Lantern.Reference.StoreCopy.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.StoreCopy.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StoreCopy.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.StoreCopy.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.StoreCopy.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.StoreCopy.spec.entry m a → Lantern.Reference.StoreCopy.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.StoreCopy.spec.readable m a p → ¬Lantern.Reference.StoreCopy.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.StoreCopy.controlExecution e f xs → Lantern.Proofs.ARM64.StoreCopy.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.StoreCopy.controlTrace

end Lantern.ARM64.lantern_store_copy
