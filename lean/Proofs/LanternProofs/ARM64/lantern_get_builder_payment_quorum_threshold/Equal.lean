import LanternReference.BuilderPaymentQuorum
import LanternProofs.ARM64.BuilderPaymentQuorum.Witness

noncomputable section

namespace Lantern.ARM64.lantern_get_builder_payment_quorum_threshold

abbrev machine := Lantern.Proofs.ARM64.BuilderPaymentQuorum.machine
abbrev stepBound := Lantern.Proofs.ARM64.BuilderPaymentQuorum.stepBound

theorem equal : Lantern.Reference.BuilderPaymentQuorum.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.BuilderPaymentQuorum.equal

theorem publicTrace : Lantern.Reference.BuilderPaymentQuorum.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.BuilderPaymentQuorum.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BuilderPaymentQuorum.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.BuilderPaymentQuorum.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.BuilderPaymentQuorum.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.BuilderPaymentQuorum.spec.entry m a → Lantern.Reference.BuilderPaymentQuorum.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.BuilderPaymentQuorum.spec.readable m a p → ¬Lantern.Reference.BuilderPaymentQuorum.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.BuilderPaymentQuorum.controlExecution e f xs → Lantern.Proofs.ARM64.BuilderPaymentQuorum.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.BuilderPaymentQuorum.controlTrace

end Lantern.ARM64.lantern_get_builder_payment_quorum_threshold
