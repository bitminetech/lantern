import LanternReference.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Public
import LanternProofs.ARM64.GetBuilderWithdrawals.Witness

noncomputable section

namespace Lantern.ARM64.lantern_get_builder_withdrawals

abbrev machine := Lantern.Proofs.ARM64.GetBuilderWithdrawals.machine
abbrev stepBound := Lantern.Proofs.ARM64.GetBuilderWithdrawals.stepBound

theorem equal : Lantern.Reference.GetBuilderWithdrawals.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.GetBuilderWithdrawals.equal

theorem publicTrace : Lantern.Reference.GetBuilderWithdrawals.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.GetBuilderWithdrawals.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetBuilderWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.GetBuilderWithdrawals.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetBuilderWithdrawals.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetBuilderWithdrawals.spec.entry m a → Lantern.Reference.GetBuilderWithdrawals.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetBuilderWithdrawals.spec.readable m a p → ¬Lantern.Reference.GetBuilderWithdrawals.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.GetBuilderWithdrawals.controlExecution e f xs → Lantern.Proofs.ARM64.GetBuilderWithdrawals.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.GetBuilderWithdrawals.controlTrace

end Lantern.ARM64.lantern_get_builder_withdrawals
