import LanternReference.ProcessBuilderPendingPayments
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Public
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_process_builder_pending_payments

abbrev machine := Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments.machine
abbrev stepBound := Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments.stepBound

theorem equal : Lantern.Reference.ProcessBuilderPendingPayments.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments.equal

theorem publicTrace : Lantern.Reference.ProcessBuilderPendingPayments.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessBuilderPendingPayments.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.ProcessBuilderPendingPayments.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.ProcessBuilderPendingPayments.spec.entry m a → Lantern.Reference.ProcessBuilderPendingPayments.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.ProcessBuilderPendingPayments.spec.readable m a p → ¬Lantern.Reference.ProcessBuilderPendingPayments.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments.controlExecution e f xs → Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments.controlTrace

end Lantern.RISCV64.lantern_process_builder_pending_payments
