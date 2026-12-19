import LanternReference.GetPendingPartialWithdrawals
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Public
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_get_pending_partial_withdrawals

abbrev machine := Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals.machine
abbrev stepBound := Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals.stepBound

theorem equal : Lantern.Reference.GetPendingPartialWithdrawals.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals.equal

theorem publicTrace : Lantern.Reference.GetPendingPartialWithdrawals.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetPendingPartialWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetPendingPartialWithdrawals.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetPendingPartialWithdrawals.spec.entry m a → Lantern.Reference.GetPendingPartialWithdrawals.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetPendingPartialWithdrawals.spec.readable m a p → ¬Lantern.Reference.GetPendingPartialWithdrawals.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals.controlExecution e f xs → Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals.controlTrace

end Lantern.RISCV64.lantern_get_pending_partial_withdrawals
