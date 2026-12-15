import LanternReference.UpdatePendingPartialWithdrawals
import LanternProofs.RISCV64.WithdrawalQueue

noncomputable section

namespace Lantern.RISCV64.lantern_update_pending_partial_withdrawals

abbrev machine := Lantern.RISCV64.WithdrawalQueue.machine
abbrev stepBound := Lantern.RISCV64.WithdrawalQueue.stepBound

theorem equal : Lantern.Reference.UpdatePendingPartialWithdrawals.spec.Equal .riscv64 stepBound machine :=
  by
  intro e m a he ha
  obtain ⟨ex,ok⟩ := Lantern.RISCV64.WithdrawalQueue.equal e m a he.1 ha
  refine ⟨ex,?_⟩
  intro f r h
  obtain ⟨g,ret⟩ := ok f r h
  exact ⟨⟨g.result,g.writes,g.reads,g.unchanged,g.rollback,g.noFailedEffects,g.calls,
    g.stack,g.steps,g.effects⟩,ret⟩

theorem publicTrace : Lantern.Reference.UpdatePendingPartialWithdrawals.spec.PublicTrace machine :=
  fun x y m n a f g t u h k => Lantern.RISCV64.WithdrawalQueue.publicTrace x y m n a f g t u h.1 k.1

theorem controlTrace : Lantern.Reference.UpdatePendingPartialWithdrawals.ControlTrace machine
    Lantern.RISCV64.WithdrawalQueue.controlExecution :=
  fun x y m n a f g t u h k => Lantern.RISCV64.WithdrawalQueue.controlTrace x y m n a f g t u h.1 k.1

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpdatePendingPartialWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.WithdrawalQueue.nonVacuity0

end Lantern.RISCV64.lantern_update_pending_partial_withdrawals
