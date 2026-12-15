import LanternReference.UpdatePendingPartialWithdrawals
import LanternProofs.ARM64.WithdrawalQueue

namespace Lantern.ARM64.lantern_update_pending_partial_withdrawals

abbrev machine := Lantern.ARM64.WithdrawalQueue.machine
abbrev stepBound := Lantern.ARM64.WithdrawalQueue.stepBound

theorem equal : Lantern.Reference.UpdatePendingPartialWithdrawals.spec.Equal .arm64 stepBound machine :=
  by
  intro e m a he ha
  obtain ⟨ex,ok⟩ := Lantern.ARM64.WithdrawalQueue.equal e m a he.1 ha
  refine ⟨ex,?_⟩
  intro f r h
  obtain ⟨g,ret⟩ := ok f r h
  exact ⟨⟨g.result,g.writes,g.reads,g.unchanged,g.rollback,g.noFailedEffects,g.calls,
    g.stack,g.steps,g.effects⟩,ret⟩

theorem publicTrace : Lantern.Reference.UpdatePendingPartialWithdrawals.spec.PublicTrace machine :=
  fun x y m n a f g t u h k => Lantern.ARM64.WithdrawalQueue.publicTrace x y m n a f g t u h.1 k.1

theorem controlTrace : Lantern.Reference.UpdatePendingPartialWithdrawals.ControlTrace machine
    Lantern.ARM64.WithdrawalQueue.controlExecution :=
  fun x y m n a f g t u h k => Lantern.ARM64.WithdrawalQueue.controlTrace x y m n a f g t u h.1 k.1

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpdatePendingPartialWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.WithdrawalQueue.nonVacuity0

end Lantern.ARM64.lantern_update_pending_partial_withdrawals
