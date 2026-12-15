import LanternReference.UpdateBuilderPendingWithdrawals
import LanternProofs.ARM64.WithdrawalQueue

namespace Lantern.ARM64.lantern_update_builder_pending_withdrawals

abbrev machine := Lantern.ARM64.WithdrawalQueue.machine
abbrev stepBound := Lantern.ARM64.WithdrawalQueue.stepBound

theorem equal : Lantern.Reference.UpdateBuilderPendingWithdrawals.spec.Equal .arm64 stepBound machine :=
  by
  intro e m a he ha
  obtain ⟨ex,ok⟩ := Lantern.ARM64.WithdrawalQueue.equal e m a he.1 ha
  refine ⟨ex,?_⟩
  intro f r h
  obtain ⟨g,ret⟩ := ok f r h
  exact ⟨⟨g.result,g.writes,g.reads,g.unchanged,g.rollback,g.noFailedEffects,g.calls,
    g.stack,g.steps,g.effects⟩,ret⟩

theorem publicTrace : Lantern.Reference.UpdateBuilderPendingWithdrawals.spec.PublicTrace machine :=
  fun x y m n a f g t u h k => Lantern.ARM64.WithdrawalQueue.publicTrace x y m n a f g t u h.1 k.1

theorem controlTrace : Lantern.Reference.UpdateBuilderPendingWithdrawals.ControlTrace machine
    Lantern.ARM64.WithdrawalQueue.controlExecution :=
  fun x y m n a f g t u h k => Lantern.ARM64.WithdrawalQueue.controlTrace x y m n a f g t u h.1 k.1

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpdateBuilderPendingWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.WithdrawalQueue.nonVacuity1

end Lantern.ARM64.lantern_update_builder_pending_withdrawals
