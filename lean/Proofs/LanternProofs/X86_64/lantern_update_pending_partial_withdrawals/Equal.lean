import LanternReference.UpdatePendingPartialWithdrawals
import LanternProofs.X86_64.WithdrawalQueue

namespace Lantern.X86_64.lantern_update_pending_partial_withdrawals

abbrev machine := Lantern.X86_64.WithdrawalQueue.machine
abbrev stepBound := Lantern.X86_64.WithdrawalQueue.stepBound

theorem equal : Lantern.Reference.UpdatePendingPartialWithdrawals.spec.Equal .x86_64 stepBound machine :=
  by
  intro e m a he ha
  obtain ⟨ex,ok⟩ := Lantern.X86_64.WithdrawalQueue.equal e m a he.1 ha
  refine ⟨ex,?_⟩
  intro f r h
  obtain ⟨g,ret⟩ := ok f r h
  exact ⟨⟨g.result,g.writes,g.reads,g.unchanged,g.rollback,g.noFailedEffects,g.calls,
    g.stack,g.steps,g.effects⟩,ret⟩

theorem publicTrace : Lantern.Reference.UpdatePendingPartialWithdrawals.spec.PublicTrace machine :=
  fun x y m n a f g t u h k => Lantern.X86_64.WithdrawalQueue.publicTrace x y m n a f g t u h.1 k.1

theorem controlTrace : Lantern.Reference.UpdatePendingPartialWithdrawals.ControlTrace machine
    Lantern.X86_64.WithdrawalQueue.controlExecution :=
  fun x y m n a f g t u h k => Lantern.X86_64.WithdrawalQueue.controlTrace x y m n a f g t u h.1 k.1

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpdatePendingPartialWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.WithdrawalQueue.nonVacuity0

end Lantern.X86_64.lantern_update_pending_partial_withdrawals
