import LanternReference.ConcatWithdrawals
import LanternProofs.X86_64.ConcatWithdrawals

namespace Lantern.X86_64.lantern_concat_withdrawals

abbrev machine := Lantern.X86_64.ConcatWithdrawals.machine
abbrev stepBound := Lantern.X86_64.ConcatWithdrawals.stepBound

theorem equal : Lantern.Reference.ConcatWithdrawals.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.ConcatWithdrawals.equal

theorem publicTrace : Lantern.Reference.ConcatWithdrawals.spec.PublicTrace machine :=
  Lantern.X86_64.ConcatWithdrawals.publicTrace

theorem controlTrace : Lantern.Reference.ConcatWithdrawals.ControlTrace machine
    Lantern.X86_64.ConcatWithdrawals.controlExecution :=
  Lantern.X86_64.ConcatWithdrawals.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ConcatWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.ConcatWithdrawals.nonVacuity

end Lantern.X86_64.lantern_concat_withdrawals
