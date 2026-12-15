import LanternReference.ConcatWithdrawals
import LanternProofs.ARM64.ConcatWithdrawals

namespace Lantern.ARM64.lantern_concat_withdrawals

abbrev machine := Lantern.ARM64.ConcatWithdrawals.machine
abbrev stepBound := Lantern.ARM64.ConcatWithdrawals.stepBound

theorem equal : Lantern.Reference.ConcatWithdrawals.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.ConcatWithdrawals.equal

theorem publicTrace : Lantern.Reference.ConcatWithdrawals.spec.PublicTrace machine :=
  Lantern.ARM64.ConcatWithdrawals.publicTrace

theorem controlTrace : Lantern.Reference.ConcatWithdrawals.ControlTrace machine
    Lantern.ARM64.ConcatWithdrawals.controlExecution :=
  Lantern.ARM64.ConcatWithdrawals.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ConcatWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.ConcatWithdrawals.nonVacuity

end Lantern.ARM64.lantern_concat_withdrawals
