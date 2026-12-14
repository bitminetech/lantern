import LanternReference.AppendWithdrawal
import LanternProofs.ARM64.WithdrawalAppend

namespace Lantern.ARM64.lantern_append_withdrawal

abbrev machine := Lantern.ARM64.WithdrawalAppend.machine .validator
abbrev stepBound := Lantern.ARM64.WithdrawalAppend.stepBound

theorem equal : Lantern.Reference.AppendWithdrawal.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.WithdrawalAppend.equal .validator

theorem publicTrace : Lantern.Reference.AppendWithdrawal.spec.PublicTrace machine :=
  Lantern.ARM64.WithdrawalAppend.publicTrace .validator

theorem controlTrace : Lantern.Reference.AppendWithdrawal.ControlTrace machine
    Lantern.ARM64.WithdrawalAppend.controlExecution :=
  Lantern.ARM64.WithdrawalAppend.controlTrace .validator

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppendWithdrawal.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.WithdrawalAppend.nonVacuity .validator

end Lantern.ARM64.lantern_append_withdrawal
