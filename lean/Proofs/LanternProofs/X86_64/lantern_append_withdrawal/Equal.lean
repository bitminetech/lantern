import LanternReference.AppendWithdrawal
import LanternProofs.X86_64.WithdrawalAppend

namespace Lantern.X86_64.lantern_append_withdrawal

abbrev machine := Lantern.X86_64.WithdrawalAppend.machine .validator
abbrev stepBound := Lantern.X86_64.WithdrawalAppend.stepBound

theorem equal : Lantern.Reference.AppendWithdrawal.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.WithdrawalAppend.equal .validator

theorem publicTrace : Lantern.Reference.AppendWithdrawal.spec.PublicTrace machine :=
  Lantern.X86_64.WithdrawalAppend.publicTrace .validator

theorem controlTrace : Lantern.Reference.AppendWithdrawal.ControlTrace machine
    Lantern.X86_64.WithdrawalAppend.controlExecution :=
  Lantern.X86_64.WithdrawalAppend.controlTrace .validator

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppendWithdrawal.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.WithdrawalAppend.nonVacuity .validator

end Lantern.X86_64.lantern_append_withdrawal
