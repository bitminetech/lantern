import LanternReference.AppendWithdrawal
import LanternProofs.RISCV64.WithdrawalAppend

noncomputable section

namespace Lantern.RISCV64.lantern_append_withdrawal

abbrev machine := Lantern.RISCV64.WithdrawalAppend.machine .validator
abbrev stepBound := Lantern.RISCV64.WithdrawalAppend.stepBound

theorem equal : Lantern.Reference.AppendWithdrawal.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.WithdrawalAppend.equal .validator

theorem publicTrace : Lantern.Reference.AppendWithdrawal.spec.PublicTrace machine :=
  Lantern.RISCV64.WithdrawalAppend.publicTrace .validator

theorem controlTrace : Lantern.Reference.AppendWithdrawal.ControlTrace machine
    Lantern.RISCV64.WithdrawalAppend.controlExecution :=
  Lantern.RISCV64.WithdrawalAppend.controlTrace .validator

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppendWithdrawal.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.WithdrawalAppend.nonVacuity .validator

end Lantern.RISCV64.lantern_append_withdrawal
