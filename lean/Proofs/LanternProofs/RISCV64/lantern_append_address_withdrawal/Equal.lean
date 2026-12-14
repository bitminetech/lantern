import LanternReference.AppendAddressWithdrawal
import LanternProofs.RISCV64.WithdrawalAppend

noncomputable section

namespace Lantern.RISCV64.lantern_append_address_withdrawal

abbrev machine := Lantern.RISCV64.WithdrawalAppend.machine .address
abbrev stepBound := Lantern.RISCV64.WithdrawalAppend.stepBound

theorem equal : Lantern.Reference.AppendAddressWithdrawal.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.WithdrawalAppend.equal .address

theorem publicTrace : Lantern.Reference.AppendAddressWithdrawal.spec.PublicTrace machine :=
  Lantern.RISCV64.WithdrawalAppend.publicTrace .address

theorem controlTrace : Lantern.Reference.AppendAddressWithdrawal.ControlTrace machine
    Lantern.RISCV64.WithdrawalAppend.controlExecution :=
  Lantern.RISCV64.WithdrawalAppend.controlTrace .address

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppendAddressWithdrawal.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.WithdrawalAppend.nonVacuity .address

end Lantern.RISCV64.lantern_append_address_withdrawal
