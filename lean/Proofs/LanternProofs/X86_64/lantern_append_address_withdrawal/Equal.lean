import LanternReference.AppendAddressWithdrawal
import LanternProofs.X86_64.WithdrawalAppend

namespace Lantern.X86_64.lantern_append_address_withdrawal

abbrev machine := Lantern.X86_64.WithdrawalAppend.machine .address
abbrev stepBound := Lantern.X86_64.WithdrawalAppend.stepBound

theorem equal : Lantern.Reference.AppendAddressWithdrawal.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.WithdrawalAppend.equal .address

theorem publicTrace : Lantern.Reference.AppendAddressWithdrawal.spec.PublicTrace machine :=
  Lantern.X86_64.WithdrawalAppend.publicTrace .address

theorem controlTrace : Lantern.Reference.AppendAddressWithdrawal.ControlTrace machine
    Lantern.X86_64.WithdrawalAppend.controlExecution :=
  Lantern.X86_64.WithdrawalAppend.controlTrace .address

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppendAddressWithdrawal.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.WithdrawalAppend.nonVacuity .address

end Lantern.X86_64.lantern_append_address_withdrawal
