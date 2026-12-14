import LanternReference.AppendAddressWithdrawal
import LanternProofs.ARM64.WithdrawalAppend

namespace Lantern.ARM64.lantern_append_address_withdrawal

abbrev machine := Lantern.ARM64.WithdrawalAppend.machine .address
abbrev stepBound := Lantern.ARM64.WithdrawalAppend.stepBound

theorem equal : Lantern.Reference.AppendAddressWithdrawal.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.WithdrawalAppend.equal .address

theorem publicTrace : Lantern.Reference.AppendAddressWithdrawal.spec.PublicTrace machine :=
  Lantern.ARM64.WithdrawalAppend.publicTrace .address

theorem controlTrace : Lantern.Reference.AppendAddressWithdrawal.ControlTrace machine
    Lantern.ARM64.WithdrawalAppend.controlExecution :=
  Lantern.ARM64.WithdrawalAppend.controlTrace .address

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppendAddressWithdrawal.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.WithdrawalAppend.nonVacuity .address

end Lantern.ARM64.lantern_append_address_withdrawal
