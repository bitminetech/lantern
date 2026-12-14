import LanternReference.WithdrawalAppend

namespace Lantern.Reference.AppendAddressWithdrawal

abbrev Args := WithdrawalAppend.Args
abbrev spec := WithdrawalAppend.spec .address
abbrev ControlTrace := WithdrawalAppend.ControlTrace .address
theorem capacity : spec.CapacityRulesOutTooSmall := WithdrawalAppend.capacity .address

end Lantern.Reference.AppendAddressWithdrawal
