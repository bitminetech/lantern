import LanternReference.WithdrawalAppend

namespace Lantern.Reference.AppendWithdrawal

abbrev Args := WithdrawalAppend.Args
abbrev spec := WithdrawalAppend.spec .validator
abbrev ControlTrace := WithdrawalAppend.ControlTrace .validator
theorem capacity : spec.CapacityRulesOutTooSmall := WithdrawalAppend.capacity .validator

end Lantern.Reference.AppendWithdrawal
