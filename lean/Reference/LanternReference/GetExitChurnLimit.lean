import LanternReference.BalanceCall

namespace Lantern.Reference.GetExitChurnLimit

abbrev Args := BalanceChurn.Args
abbrev spec := BalanceChurn.spec .exit

theorem capacity : spec.CapacityRulesOutTooSmall := BalanceChurn.capacity .exit

end Lantern.Reference.GetExitChurnLimit
