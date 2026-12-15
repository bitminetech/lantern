import LanternReference.BalanceCall

namespace Lantern.Reference.GetBalanceChurnLimit

abbrev Args := BalanceChurn.Args
abbrev spec := BalanceChurn.spec .balance

theorem capacity : spec.CapacityRulesOutTooSmall := BalanceChurn.capacity .balance

end Lantern.Reference.GetBalanceChurnLimit
