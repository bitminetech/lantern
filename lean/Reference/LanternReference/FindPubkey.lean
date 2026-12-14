import LanternReference.PubkeyLookup

namespace Lantern.Reference.FindPubkey

abbrev Args := PubkeyLookup.Args
abbrev spec := PubkeyLookup.spec .validator
abbrev ref := PubkeyLookup.ref
theorem capacity : spec.CapacityRulesOutTooSmall := PubkeyLookup.capacity .validator

end Lantern.Reference.FindPubkey
