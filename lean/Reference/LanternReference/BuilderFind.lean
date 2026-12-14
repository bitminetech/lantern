import LanternReference.PubkeyLookup

namespace Lantern.Reference.BuilderFind

abbrev Args := PubkeyLookup.Args
abbrev spec := PubkeyLookup.spec .builder
abbrev ref := PubkeyLookup.ref
theorem capacity : spec.CapacityRulesOutTooSmall := PubkeyLookup.capacity .builder

end Lantern.Reference.BuilderFind
