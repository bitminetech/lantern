import LanternReference.CommitteeCacheInit

namespace Lantern.Reference.CommitteeCacheInit

theorem applyWrites_expanded (m : Memory) (a : Args) (n : Nat) :
    applyWrites m a n =
      writeWord (writeWord (writeWord (writeWord (writeWord
        (writeWord m (a.cache + 8) n) (a.cache + 16) 0) (a.cache + validOffset n 0) 0)
        (a.cache + validOffset n 1) 0) (a.cache + validOffset n 2) 0) (a.cache + validOffset n 3) 0 := by
  simp only [applyWrites, writes, CommitteeCacheSize.cacheEntries, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.foldl_cons, List.foldl_nil]

end Lantern.Reference.CommitteeCacheInit
