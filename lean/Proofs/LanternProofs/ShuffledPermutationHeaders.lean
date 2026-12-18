import LanternProofs.ShuffledPermutationDigests

namespace Lantern.Reference.ShuffledPermutation
open ForkDataRoot (Wrote)
open ShuffledIndex (readWordEq)
variable {m b f g : Memory} {a : Args} {n : Nat}

theorem headers (l : Layout m a n) (same : ∀ q, Readable a q → b q = m q)
    (start : Wrote b f (a.out+8) 8 24) (count : Wrote f g (a.out+16) 8 n) :
    Headers a g n := by
  have work := l.entry.workHeader
  have fit := l.entry.workFit
  have len := l.enough.2
  unfold Fits at fit
  constructor
  · refine Eq.trans (readWordEq (by unfold Fits;omega) ?_) l.entry.workSize
    intro q hq
    have no : ¬Within a.out a.outBytes q :=
      disjoint l.entry (by unfold Within at *;omega)
    rw [count.frame q (by unfold Within at *;omega),start.frame q (by unfold Within at *;omega)]
    exact same q (.inr (.inr (.inl hq)))
  · refine Eq.trans (readWordEq (l.outFit (i := 0) (by omega)) ?_) l.entry.outSize
    intro q hq
    rw [count.frame q (by unfold Within at *;omega),start.frame q (by unfold Within at *;omega)]
    exact same q (.inr (.inr (.inr hq)))
  · exact (readWordEq (l.outFit (by omega)) (fun q hq =>
      count.frame q (by unfold Within at *;omega))).trans start.value
  · exact count.value

theorem failure {z : Nat} (he : Entry m a) (same : ∀ q, Writable a q → b q = m q)
    (bad : (z = Status.INVALID_SHUFFLED_INDEX ∧ ¬u64At m a.count ≤ 2^40) ∨
      (z = Status.BUFFER_TOO_SMALL ∧ u64At m a.count ≤ 2^40 ∧ ¬Enough a (u64At m a.count))) :
    result m a z b := by
  have first : u64At b a.work = a.workBytes := by
    have fit := he.workFit
    have := he.workHeader
    unfold Fits at *
    exact (readWordEq (by unfold Fits;omega)
      (fun q hq => same q (.inl (by unfold Within at *;omega)))).trans he.workSize
  refine ⟨first,.inr ⟨?_,fun _ hj => same _ (.inr (ShuffledIndex.inside he.outFit hj)),
    fun _ hj => same _ (.inl (ShuffledIndex.inside he.workFit hj))⟩⟩
  rcases bad with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact .inl ⟨rfl,rejected h⟩
  · exact .inr ⟨rfl,h⟩

end Lantern.Reference.ShuffledPermutation
