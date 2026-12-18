import LanternProofs.ComputeCommitteeBounds

namespace Lantern.Reference.ComputeCommittee

open ShuffledIndex (seedAt inside readWordEq)
variable {a : Args} {m b : Memory}

structure Public (a : Args) (m b : Memory) : Prop where
  size : len m a = len b a
  seed : seedAt m a.seed = seedAt b a.seed
  ix : u64At m a.index = u64At b a.index
  count : u64At m a.count = u64At b a.count

theorem publicData (he : Entry m a)
    (inputs : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = b p) : Public a m b := by
  have same {p n : Nat} (wk : Apart a.work a.workBytes p n) (out : Apart a.out a.outBytes p n)
      (rd : ∀ q, Within p n q → Readable a q) (q) (h : Within p n q) : m q = b q := by
    apply inputs q (rd q h)
    rintro (⟨w,_⟩|⟨w,_⟩) <;> unfold Within Apart at * <;> omega
  refine ⟨?_,?_,readWordEq he.indexFit (same he.workIndex he.outIndex (fun _ r => .inr (.inr (.inl r)))),
    readWordEq he.countFit (same he.workCount he.outCount (fun _ r => .inr (.inr (.inr (.inl r)))))⟩
  · apply readWordEq he.inputCount
    intro q hq
    exact same he.workInput he.outInput (fun _ r => .inl r) q
      (by have := he.inputRoom;unfold Within at *;omega)
  · apply congrArg Vector.ofFn
    funext i
    unfold byteAt
    rw [same he.workSeed he.outSeed (fun _ r => .inr (.inl r)) _ (inside he.seedFit i.isLt)]

theorem Public.first (h : Public a m b) : start m a = start b a := by rw [start,start,h.size,h.ix,h.count]
theorem Public.last (h : Public a m b) : stop m a = stop b a := by rw [stop,stop,h.size,h.ix,h.count]
theorem Public.span (h : Public a m b) : width m a = width b a := by rw [width,width,h.last,h.first]
theorem Public.nextEq (h : Public a m b) : next m a = next b a := by rw [next,next,h.ix]
theorem Public.mulEq (h : Public a m b) : product m a = product b a := by rw [product,product,h.size,h.nextEq]
theorem Public.choice (h : Public a m b) (j : Nat) : selected m a j = selected b a j := by
  rw [selected,selected,h.seed,h.size,h.first]
theorem Public.layout (h : Public a m b) (he : Entry b a) (l : Layout m a) : Layout b a := by
  refine ⟨he,?_,?_⟩
  · have v := l.valid
    unfold Valid Products at *
    rw [h.ix,h.count,h.size,h.first,h.last] at v
    exact v
  · unfold Enough;rw [← h.span];exact l.enough

end Lantern.Reference.ComputeCommittee
