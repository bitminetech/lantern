import LanternProofs.MerkleRoot

namespace Lantern.Reference.MerkleRoot
open ForkDataRoot (Wrote)
variable {m b c d f : Memory} {a : Args} {p q n i : Nat}

def Args.branch (a : Args) := a.tree+8
def Args.leaf (a : Args) := a.zeros
def Args.index (a : Args) := a.tree
def Args.z (a : Args) (p : Nat) := a.zeros + (p-a.branch)
theorem Entry.leafFit (he : Entry m a) : Fits a.leaf 32 := by
  have := he.zerosFit
  unfold Args.leaf Fits at *
  omega

theorem Entry.indexFit (he : Entry m a) : Fits a.index 8 := by
  have := he.treeFit
  unfold Args.index Fits at *
  omega

theorem Entry.leafRead (_he : Entry m a) (z : Address) (hz : Within a.leaf 32 z) :
    Readable a z := .inr (.inl (by unfold Args.leaf Within at *;omega))

theorem Entry.indexRead (_he : Entry m a) (z : Address) (hz : Within a.index 8 z) :
    Readable a z := .inl (by unfold Args.index Within at *;omega)

theorem Entry.idxLt (he : Entry m a) : a.position < 2^64 := by
  rw [← he.indexValue]; exact ComputeForkVersion.u64At_lt _ _

theorem zNext (h : a.branch ≤ p) : a.z (p+32) = a.z p + 32 := by
  unfold Args.z;omega

structure Four (m f : Memory) (p x y z w : Nat) : Prop where
  frame : ∀ j, ¬Within p 32 j → f j = m j
  first : u64At f p = x
  second : u64At f (p+8) = y
  third : u64At f (p+16) = z
  fourth : u64At f (p+24) = w

theorem four {x y z w : Nat} (fit : Fits p 32)
    (h0 : Wrote m b p 8 x) (h1 : Wrote b c (p+8) 8 y)
    (h2 : Wrote c d (p+16) 8 z) (h3 : Wrote d f (p+24) 8 w) :
    Four m f p x y z w := by
  unfold Fits at fit
  refine ⟨fun j hj => ?_,?_,?_,?_,h3.value⟩
  · unfold Within at hj
    rw [h3.frame j (by unfold Within;omega),h2.frame j (by unfold Within;omega),
      h1.frame j (by unfold Within;omega),h0.frame j (by unfold Within;omega)]
  · refine (readWordEq (b := f) (c := b) (p := p) (by unfold Fits;omega) ?_).trans h0.value
    intro j hj
    unfold Within at hj
    rw [h3.frame j (by unfold Within;omega),h2.frame j (by unfold Within;omega),
      h1.frame j (by unfold Within;omega)]
  · refine (readWordEq (b := f) (c := c) (p := p+8) (by unfold Fits;omega) ?_).trans h1.value
    intro j hj
    unfold Within at hj
    rw [h3.frame j (by unfold Within;omega),h2.frame j (by unfold Within;omega)]
  · refine (readWordEq (b := f) (c := d) (p := p+16) (by unfold Fits;omega) ?_).trans h2.value
    intro j hj
    exact h3.frame j (by unfold Within at *;omega)

theorem Four.padded (h : Four m f p n 0 0 0) (hn : n < 2^64) :
    rootAt f p = countBytes n := by
  apply Vector.ext
  intro j hj
  simp only [rootAt,E1Hash2.rootAt,countBytes,EthLib.Base.ByteOrder.toLE,Vector.getElem_ofFn]
  by_cases low : j < 8
  · rw [← GetSeed.byteAt_eq_readLE_shift _ _ 8 _ low,show readLE f p 8 = n from h.first]
  have high : n >>> (8*j) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [high]
  have zero (k : Nat) (val : u64At f (p+k) = 0) (l : k ≤ j) (u : j < k+8) :
      byteAt f (p+j) = UInt8.ofNat 0 := by
    rw [show p+j = p+k+(j-k) by omega,← GetSeed.byteAt_eq_readLE_shift _ _ 8 _ (by omega),
      show readLE f (p+k) 8 = 0 from val,Nat.zero_shiftRight]
  by_cases h16 : j < 16
  · exact zero 8 h.second (by omega) h16
  by_cases h24 : j < 24
  · exact zero 16 h.third (by omega) h24
  exact zero 24 h.fourth (by omega) hj

theorem preserveRoot (fit : Fits p 32) (same : ∀ j, Within p 32 j → b j = m j) :
    rootAt b p = rootAt m p :=
  rootExt fun _ hj => congrArg UInt8.ofBitVec (same _ (inside fit hj))

end Lantern.Reference.MerkleRoot
