import LanternProofs.ShuffledPermutationMemory

namespace Lantern.Reference.ShuffledPermutation
open EthLib.Consensus.Shuffle
open ShuffledIndex (prefixIndex seedAt Seed inside packed)
variable {m b f : Memory} {a : Args} {n i k j d p r : Nat} {v : Seed} {q : Address}

def hashArgs (d p : Nat) : Sha256Short.Args := ⟨d,d+72,p⟩

theorem hashEntry (fit : Fits d 80) (align : d%8 = 0) (len : u64At m (d+72) = n)
    (small : n ≤ 40) (pf : Fits p 32) (pa : p%8 = 0)
    (sep : Apart d 40 p 32 ∧ Apart (d+72) 8 p 32) : Sha256Short.entry m (hashArgs d p) := by
  simp only [Sha256Short.entry,Sha256Short.Args.byteCount,hashArgs,len,Fits,Apart]
  unfold Fits at *
  unfold Apart at *
  omega

theorem hashRead (len : u64At m (d+72) = n) (small : n ≤ 40)
    (h : Sha256Short.spec.readable m (hashArgs d p) q) : Within d 80 q :=
  ShuffledIndex.hashRead len small h

theorem hashWrite (h : Sha256Short.spec.writable m (hashArgs d p) q) : Within p 32 q := h

theorem bucketValue (h : seedAt b d = v) (hr : r < 256)
    (last : u64At b (d+32) = r+256*i) (len : u64At b (d+72) = 37)
    (g : Sha256Short.result b (hashArgs d p) j f) :
    seedAt f p = bucketBits v r i := by
  have key := ShuffledIndex.bucketBytes (i := 256*i) h hr (by rw [last,packed];omega)
  rw [← len,show 256*i/256=i by omega] at key
  rw [show bucketBits v r i = EthLib.Cryptography.Hash.Sha256.hash32 (bucketInput v r i) from rfl,← key]
  exact MerkleBranch.heldRoot g.2

theorem packedValue (hi : i < 2^32) (hr : r < 256) :
    (addr i <<< 8 ||| addr r) = addr (r+256*i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega : r < 2^64),
    Nat.mod_eq_of_lt (by omega : r+256*i < 2^64)]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq];omega : i <<< 8 < 2^64),
    ← Nat.shiftLeft_add_eq_or_of_lt (by exact hr : r < 2^8),Nat.shiftLeft_eq]
  omega

theorem Digests.keep (h : Digests a b v r i) (l : Layout m a n) (hi : i ≤ buckets n)
    (same : ∀ q, Within a.work a.workBytes q → f q = b q) : Digests a f v r i := by
  intro k hk
  rw [← h k hk]
  apply MerkleBranch.rootExt
  intro j hj
  have lt : k < buckets n := by omega
  exact congrArg (fun w => (⟨w⟩ : UInt8)) (same _ (l.digestRange lt (inside (l.digestFit lt) hj)))

theorem Digests.step (h : Digests a b v r i) (l : Layout m a n) (hi : i < buckets n)
    (last : seedAt f (digest a i) = bucketBits v r i)
    (same : ∀ q, Within a.work a.workBytes q → ¬Within (digest a i) 32 q → f q = b q) :
    Digests a f v r (i+1) := by
  intro k hk
  by_cases e : k = i
  · subst k;exact last
  rw [← h k (by omega)]
  apply MerkleBranch.rootExt
  intro j hj
  have lt : k < buckets n := by omega
  have z := inside (l.digestFit lt) hj
  exact congrArg (fun w => (⟨w⟩ : UInt8)) (same _ (l.digestRange lt z) (by unfold digest Within at *;omega))

theorem byteRange (l : Layout m a n) (hp : p < n) :
    Fits (a.work+8+p/8) 1 ∧ Within a.work a.workBytes (addr (a.work+8+p/8)) := by
  have fit := l.entry.workFit
  have len := l.enough.1
  unfold buckets at len
  unfold Fits at *
  refine ⟨by omega,?_⟩
  rw [Nat.add_assoc];exact inside fit (by omega)

theorem Digests.get (h : Digests a b v r (buckets n)) (hp : p < n) :
    byteAt b (a.work+8+p/8) = (bucketBits v r (p/256))[p%256/8]'(by omega) := by
  rw [show a.work+8+p/8 = digest a (p/256)+p%256/8 by unfold digest;omega]
  exact ShuffledIndex.readByte (h _ (by unfold buckets;omega)) (by omega)

end Lantern.Reference.ShuffledPermutation
