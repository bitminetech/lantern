import LanternReference.ComputeDomain
import LanternProofs.ForkDataRoot

namespace Lantern.Reference.ComputeDomain
open Lantern.Contract Lantern.Models EthLib.Consensus
open ForkDataRoot (Wrote)
set_option maxHeartbeats 600000

variable {a : Args} {m b f t : Memory} {i j k d p n : Nat} {q : Address}

theorem inside (fit : Fits p n) (hi : i < n) : Within p n (addr (p+i)) := by
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem apart (x : Fits p n) (y : Fits d k) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ q, Within p n q → ¬Within d k q) : Apart p n d k := by
  unfold Fits at *
  have z := h (addr (max p d))
  unfold Within at z
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at z
  unfold Apart
  omega

theorem readFork (a : Args) (d : Nat) {q : Address}
    (h : ForkDataRoot.Readable (fork a d) q) : Readable a q := Or.inr h

theorem writeFork (a : Args) (d : Nat) {q : Address}
    (h : ForkDataRoot.Writable (fork a d) q) : Writable a q ∨ Within d 32 q :=
  h.imp Or.inl id

/-- The word at the head of scratch is read before the call. The caller's
own frame contains the temporary root and is outside every argument. -/
structure Prepared (a : Args) (m b : Memory) (d : Nat) : Prop where
  fit : Fits d 32
  aligned : d%8 = 0
  separate : ∀ q, Within d 32 q → ¬Readable a q
  inputs : ∀ q, Readable a q → b q = m q

theorem Prepared.entry (h : Prepared a m b d) (he : Entry m a) :
    ForkDataRoot.Entry b (fork a d) := by
  refine ⟨he.versionFit,he.genesisFit,he.workFit,h.fit,he.versionAlign,he.genesisAlign,he.workAlign,
    h.aligned,he.workVersion,he.workGenesis,?_,?_,?_,he.header,?_⟩
  · exact apart he.workFit h.fit (Nat.lt_of_lt_of_le (by decide : 0 < 8) he.header) (by decide) (fun q hw hd => h.separate q hd (.inr (.inr (.inr hw))))
  · exact apart h.fit he.versionFit (by decide) (by decide) (fun q hd hv => h.separate q hd (.inr (.inl hv)))
  · exact apart h.fit he.genesisFit (by decide) (by decide) (fun q hd hg => h.separate q hd (.inr (.inr (.inl hg))))
  · refine Eq.trans (GetMaxPayloadGasLimit.readLE_congr (m₂ := m) ?_) he.count
    intro i hi
    exact h.inputs _ (.inr (.inr (.inr (inside he.workFit (Nat.lt_of_lt_of_le hi he.header)))))

theorem Prepared.version (h : Prepared a m b d) (he : Entry m a) :
    ForkDataRoot.versionAt b (fork a d) = ForkDataRoot.versionAt m (fork a d) := by
  apply Vector.ext
  intro i hi
  simp only [ForkDataRoot.versionAt,Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (h.inputs _ (.inr (.inl (inside he.versionFit hi))))

theorem Prepared.genesis (h : Prepared a m b d) (he : Entry m a) :
    ForkDataRoot.genesisAt b (fork a d) = ForkDataRoot.genesisAt m (fork a d) := by
  apply Vector.ext
  intro i hi
  simp only [ForkDataRoot.genesisAt,E1Hash2.rootAt,Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (h.inputs _ (.inr (.inr (.inl (inside he.genesisFit hi)))))

def Digest (m : Memory) (a : Args) (d : Nat) (t : Memory) :=
  ∃ r, computeForkDataRoot (ForkDataRoot.versionAt m (fork a d))
      (ForkDataRoot.genesisAt m (fork a d)) = .ok r ∧ HoldsBytes t d ⟨r.toArray⟩

theorem Prepared.success (h : Prepared a m b d) (he : Entry m a)
    (g : ForkDataRoot.result b (fork a d) k t) (space : required ≤ a.capacity) :
    k = 0 ∧ Digest m a d t := by
  rw [ForkDataRoot.result,ite_eq_left (show ForkDataRoot.required ≤ (fork a d).capacity from space),
    h.version he,h.genesis he] at g
  exact g

theorem failure (g : ForkDataRoot.result b (fork a d) k t) (short : ¬required ≤ a.capacity) :
    k = 1 ∧ t = b := by
  rw [ForkDataRoot.result,ite_eq_right (show ¬ForkDataRoot.required ≤ (fork a d).capacity from short)] at g
  exact g

theorem Entry.kindSafe (he : Entry m a) (hq : Within a.kind 4 q) : ¬Writable a q := by
  have := he.outKind
  have wk := he.workKind
  unfold Writable
  unfold Apart Within at *
  omega

/-- On return from ForkDataRoot, copy the type and 28 digest bytes. The
source of each copy stays readable even after earlier output writes. -/
def source (m : Memory) (a : Args) (d : Nat) (t : Memory) (i : Nat) :=
  if i < 4 then byteAt m (a.kind+i) else byteAt t (d+(i-4))

structure Copied (a : Args) (m : Memory) (d : Nat) (t b : Memory) (i : Nat) : Prop where
  bytes : ∀ j < i, byteAt b (a.out+j) = source m a d t j
  outside : ∀ q, ¬Within a.out i q → b q = t q

theorem beginCopy (a : Args) (m : Memory) (d : Nat) (t : Memory) : Copied a m d t t 0 :=
  ⟨fun _ h => False.elim (by omega),fun _ _ => rfl⟩

theorem Copied.next (h : Copied a m d t b i) (he : Entry m a) (hi : i+n ≤ 32)
    (w : Wrote b f (a.out+i) n k) (ok : ∀ j < n, UInt8.ofNat (k >>> (8*j)) = source m a d t (i+j)) :
    Copied a m d t f (i+n) := by
  have fit := he.outFit
  unfold Fits at fit
  constructor
  · intro j hj
    by_cases prev : j < i
    · rw [← h.bytes j prev]
      exact congrArg UInt8.ofBitVec (w.frame _ (by
        unfold Within
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega))
    · have eq := ok (j-i) (by omega)
      rw [← w.value, GetSeed.byteAt_eq_readLE_shift _ _ _ _ (by omega),
        show a.out+i+(j-i) = a.out+j by omega, Nat.add_sub_cancel' (by omega : i ≤ j)] at eq
      exact eq
  · intro q hq
    unfold Within at hq
    exact (w.frame q (by unfold Within;omega)).trans (h.outside q (by unfold Within;omega))

theorem copyKind (he : Entry m a) (w : Wrote t f a.out 4 (u32At m a.kind)) :
    Copied a m d t f 4 := by
  apply (beginCopy a m d t).next he (by decide : 0+4 ≤ 32) w
  intro j hj
  rw [Nat.zero_add,source,ite_eq_left hj]
  exact GetSeed.byteAt_eq_readLE_shift _ _ _ _ hj

theorem Copied.chunk (h : Copied a m d t b i) (he : Entry m a) (hf : Fits d 32)
    (sep : Apart d 32 a.out 32) (lo : 4 ≤ i) (hi : i+n ≤ 32)
    (w : Wrote b f (a.out+i) n (readLE b (d+(i-4)) n)) : Copied a m d t f (i+n) := by
  apply h.next he hi w
  intro j hj
  rw [GetSeed.byteAt_eq_readLE_shift _ _ _ _ hj,source,ite_eq_right (by omega),
    show d+(i-4)+j = d+(i+j-4) by omega]
  apply congrArg UInt8.ofBitVec
  apply h.outside
  have := inside (i := i+j-4) hf (by omega)
  unfold Apart at sep
  unfold Within at *
  omega

theorem Copied.done (h : Copied a m d t b 32) (space : required ≤ a.capacity) (digest : Digest m a d t) :
    result m a 0 b := by
  obtain ⟨r,hr,hm⟩ := digest
  rw [result,ite_eq_left space]
  refine ⟨rfl,assemble m a r,fun cfg => domainFromRoot cfg d hr,?_⟩
  intro j
  have hj : j.val < 32 := by simpa [ByteArray.size] using j.isLt
  rw [h.bytes _ hj]
  change source m a d t j.val = (assemble m a r)[j.val]'hj
  simp only [source,assemble,Vector.getElem_ofFn]
  split
  · simp [GetSeed.domainTypeAt]
  · exact hm ⟨j.val-4,by simp [ByteArray.size];omega⟩

end Lantern.Reference.ComputeDomain
