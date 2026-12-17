import LanternReference.SeenInit
import LanternProofs.SeenSize.Arithmetic

namespace Lantern.Reference.SeenInit

open Lantern.Models Lantern.Contract

variable {m f g : Memory} {a : Args} {i x p n v : Nat}

open Lantern.Proofs.SeenSize (Exit exitFor loopCount loopCount_spec)

def exit (a : Args) := exitFor false a.keys a.bits a.blocks a.headers a.roots
def base (a : Args) := a.seen+112
def bytes (a : Args) := a.extent-112
def words (a : Args) := bytes a / 8
def tail (a : Args) := bytes a % 8

theorem exit_ok (a : Args) : exit a = .success ↔ valid a :=
  Lantern.Proofs.SeenSize.exitSuccess_iff false ..

theorem reject (he : Entry m a) (bad : ¬valid a ∨ a.extent < need a) : Post m a 1 m := by
  refine ⟨⟨?_,rfl⟩,fun _ _ => rfl⟩
  rw [he.status]
  by_cases ok : valid a
  · rw [ite_eq_left ok,ite_eq_left (bad.resolve_left (fun h => h ok))]
  · rw [ite_eq_right ok]

theorem parts (a : Args) :
    0 < SeenSize.indexSlots a.keys ∧ 2*a.keys ≤ SeenSize.indexSlots a.keys ∧
    112 + SeenSize.indexSlots a.keys*4 ≤ keysAt a ∧ keysAt a ≤ bitsAt a ∧
    bitsAt a ≤ blocksAt a ∧ blocksAt a ≤ rootsAt a ∧ rootsAt a ≤ headersAt a ∧
    headersAt a + a.headers = need a ∧ 120 ≤ need a := by
  have lo := Nat.le_nextPowerOfTwo (2*a.keys)
  have nonzero : 0 < SeenSize.indexSlots a.keys := by
    obtain ⟨k,h⟩ := Nat.isPowerOfTwo_nextPowerOfTwo (2*a.keys)
    unfold SeenSize.indexSlots
    rw [h]; exact Nat.pow_pos (by decide)
  change 2*a.keys ≤ SeenSize.indexSlots a.keys at lo
  simp only [headersAt,rootsAt,blocksAt,bitsAt,keysAt,need,SeenSize.exactSize,SeenSize.indexBytes,
    roundUp8,SeenSize.fixedBytes,SeenSize.indexStride,SeenSize.keyStride,SeenSize.bitsStride,
    SeenSize.blockStride,SeenSize.rootStride]
  omega

theorem sizes (fit : need a ≤ a.extent) :
    112+bytes a = a.extent ∧ 8*words a + tail a = bytes a ∧ 0 < words a ∧ tail a < 8 ∧
    120 ≤ a.extent := by
  have := parts a
  unfold words tail bytes
  omega

theorem formed (ok : valid a) (fit : need a ≤ a.extent) : wellFormed a := by
  have := parts a
  refine ⟨ok.1,this.2.1,this.1,this.2.2.1,?_⟩
  simp only [headersAt,rootsAt,blocksAt,bitsAt,keysAt,SeenSize.indexBytes,roundUp8,SeenSize.indexStride,
    need, SeenSize.exactSize,SeenSize.fixedBytes,SeenSize.keyStride,SeenSize.bitsStride,
    SeenSize.blockStride,SeenSize.rootStride] at fit ⊢
  omega

private theorem keep (hf : Fits p 8) (h : HoldsU64 f p v) (eq : ∀ q, Within p 8 q → g q = f q) :
    HoldsU64 g p v := by
  refine ⟨h.1,Eq.trans ?_ h.2⟩
  apply readCongr
  intro j hj
  apply eq
  unfold Fits at hf
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

structure Filled (m : Memory) (a : Args) (i : Nat) (f : Memory) : Prop where
  prior : ∀ j, 8 ≤ j → j%8 = 0 → j+8 ≤ i → HoldsU64 f (a.seen+j) (headerWord a j)
  frame : ∀ q, ¬Within (a.seen+8) (i-8) q → f q = m q

theorem initial (m : Memory) (a : Args) : Filled m a 8 m :=
  ⟨fun _ _ _ h => by omega, fun _ _ => rfl⟩

theorem Filled.write (h : Filled m a i f) (he : Entry m a) (fit : need a ≤ a.extent)
    (aln : i%8 = 0) (lo : 8 ≤ i) (hi : i+8 ≤ 112) (wr : Write f (a.seen+i) (headerWord a i) g) :
    Filled m a (i+8) g := by
  have := sizes fit
  have := he.bounds
  constructor
  · intro j hj al ht
    by_cases last : j = i
    · subst j;exact wr.holds
    · apply keep (by unfold Fits;omega) (h.prior j hj al (by omega))
      intro q hq
      apply wr.frame
      unfold Within at hq ⊢
      omega
  · intro q hq
    exact (wr.frame q (by unfold Within at *;omega)).trans (h.frame q (by unfold Within at *;omega))

structure Cleared (m : Memory) (a : Args) (i : Nat) (f : Memory) : Prop where
  header : Header a f
  clear : ∀ q, Within (base a) i q → f q = 0
  frame : ∀ q, ¬Within (a.seen+8) (104+i) q → f q = m q

theorem Filled.ready (h : Filled m a 112 f) (he : Entry m a) (fit : need a ≤ a.extent) :
    Cleared m a 0 f := by
  have := he.bounds
  have := sizes fit
  refine ⟨?_,fun q hq => by unfold Within at hq;omega,h.frame⟩
  intro j hj hlim
  by_cases hz : j = 0
  · subst j
    apply keep (by unfold Fits;omega) (show HoldsU64 m a.seen a.extent from ⟨by omega,he.sizeEq⟩)
    intro q hq;apply h.frame;unfold Within at hq ⊢;omega
  · exact h.prior j (by omega) hj hlim

theorem Cleared.step (h : Cleared m a i f) (he : Entry m a) (fit : need a ≤ a.extent)
    (clear : ∀ q, Within (base a+i) n q → g q = 0)
    (frame : ∀ q, ¬Within (base a+i) n q → g q = f q) :
    Cleared m a (i+n) g := by
  have := he.bounds
  have := sizes fit
  unfold base at clear frame
  constructor
  · intro j hj hlim
    apply keep (by unfold Fits;omega) (h.header j hj hlim)
    intro q hq
    apply frame
    unfold Within at hq ⊢
    omega
  · intro q hq
    by_cases hit : Within (a.seen+112+i) n q
    · exact clear q hit
    rw [frame q hit]
    apply h.clear
    unfold base Within at hq ⊢
    unfold Within at hit
    omega
  · intro q hq
    exact (frame q (by unfold Within at hq ⊢;omega)).trans (h.frame q (by unfold Within at hq ⊢;omega))

private theorem readZero (hz : readLE f p n = 0) (k : Nat) (hk : k < n) : f (addr (p+k)) = 0 := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    rw [readLE] at hz
    cases k with
    | zero =>
      have h : (byteAt f p).toNat = 0 := by omega
      exact BitVec.eq_of_toNat_eq h
    | succ k =>
      rw [show p+(k+1) = p+1+k by omega]
      exact ih (by omega) _ (by omega)

theorem Cleared.word (h : Cleared m a i f) (he : Entry m a) (fit : need a ≤ a.extent)
    (wr : Write f (base a+i) 0 g) : Cleared m a (i+8) g := by
  refine h.step he fit ?_ wr.frame
  intro q hq
  unfold Within at hq
  have hs := readZero (n := 8) wr.holds.2 (q.toNat-(base a+i)) (by omega)
  rw [Nat.add_sub_of_le hq.1,show addr q.toNat = q by simp [addr]] at hs
  exact hs

theorem Cleared.done (h : Cleared m a (bytes a) f) (he : Entry m a)
    (ok : valid a) (fit : need a ≤ a.extent) : Post m a 0 f := by
  have := sizes fit
  refine ⟨⟨by rw [he.status,ite_eq_left ok,ite_eq_right (by omega)],?_⟩,?_⟩
  · rw [ite_eq_left rfl]
    exact ⟨formed ok fit,h.header,h.clear,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro q hq;apply h.frame;unfold Writable Within at hq;unfold Within;omega

end Lantern.Reference.SeenInit
