import LanternReference.DbInit
import LanternProofs.DbSize.Arithmetic

namespace Lantern.Reference.DbInit

open Lantern.Models Lantern.Contract

variable {m f g : Memory} {a : Args} {i x p n v : Nat}

theorem overflow (he : Entry m a) (bad : ¬valid a) : Post m a 4 m := by
  exact ⟨⟨by rw [he.status,ite_eq_right bad],rfl⟩,fun _ _ => rfl⟩

theorem tooSmall (he : Entry m a) (ok : valid a) (short : a.extent < need a) :
    Post m a 1 m := by
  exact ⟨⟨by rw [he.status,ite_eq_left ok,ite_eq_left short],rfl⟩,fun _ _ => rfl⟩

def rootAt (a : Args) := a.slots * 104 + 64
def base (a : Args) := a.db+56
def words (a : Args) := a.roots + a.slots*13 + 1
def bytes (a : Args) := need a - 56

theorem sizes (a : Args) :
    64 ≤ need a ∧ 56+bytes a = need a ∧ 8*words a = bytes a ∧ 0 < words a ∧
    rootAt a ≤ need a := by
  unfold words bytes rootAt need
  change 64 ≤ a.roots*8+a.slots*104+64 ∧ _
  simp only [DbSize.exactSize,DbSize.slotStride,DbSize.rootStride,DbSize.fixedBytes]
  omega

theorem roomRead (he : Entry m a) (step : ∀ q, ¬Writable a q → f q = m q) :
    u64At f a.room = a.slots ∧ u64At f (a.room+8) = a.roots := by
  have hb := he.bounds
  have sep := he.roomApart
  unfold Apart at sep
  rw [← he.slotsEq,← he.rootsEq]
  constructor <;> apply readCongr <;> intro j hj <;> apply step <;>
    unfold Writable Within <;> rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] <;> omega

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

def headerWord (a : Args) : Nat → Nat
  | 8 | 16 => a.first
  | 24 => 64
  | 32 => a.slots
  | 40 => rootAt a
  | _ => a.roots

structure Filled (m : Memory) (a : Args) (i : Nat) (f : Memory) : Prop where
  prior : ∀ j, 8 ≤ j → j%8 = 0 → j+8 ≤ i → HoldsU64 f (a.db+j) (headerWord a j)
  frame : ∀ q, ¬Within (a.db+8) (i-8) q → f q = m q

theorem initial (m : Memory) (a : Args) : Filled m a 8 m :=
  ⟨fun _ _ _ h => by omega, fun _ _ => rfl⟩

theorem Filled.write (h : Filled m a i f) (he : Entry m a) (fit : need a ≤ a.extent)
    (aln : i%8 = 0) (lo : 8 ≤ i) (hi : i+8 ≤ 56) (wr : Write f (a.db+i) (headerWord a i) g) :
    Filled m a (i+8) g := by
  have := sizes a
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

theorem Filled.unchanged (h : Filled m a i f) (fit : need a ≤ a.extent) (hi : i ≤ 56) :
    ∀ q, ¬Writable a q → f q = m q := by
  have := sizes a
  intro q hq
  apply h.frame
  unfold Writable Within at hq
  unfold Within
  omega

structure Cleared (m : Memory) (a : Args) (i : Nat) (f : Memory) : Prop where
  header : Header a f
  clear : ∀ q, Within (base a) i q → f q = 0
  frame : ∀ q, ¬Within (a.db+8) (48+i) q → f q = m q

theorem Filled.ready (h : Filled m a 56 f) (he : Entry m a) : Cleared m a 0 f := by
  have := he.bounds
  have hd := he.header
  refine ⟨?_,fun q hq => by unfold Within at hq;omega,h.frame⟩
  refine ⟨keep (by unfold Fits;omega) ⟨by omega,he.sizeEq⟩ ?_,?_,?_,?_,?_,?_,?_⟩
  · intro q hq;apply h.frame;unfold Within at hq ⊢;omega
  · exact h.prior 8 (by decide) (by decide) (by decide)
  · exact h.prior 16 (by decide) (by decide) (by decide)
  · exact h.prior 24 (by decide) (by decide) (by decide)
  · exact h.prior 32 (by decide) (by decide) (by decide)
  · change HoldsU64 f (a.db+40) (64+a.slots*104)
    rw [Nat.add_comm 64]
    exact h.prior 40 (by decide) (by decide) (by decide)
  · exact h.prior 48 (by decide) (by decide) (by decide)

theorem Cleared.step (h : Cleared m a i f) (he : Entry m a) (fit : need a ≤ a.extent)
    (clear : ∀ q, Within (base a+i) n q → g q = 0)
    (frame : ∀ q, ¬Within (base a+i) n q → g q = f q) :
    Cleared m a (i+n) g := by
  have := he.bounds
  have := sizes a
  unfold base at clear frame
  constructor
  · rcases h.header with ⟨h0,h1,h2,h3,h4,h5,h6⟩
    refine ⟨keep ?_ h0 ?_,keep ?_ h1 ?_,keep ?_ h2 ?_,keep ?_ h3 ?_,keep ?_ h4 ?_,keep ?_ h5 ?_,keep ?_ h6 ?_⟩
    all_goals first | (unfold Fits;omega) | (intro q hq;apply frame;unfold Within at hq ⊢;omega)
  · intro q hq
    by_cases hit : Within (a.db+56+i) n q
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
  have := sizes a
  have frame := h.frame
  rw [show 48+bytes a = need a-8 by omega] at frame
  refine ⟨⟨by rw [he.status,ite_eq_left ok,ite_eq_right (by omega)],?_⟩,?_⟩
  · rw [ite_eq_left rfl]
    exact ⟨DbLayout.wellFormed ok fit,h.header,h.clear,frame⟩
  · intro q hq;apply frame;unfold Writable Within at hq;unfold Within;omega

end Lantern.Reference.DbInit
