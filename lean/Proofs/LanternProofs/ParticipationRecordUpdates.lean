import LanternReference.ParticipationRecordUpdates

namespace Lantern.Reference.ParticipationRecordUpdates
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

variable {m b f : Memory} {a : Args} {i j k n p : Nat}

theorem postError (h : ¬sufficient m a) : Post m a 1 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  rw [result,ite_eq_right h]
  exact ⟨rfl,rfl⟩

def Inside (a : Args) (p n : Nat) := a.state ≤ p ∧ p+n ≤ a.state+a.stateBytes

theorem Inside.fits (h : Inside a p n) (he : Entry m a) : Fits p n := by
  have := he.stateFit
  unfold Fits Inside at *
  omega

theorem Inside.rd (h : Inside a p n) (q : Address) (hq : Within p n q) : Readable a q := by
  unfold Inside Readable Within at *
  omega

theorem Inside.wr (h : Inside a p n) (q : Address) (hq : Within p n q) : Writable a q :=
  Or.inr (h.rd q hq)

theorem Inside.atByte (h : Inside a p n) (he : Entry m a) (hi : i < n) :
    Readable a (addr p + addr i) := by
  rw [← BitVec.ofNat_add]
  apply h.rd
  have := h.fits he
  unfold Fits at this
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem posLe (_he : Entry m a) (hi : i ≤ count m a) : pos m a i ≤ span m a := by
  have mono (k : Nat) (hk : i ≤ k) : pos m a i ≤ pos m a k := by
    induction k with
    | zero => have : i = 0 := by omega
              rw [this];exact Nat.le_refl _
    | succ k ih =>
      by_cases h : i = k+1
      · rw [h];exact Nat.le_refl _
      rw [next]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)
  unfold span
  exact mono _ hi

theorem posInside (he : Entry m a) (hi : i < count m a) : Inside a (curr m a + pos m a i) 8 := by
  have := posLe he (i := i+1) hi
  rw [next] at this
  have := (he.valid i hi).2
  have := he.used
  unfold Inside curr
  omega

theorem spanBound (he : Entry m a) : span m a + 7 < 2^64 := by
  have := he.fixed
  have := he.order
  have := he.used
  have := he.stateFit
  unfold Fits at this
  omega

theorem words (he : Entry m a) : 8*blocks8 (span m a) = span m a := by
  have := he.aligned
  unfold blocks8
  omega

theorem countBound (m : Memory) (a : Args) : count m a < 2^64 := u64At_lt ..

structure Bounds (m : Memory) (a : Args) : Prop where
  beginPrev : a.state + head a.preset + 160 ≤ prev m a
  endPrev : prev m a + 8*blocks8 (span m a) ≤ curr m a
  used : curr m a + 8*blocks8 (span m a) ≤ a.state+a.stateBytes
  lim : a.state+a.stateBytes ≤ 2^64
  apart : Apart a.out 8 a.state a.stateBytes

theorem bounds (he : Entry m a) (hs : sufficient m a) : Bounds m a := by
  have := he.fixed
  have := he.prevAligned
  have := he.currAligned
  have := he.aligned
  have := he.order
  have := he.used
  unfold sufficient at hs
  refine ⟨?_,?_,?_,he.stateFit,he.apart⟩ <;>
    simp only [prev,curr,blocks8] <;> omega

theorem fixedInside (he : Entry m a) {p} (hp : a.state ≤ p ∧ p+8 ≤ a.state+head a.preset+160) :
    Inside a p 8 := by
  have := he.fixed
  have := he.order
  have := he.used
  unfold Inside
  omega

theorem prevInside (h : Bounds m a) (hi : i+n ≤ 8*blocks8 (span m a)) :
    Inside a (prev m a+i) n := by
  rcases h with ⟨_,_,_,_,_⟩
  unfold Inside
  omega

theorem currInside (h : Bounds m a)
    (hi : i+n ≤ 8*blocks8 (span m a)) :
    Inside a (curr m a+i) n := by
  rcases h with ⟨_,_,_,_,_⟩
  unfold Inside
  omega

theorem sameHeader {m' : Memory} (he : Entry m a)
    (h : ∀ q, Readable a q → m q = m' q) :
    prevOff m a = prevOff m' a ∧ currOff m a = currOff m' a ∧
    count m a = count m' a ∧ span m a = span m' a ∧
    ∀ i, i ≤ count m a → pos m a i = pos m' a i := by
  have eq : ∀ p, Inside a p 8 → u64At m p = u64At m' p := by
    intro p hp
    apply GetMaxPayloadGasLimit.u64At_congr
    intro i hi
    apply h
    unfold addr;rw [BitVec.ofNat_add]
    exact hp.atByte he hi
  have c : currOff m a = currOff m' a := eq _ (fixedInside he (by omega))
  have n : count m a = count m' a := eq _ (fixedInside he (by omega))
  have r (i : Nat) (hi : i ≤ count m a) : pos m a i = pos m' a i := by
    induction i with
    | zero => unfold pos; rfl
    | succ i ih =>
      rw [next,next,eq _ (posInside he hi),ih (by omega)]
      unfold curr
      rw [c]
  refine ⟨eq _ (fixedInside he (by omega)),c,n,?_,r⟩
  unfold span
  rw [r _ (Nat.le_refl _),n]

private theorem readLE_inj (m m' : Memory) (a b : Nat) :
    ∀ w, readLE m' a w = readLE m b w → ∀ i < w, m' (addr (a + i)) = m (addr (b + i))
  | 0, _, _, hi => by omega
  | w + 1, heq, i, hi => by
    have ih := readLE_inj m m' (a + 1) (b + 1) w
    have hb1 : (byteAt m' a).toNat < 256 := (byteAt m' a).toBitVec.isLt
    have hb2 : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
    simp only [readLE] at heq
    have hhead : (byteAt m' a).toNat = (byteAt m b).toNat := by omega
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w := by omega
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact congrArg UInt8.toBitVec (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hhead))
    | succ j =>
      have hj := ih htail j (by omega)
      rwa [show a + (j + 1) = (a + 1) + j by omega, show b + (j + 1) = (b + 1) + j by omega]


structure Prefix (m : Memory) (a : Args) (i : Nat) (b : Memory) : Prop where
  first : HoldsU64 b (prevCount a) (count m a)
  second : HoldsU64 b (currCount a) 0
  copied : ∀ x < i, b (addr (prev m a+x)) = m (addr (curr m a+x))
  frame : ∀ q, ¬Within (prevCount a) 8 q → ¬Within (currCount a) 8 q →
    ¬Within (prev m a) i q → b q = m q

theorem preserve {v w} (h : HoldsU64 b p v) (hp : Fits p 8) (sep : Apart p 8 w n)
    (fr : ∀ q, ¬Within w n q → f q = b q) : HoldsU64 f p v := by
  refine ⟨h.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro x hx
  apply fr
  unfold Fits Apart Within at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem start (he : Entry m a) (w : Write m (prevCount a) (count m a) b)
    (v : Write b (currCount a) 0 f) : Prefix m a 0 f := by
  refine ⟨preserve w.holds ?_ ?_ v.frame,v.holds,by simp,?_⟩
  · exact (fixedInside he (by unfold prevCount;omega)).fits he
  · unfold Apart prevCount currCount;omega
  · exact fun q h k _ => (v.frame q k).trans (w.frame q h)

theorem Prefix.source (h : Prefix m a i b) (hs : Bounds m a)
    (hi : i+8 ≤ 8*blocks8 (span m a)) :
    u64At b (curr m a+i) = u64At m (curr m a+i) := by
  rcases hs with ⟨_,_,_,_,_⟩
  apply GetMaxPayloadGasLimit.u64At_congr
  intro x hx
  apply h.frame <;> simp only [Within,prevCount,currCount,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show curr m a+i+x < 2^64 by omega)] <;> omega

theorem Prefix.copy (h : Prefix m a i b) (hs : Bounds m a)
    (hi : i+n ≤ 8*blocks8 (span m a))
    (val : ∀ x < n, f (addr (prev m a+i+x)) = m (addr (curr m a+i+x)))
    (fr : ∀ q, ¬Within (prev m a+i) n q → f q = b q) :
    Prefix m a (i+n) f := by
  rcases hs with ⟨_,_,_,_,_⟩
  refine ⟨preserve h.first ?_ ?_ fr,preserve h.second ?_ ?_ fr,?_,?_⟩
  · unfold Fits prevCount;omega
  · unfold Apart prevCount;omega
  · unfold Fits currCount;omega
  · unfold Apart currCount;omega
  · intro x hx
    by_cases lt : x < i
    · refine (fr _ ?_).trans (h.copied x lt)
      unfold Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    · simpa only [Nat.add_assoc,Nat.add_sub_of_le (show i ≤ x by omega)] using val (x-i) (by omega)
  · intro q l r d
    unfold Within at *
    exact (fr q (by omega)).trans (h.frame q l r (by unfold Within;omega))

theorem Prefix.copyWord (h : Prefix m a i b) (hs : Bounds m a)
    (hi : i+8 ≤ 8*blocks8 (span m a))
    (w : Write b (prev m a+i) (u64At b (curr m a+i)) f) : Prefix m a (i+8) f :=
  h.copy hs hi (readLE_inj m f _ _ 8 (w.holds.2.trans (h.source hs hi))) w.frame

theorem rollback {status : Nat} (h : result m a status f) (bad : status ≠ 0) :
    ∀ q, Readable a q → f q = m q := by
  unfold result at h
  split at h
  · exact (bad h.1).elim
  · exact fun q _ => congrFun h.2 q

theorem Prefix.finish (h : Prefix m a i b) (he : Entry m a) (hs : sufficient m a)
    (hi : i = span m a) (w : Write b a.out 0 f) : Post m a 0 f := by
  rcases bounds he hs with ⟨_,_,_,_,ha⟩
  have := words he
  unfold Apart at ha
  have fr : ∀ q, ¬changed m a q → f q = m q := by
    intro q hq
    unfold changed Within at hq
    refine (w.frame _ ?_).trans (h.frame q ?_ ?_ ?_) <;> unfold Within <;> omega
  constructor
  · rw [result,ite_eq_left hs]
    have first := preserve h.first (by unfold Fits prevCount;omega)
      (by unfold Apart prevCount;omega) w.frame
    have second := preserve h.second (by unfold Fits currCount;omega)
      (by unfold Apart currCount;omega) w.frame
    have copy : bytes f (prev m a) (span m a) = bytes m (curr m a) (span m a) := by
      apply Array.ext (by simp [bytes])
      intro x hx _
      simp only [bytes,Array.size_ofFn] at hx
      simp only [bytes,Array.getElem_ofFn,byteAt]
      rw [w.frame _ (by unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega),
        h.copied x (by omega)]
    exact ⟨rfl,w.holds,first,second,copy,agrees first second copy,fr⟩
  · intro q hq
    apply fr
    simp only [Writable,Readable,changed,prevCount,currCount,Within] at *
    omega

end Lantern.Reference.ParticipationRecordUpdates
