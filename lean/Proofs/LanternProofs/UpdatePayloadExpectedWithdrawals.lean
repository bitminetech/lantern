import LanternReference.UpdatePayloadExpectedWithdrawals

namespace Lantern.Reference.UpdatePayloadExpectedWithdrawals
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

variable {m b f : Memory} {a : Args} {i j k n p : Nat}

theorem postError (h : ¬sufficient m a) : Post m a 1 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  rw [result,ite_eq_right h]
  exact ⟨rfl,rfl⟩

def Mutable (a : Args) (p n : Nat) := a.state ≤ p ∧ p+n ≤ a.state+a.stateBytes
def Inside (a : Args) (p n : Nat) :=
  Mutable a p n ∨ (a.list ≤ p ∧ p+n ≤ a.list+a.listBytes)

theorem Mutable.inside (h : Mutable a p n) : Inside a p n := .inl h
theorem Mutable.wr (h : Mutable a p n) (q : Address) (hq : Within p n q) : Writable a q := by
  unfold Mutable Writable Within at *
  omega

theorem Inside.fits (h : Inside a p n) (he : Entry m a) : Fits p n := by
  have := he.stateFit
  have := he.listFit
  unfold Fits Inside Mutable at *
  omega

theorem Inside.rd (h : Inside a p n) (q : Address) (hq : Within p n q) : Readable a q := by
  unfold Inside Mutable Readable Within at *
  omega

theorem Inside.atByte (h : Inside a p n) (he : Entry m a) (hi : i < n) :
    Readable a (addr p + addr i) := by
  rw [← BitVec.ofNat_add]
  apply h.rd
  have := h.fits he
  unfold Fits at this
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Mutable.fits (h : Mutable a p n) (he : Entry m a) : Fits p n := h.inside.fits he

theorem Mutable.atByte (h : Mutable a p n) (he : Entry m a) (hi : i < n) :
    Writable a (addr p + addr i) := by
  rw [← BitVec.ofNat_add]
  apply h.wr
  have := h.fits he
  unfold Fits at this
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem aligned (m : Memory) (a : Args) : span m a % 8 = 0 := by unfold span;omega

theorem spanBound (he : Entry m a) : span m a + 7 < 2^64 := by
  have := he.used
  have := he.listFit
  unfold Fits at this
  omega

theorem words (_he : Entry m a) : 8*blocks8 (span m a) = span m a := by
  unfold blocks8 span
  omega

theorem countBound (m : Memory) (a : Args) : count m a < 2^64 := u64At_lt ..

theorem header (he : Entry m a) : head a.preset + 16 ≤ prevOff m a := by
  refine Nat.le_trans ?_ he.fixed
  cases a.preset <;> decide

structure Bounds (m : Memory) (a : Args) : Prop where
  beginPrev : a.state + head a.preset + 16 ≤ prev m a
  endPrev : prev m a + 8*blocks8 (span m a) ≤ a.state+a.stateBytes
  used : curr a + 8*blocks8 (span m a) ≤ a.list+a.listBytes
  lim : a.state+a.stateBytes ≤ 2^64
  listLim : a.list+a.listBytes ≤ 2^64
  apart : Apart a.list a.listBytes a.state a.stateBytes

theorem bounds (he : Entry m a) (hs : sufficient m a) : Bounds m a := by
  have := header he
  have := he.order
  have := he.size
  have := he.used
  have := words he
  unfold sufficient at hs
  refine ⟨?_,?_,?_,he.stateFit,he.listFit,he.apart⟩ <;> simp only [prev,curr] <;> omega

theorem fixedInside (he : Entry m a) {p} (hp : a.state ≤ p ∧ p+8 ≤ a.state+head a.preset+16) :
    Mutable a p 8 := by
  have := header he
  have := he.order
  have := he.size
  unfold Mutable
  omega

theorem countInside (he : Entry m a) : Inside a (a.list+16) 8 := by
  have := he.used
  right
  omega

theorem prevInside (h : Bounds m a) (hi : i+n ≤ 8*blocks8 (span m a)) :
    Mutable a (prev m a+i) n := by
  have := h.beginPrev
  have := h.endPrev
  unfold Mutable
  omega

theorem currInside (h : Bounds m a)
    (hi : i+n ≤ 8*blocks8 (span m a)) :
    Inside a (curr a+i) n := by
  have := h.used
  right
  unfold curr at *
  omega

theorem sameHeader {m' : Memory} (he : Entry m a)
    (h : ∀ q, Readable a q → m q = m' q) :
    prevOff m a = prevOff m' a ∧ capacityAt m a = capacityAt m' a ∧
    count m a = count m' a ∧ span m a = span m' a := by
  have eq : ∀ p, Inside a p 8 → u64At m p = u64At m' p := by
    intro p hp
    apply GetMaxPayloadGasLimit.u64At_congr
    intro i hi
    apply h
    unfold addr;rw [BitVec.ofNat_add]
    exact hp.atByte he hi
  have n : count m a = count m' a := eq _ (countInside he)
  refine ⟨eq _ (fixedInside he (by omega)).inside,eq _ (fixedInside he (by omega)).inside,n,?_⟩
  unfold span
  rw [n]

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
  copied : ∀ x < i, b (addr (prev m a+x)) = m (addr (curr a+x))
  frame : ∀ q, ¬Within (prevCount a) 8 q → ¬Within (prev m a) i q → b q = m q

theorem preserve {v w} (h : HoldsU64 b p v) (hp : Fits p 8) (sep : Apart p 8 w n)
    (fr : ∀ q, ¬Within w n q → f q = b q) : HoldsU64 f p v := by
  refine ⟨h.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro x hx
  apply fr
  unfold Fits Apart Within at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem start (w : Write m (prevCount a) (count m a) b) : Prefix m a 0 b :=
  ⟨w.holds,by simp,fun q h _ => w.frame q h⟩

theorem Prefix.source (h : Prefix m a i b) (hs : Bounds m a)
    (hi : i+8 ≤ 8*blocks8 (span m a)) :
    u64At b (curr a+i) = u64At m (curr a+i) := by
  rcases hs with ⟨_,_,_,_,_,ha⟩
  unfold Apart at ha
  have hc : a.list ≤ curr a := Nat.le_add_right ..
  apply GetMaxPayloadGasLimit.u64At_congr
  intro x hx
  apply h.frame <;> simp only [Within,prevCount,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show curr a+i+x < 2^64 by omega)] <;> omega

theorem Prefix.copy (h : Prefix m a i b) (hs : Bounds m a)
    (hi : i+n ≤ 8*blocks8 (span m a))
    (val : ∀ x < n, f (addr (prev m a+i+x)) = m (addr (curr a+i+x)))
    (fr : ∀ q, ¬Within (prev m a+i) n q → f q = b q) :
    Prefix m a (i+n) f := by
  rcases hs with ⟨_,_,_,_,_,ha⟩
  unfold Apart at ha
  have hc : a.list ≤ curr a := Nat.le_add_right ..
  refine ⟨preserve h.first ?_ ?_ fr,?_,?_⟩
  · unfold Fits prevCount;omega
  · unfold Apart prevCount;omega
  · intro x hx
    by_cases lt : x < i
    · refine (fr _ ?_).trans (h.copied x lt)
      unfold Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    · simpa only [Nat.add_assoc,Nat.add_sub_of_le (show i ≤ x by omega)] using val (x-i) (by omega)
  · intro q l d
    unfold Within at *
    exact (fr q (by omega)).trans (h.frame q l (by unfold Within;omega))

theorem Prefix.copyWord (h : Prefix m a i b) (hs : Bounds m a)
    (hi : i+8 ≤ 8*blocks8 (span m a))
    (w : Write b (prev m a+i) (u64At b (curr a+i)) f) : Prefix m a (i+8) f :=
  h.copy hs hi (readLE_inj m f _ _ 8 (w.holds.2.trans (h.source hs hi))) w.frame

theorem rollback {status : Nat} (h : result m a status f) (bad : status ≠ 0) :
    ∀ q, Writable a q → f q = m q := by
  unfold result at h
  split at h
  · exact (bad h.1).elim
  · exact fun q _ => congrFun h.2 q

theorem Prefix.rowsEq (h : Prefix m a i b) (hi : i = span m a) :
    rows b (prev m a) (count m a) = rows m (curr a) (count m a) := by
  unfold span at hi
  apply Array.ext (by simp [rows])
  intro j hj _
  simp only [rows,Array.size_ofFn] at hj
  have byte (k : Nat) (hk : k < 48) :
      b (addr (prev m a+j*48+k)) = m (addr (curr a+j*48+k)) := by
    rw [Nat.add_assoc,Nat.add_assoc (curr a)]
    exact h.copied _ (by omega)
  have word (k : Nat) (hk : k+8 ≤ 48) :
      u64At b (prev m a+j*48+k) = u64At m (curr a+j*48+k) := by
    apply WithdrawalAppend.readCongr
    intro x hx
    simpa only [Nat.add_assoc] using byte (k+x) (by omega)
  have address : WithdrawalAppend.addressAt b (prev m a+j*48+16) =
      WithdrawalAppend.addressAt m (curr a+j*48+16) := by
    unfold WithdrawalAppend.addressAt
    congr 1
    funext x
    simpa only [byteAt,Nat.add_assoc] using congrArg UInt8.ofBitVec (byte (16+x.val) (by omega))
  simp only [rows,Array.getElem_ofFn,WithdrawalAppend.withdrawalAt,
    show u64At b (prev m a+j*48) = u64At m (curr a+j*48) from word 0 (by decide),
    word 8 (by decide),word 40 (by decide),address]

theorem Prefix.finish (h : Prefix m a i b) (he : Entry m a) (hs : sufficient m a)
    (hi : i = span m a) : Post m a 0 b := by
  have lim := (bounds he hs).endPrev
  have low := (bounds he hs).beginPrev
  have := words he
  have fr : ∀ q, ¬changed m a q → b q = m q := by
    intro q hq
    unfold changed at hq
    exact h.frame q (fun e => hq (.inl e)) (hi.symm ▸ fun e => hq (.inr e))
  constructor
  · rw [result,ite_eq_left hs]
    refine ⟨rfl,h.first,hi ▸ h.copied,?_,fr⟩
    intro s
    have hw : (rows m (curr a) (count m a)).size ≤
        (toEthLibPreset a.preset).MAX_WITHDRAWALS_PER_PAYLOAD.toNat := by
      simpa only [rows,Array.size_ofFn] using he.bound
    unfold ref EthLib.Consensus.updatePayloadExpectedWithdrawals
    rw [dite_eq_left hw]
    exact ⟨_,rfl,(h.rowsEq hi).symm⟩
  · intro q hq
    apply fr
    simp only [Writable,changed,prevCount,Within] at *
    omega

end Lantern.Reference.UpdatePayloadExpectedWithdrawals
