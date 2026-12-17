import LanternReference.SetOrAppendList

namespace Lantern.Reference.SetOrAppendList

open Lantern.Contract Lantern.Models
open EthLib.Consensus EthLib.Serialization.Ssz
export AppendPendingDeposit (eqBytes readCongr)

set_option maxHeartbeats 1000000

variable {a : Args} {m f n : Memory} {i len : Nat} {q : Address}

theorem Entry.bounds (h : Entry m a) :
    a.state + a.extent ≤ 2^64 ∧ 8 ≤ a.field ∧ a.field+16 ≤ a.start ∧
    a.nextField+8 ≤ a.start ∧ a.start ≤ offset a ∧ offset a ≤ a.stop ∧
    a.stop ≤ a.extent ∧ 0 < a.stride ∧ a.count < 2^64 - 1 := by
  have hs := h.shape
  have hp := h.afterSize
  have hf := h.fixed
  have he := h.stateFit
  have hl := h.live
  have hi := h.fits
  have le := Nat.mul_le_mul_right a.stride h.position
  have cl := Nat.mul_le_mul_left a.count (show 1 ≤ a.stride by omega)
  rw [Nat.mul_one] at cl
  exact ⟨he,hp,hf,h.nextFixed,by unfold offset;omega,by unfold offset;omega,
    hi,by omega,by unfold Fits at he;omega⟩

theorem Entry.enough (h : Entry m a) (ok : sufficient a) :
    offset a + a.stride ≤ a.stop := by
  rcases ok with ne | ⟨_,space⟩
  · have i := h.position
    have le := Nat.mul_le_mul_right a.stride (show a.pos+1 ≤ a.count by omega)
    rw [Nat.add_mul,Nat.one_mul] at le
    have := h.live
    unfold offset
    omega
  · have := h.bounds
    unfold room at space
    omega

theorem Entry.dstFit (he : Entry m a) (ok : sufficient a) : Fits (dst a) a.stride := by
  have := he.bounds
  have := he.enough ok
  unfold Fits dst
  omega

theorem Entry.written (he : Entry m a) (hw : Writable a q) : Within a.state a.extent q := by
  have := he.bounds
  have := he.enough hw.1
  unfold Writable Within header dst at *
  omega

theorem offsetWrite (ok : sufficient a) (hi : i+len ≤ a.stride)
    (w : Within (dst a+i) len q) : Writable a q :=
  ⟨ok, Or.inr (by unfold Within at *;omega)⟩

theorem Entry.roomEq (he : Entry m a) : addr a.stop - addr (offset a) = addr (room a) := by
  have eq : room a + offset a = a.stop := Nat.sub_add_cancel he.bounds.2.2.2.2.2.1
  rw [← eq]
  unfold addr
  rw [BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem Entry.dstAligned (he : Entry m a) (words : a.stride ≠ 1) : dst a % 8 = 0 := by
  have := he.stateAligned
  have := he.startAligned
  have mult := (he.shape.resolve_left words).1
  have eq : a.pos * a.stride % 8 = 0 := by rw [Nat.mul_mod,mult,Nat.mul_zero]
  unfold dst offset
  omega

theorem Entry.limitEq (he : Entry m a) :
    withinBound (limit a) (a.count+1) = true ↔ a.count < bound (capped a) := by
  have eq : limit a = if capped a then some (2^40) else none := by
    unfold limit maxEntries capped
    cases a.fork <;> cases a.preset <;> decide
  have := he.bounds
  rw [eq]
  cases capped a <;> simp [withinBound,bound] <;> omega

/-- ETHLIB's generic operation is independent of the representation of an
element. It covers the single-byte flags, word lists and fixed records alike.
The list encodes each entry as its complete portable byte sequence. -/
abbrev Entries (a : Args) := ForkList .glamsterdam (forkToEthLib a.fork)
  (Fin a.stride → UInt8) (maxEntries a) none

def record (m : Memory) (a : Args) (i : Nat) : Fin a.stride → UInt8 :=
  fun j => byteAt m (a.state + (a.start + i * a.stride) + j.val)

def item (m : Memory) (a : Args) : Fin a.stride → UInt8 :=
  fun j => byteAt m (a.value + j.val)

def represents (m : Memory) (a : Args) (l : Entries a) : Prop :=
  HoldsU64 m (header a+8) l.data.size ∧
  ∀ i (hi : i < l.data.size), record m a i = l.data[i]

theorem unchanged (he : Entry m a) (old : i < a.count) (ne : i ≠ a.pos)
    (frame : ∀ q, ¬Writable a q → f q = m q) : record f a i = record m a i := by
  funext j
  apply congrArg UInt8.ofBitVec
  have lo := Nat.mul_le_mul_right a.stride (show i+1 ≤ a.count by omega)
  rw [Nat.add_mul,Nat.one_mul] at lo
  have := he.bounds
  have := he.live
  have := j.isLt
  have dis : i*a.stride + a.stride ≤ a.pos*a.stride ∨
      a.pos*a.stride + a.stride ≤ i*a.stride := by
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · left; simpa [Nat.add_mul] using Nat.mul_le_mul_right a.stride (Nat.succ_le_of_lt h)
    · right; simpa [Nat.add_mul] using Nat.mul_le_mul_right a.stride (Nat.succ_le_of_lt h)
  apply frame
  unfold Writable Within dst offset header
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem ethLibResult (he : Entry m a) (l : Entries a) (old : represents m a l)
    {status : Nat} (res : Post m a status f) (space : a.stride ≤ room a) :
    match setOrAppendList l (UInt64.ofNat a.pos) (item m a) with
    | .error _ => status = Status.BUFFER_TOO_SMALL
    | .ok updated => status = Status.OK ∧ represents f a updated := by
  have sz := old.1.2.symm.trans he.countEq
  have := he.bounds
  have := he.position
  have ix : (UInt64.ofNat a.pos).toNat = a.pos := by
    exact UInt64.toNat_ofNat_of_lt' (show a.pos < 2^64 by omega)
  obtain ⟨resultEq,frame⟩ := res
  have outside (i : Nat) (hi : i < l.data.size) (ne : i ≠ a.pos) :
      record f a i = l.data[i] :=
    (unchanged he (by omega) ne frame).trans (old.2 i hi)
  unfold setOrAppendList
  by_cases last : a.pos = a.count
  · rw [ite_eq_left (by omega)]
    unfold appendWithinLimit
    by_cases lim : withinBound (forkLimit .glamsterdam (forkToEthLib a.fork) (maxEntries a) none) (l.data.size+1) = true
    · rw [dite_eq_left lim]
      have lim' : withinBound (limit a) (a.count+1) = true := by rw [← sz];exact lim
      have ok : sufficient a := Or.inr ⟨by rw [last];exact he.limitEq.mp lim',space⟩
      rw [result,ite_eq_left ok] at resultEq
      refine ⟨resultEq.1,?_,?_⟩
      · change HoldsU64 f _ (l.data.push (item m a)).size
        rw [Array.size_push,sz,← show newCount a = a.count+1 by simp [newCount,last]]
        exact resultEq.2.1
      · intro i hi
        change i < (l.data.push (item m a)).size at hi
        change record f a i = (l.data.push (item m a))[i]
        rw [Array.size_push] at hi
        rw [Array.getElem_push]
        split
        · next h => exact outside i h (by omega)
        · rw [show i = a.pos by omega];exact funext (fun j => resultEq.2.2 _ j.isLt)
    · rw [dite_eq_right lim]
      have no : ¬sufficient a := by
        rintro (ne | ⟨h,_⟩)
        · exact ne last
        · apply lim
          have e := he.limitEq.mpr (last ▸ h)
          rw [← sz] at e
          exact e
      rw [result,ite_eq_right no] at resultEq
      exact resultEq
  · rw [ite_eq_right (by omega),dite_eq_left (by omega)]
    have ok : sufficient a := Or.inl last
    rw [result,ite_eq_left ok] at resultEq
    refine ⟨resultEq.1,?_,?_⟩
    · simpa [newCount,last,sz] using resultEq.2.1
    · intro i hi
      simp only [Array.getElem_set]
      split
      · next h => rw [show i = a.pos by omega];exact funext (fun j => resultEq.2.2 _ j.isLt)
      · next h => exact outside i (by simpa using hi) (by omega)

structure Filled (m : Memory) (a : Args) (i : Nat) (f : Memory) : Prop where
  frame : ∀ q, ¬Writable a q → f q = m q
  count : HoldsU64 f (header a+8) (newCount a)
  bytes : ∀ j, j < i → f (addr (dst a+j)) = m (addr (a.value+j))



theorem Filled.source (h : Filled m a i f) (he : Entry m a) {j : Nat} (hj : j < a.stride) :
    f (addr (a.value+j)) = m (addr (a.value+j)) := by
  apply h.frame
  intro hw
  have w := he.written hw
  have fit := he.valueFit
  have sep := he.valueApart
  unfold Fits at fit
  unfold Apart at sep
  unfold Within at w
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at w
  omega

theorem Filled.sourceWord (h : Filled m a i f) (he : Entry m a) (hi : i+8 ≤ a.stride) :
    u64At f (a.value+i) = u64At m (a.value+i) := by
  apply readCongr
  intro j hj
  rw [Nat.add_assoc]
  exact h.source he (by omega)

theorem Filled.more (h : Filled m a i f) (he : Entry m a) (ok : sufficient a) (hi : i+len ≤ a.stride)
    (data : ∀ j, j < len → n (addr (dst a+i+j)) = m (addr (a.value+i+j)))
    (out : ∀ q, ¬Within (dst a+i) len q → n q = f q) :
    Filled m a (i+len) n := by
  refine ⟨fun q nq => (out q (fun w => nq (offsetWrite ok hi w))).trans (h.frame q nq),
    ⟨h.count.1,Eq.trans ?_ h.count.2⟩,?_⟩
  · apply readCongr
    intro j hj
    apply out
    have := he.bounds
    unfold Within header dst
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j hj
    by_cases lt : j < i
    · refine (out _ ?_).trans (h.bytes _ lt)
      have fit := he.dstFit ok
      unfold Fits at fit
      unfold Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    · simpa only [Nat.add_assoc,Nat.add_sub_of_le (by omega : i ≤ j)] using data (j-i) (by omega)

theorem Filled.word (h : Filled m a i f) (he : Entry m a) (ok : sufficient a) (hi : i+8 ≤ a.stride)
    (data : u64At n (dst a+i) = u64At m (a.value+i))
    (out : ∀ q, ¬Within (dst a+i) 8 q → n q = f q) :
    Filled m a (i+8) n := h.more he ok hi (eqBytes data) out

theorem Filled.finish (h : Filled m a a.stride f) (ok : sufficient a) :
    result m a 0 f ∧ ∀ q, ¬Writable a q → f q = m q := by
  rw [result,ite_eq_left ok]
  exact ⟨⟨rfl,h.count,fun j hj => congrArg UInt8.ofBitVec (h.bytes j hj)⟩,h.frame⟩

theorem failed (no : ¬sufficient a) (eq : ∀ q, f q = m q) :
    result m a 1 f ∧ ∀ q, ¬Writable a q → f q = m q := by
  rw [result,ite_eq_right no]
  exact ⟨rfl,fun q _ => eq q⟩


theorem replaceStart (he : Entry m a) (ne : a.pos ≠ a.count) : Filled m a 0 m :=
  ⟨fun _ _ => rfl,by rw [newCount,ite_eq_right ne];exact ⟨by have := he.bounds;omega,he.countEq⟩,by simp⟩

theorem appendStart (ok : sufficient a) (eq : a.pos = a.count)
    (wr : Write m (header a+8) (a.count+1) f) : Filled m a 0 f :=
  ⟨fun q h => wr.frame q (fun w => h ⟨ok,Or.inl ⟨eq,w⟩⟩),
    by rw [newCount,ite_eq_left eq];exact wr.holds,by simp⟩

theorem rollback {status : Nat} (h : Post m a status f) (bad : status ≠ 0) :
    ∀ q, Within a.state a.extent q → f q = m q := by
  intro q _
  apply h.2
  intro w
  have r := h.1
  rw [result,ite_eq_left w.1] at r
  exact bad r.1

end Lantern.Reference.SetOrAppendList
