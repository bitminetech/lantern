import LanternReference.AddBuilderToRegistry
import LanternProofs.ForkDataRoot

namespace Lantern.Proofs.AddBuilderToRegistry

open Lantern.Reference Lantern.Reference.AddBuilderToRegistry Lantern.Models
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
variable {a : Args} {m b c : Memory} {p n j i : Nat}

theorem fixed (h : Entry m a) :
    56 ≤ a.offset ∧ field a + 16 ≤ a.state + a.offset ∧ (field a)%8 = 0 ∧
    lastField a.preset + 8 ≤ a.offset ∧ lastField a.preset % 8 = 0 := by
  have f := h.fixed
  have := h.stateAligned
  have sizes : lastField a.preset = if a.preset = .mainnet then 0x29d710 else 0x2d18 := by
    cases a.preset <;> rfl
  unfold field
  rw [sizes]
  cases pr : a.preset <;> simp only [pr,StateCopySize.fixed,GetIndexForNewBuilder.buildersOffset] at f ⊢
  all_goals simp <;> omega

theorem room (h : Entry m a) (ok : enough m a) :
    pos a (index m a) + 96 ≤ a.state + a.extent := by
  have := h.bound
  have := h.le
  unfold enough next at ok
  unfold pos
  split at ok <;> omega

theorem countFit (h : Entry m a) : Fits (field a+8) 8 := by
  have := fixed h
  have := h.valid
  have := h.bound
  have s := h.stateFit
  unfold Fits at *
  omega

theorem countWrite (h : Entry m a) (q : Address) (hq : Within (field a+8) 8 q) :
    Writable a q := by
  have := fixed h
  have := h.bound
  have := h.valid
  unfold Writable Within field at *
  omega

def target (m : Memory) (a : Args) := pos a (index m a)

theorem targetFit (h : Entry m a) (ok : enough m a) : Fits (target m a) 96 := by
  exact Nat.le_trans (room h ok) h.stateFit

theorem fit (h : Entry m a) (ok : enough m a) {off n : Nat} (d : off+n ≤ 96) :
    Fits (target m a+off) n := by
  have z := targetFit h ok
  unfold Fits at *
  omega

theorem output (h : Entry m a) (ok : enough m a) {off n : Nat} (d : off+n ≤ 96)
    (q : Address) (hq : Within (target m a+off) n q) : Writable a q := by
  have := room h ok
  unfold Writable Within target pos at *
  omega

theorem aligned (h : Entry m a) (off : Nat) (div : off%8 = 0) :
    (target m a+off)%8 = 0 := by
  have := h.stateAligned
  have := h.aligned
  unfold target pos
  omega

theorem atByte (fit : Fits p n) (hi : i < n) : Within p n (addr (p+i)) := by
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def start (j : Nat) :=
  if j < 6 then j*8 else if j = 6 then 48 else if j = 7 then 64
  else if j < 28 then 49+(j-8) else 72+(j-28)*8
def width (j : Nat) := if 8 ≤ j ∧ j < 28 then 1 else 8
def value (m : Memory) (a : Args) (j : Nat) :=
  if j < 6 then u64At m (a.key+j*8)
  else if j = 6 then u8At m a.version
  else if j = 7 then 0
  else if j < 28 then u8At m (a.recipient+(j-8))
  else if j = 28 then u64At m a.amount
  else if j = 29 then u64At m a.slot >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset
  else 2^64 - 1

/-- Track only the bytes that survive subsequent overlapping writes.
The version store pads the first address bytes. The zero store pads the last three. -/
def lo (j : Nat) := if j = 7 then 69 else start j
def size (j : Nat) := if j = 6 then 1 else if j = 7 then 3 else width j

theorem inside : ∀ i : Fin 31, start i + width i ≤ 96 ∧ lo i + size i ≤ 96 := by decide
theorem away : ∀ i j : Fin 31, i < j →
    lo i + size i ≤ start j ∨ start j + width j ≤ lo i := by decide +kernel

structure Bank (m : Memory) (a : Args) (j : Nat) (b : Memory) : Prop where
  ready : enough m a
  outside : ∀ q, ¬Mutated a (index m a) q → b q = m q
  count : HoldsU64 b (field a+8) (next m a)
  elements : ∀ k, k < j → readLE b (target m a + lo k) (size k) = value m a k

theorem Bank.frame (h : Bank m a j b) (he : Entry m a) (q : Address) (nw : ¬Writable a q) :
    b q = m q := by
  apply h.outside
  rintro (hw|⟨_,hw⟩)
  · exact nw (output he h.ready (off:=0) (by decide) q hw)
  · exact nw (countWrite he q hw)

theorem Bank.input (h : Bank m a j b) (he : Entry m a) (f : Fits p n)
    (r : ∀ q, Within p n q → Input a q) : readLE b p n = readLE m p n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro i hi
  exact h.frame he _ (he.disjoint _ (r _ (atByte f hi)))

theorem lowByte (b : Memory) (p : Nat) : readLE b p 1 = u8At b p := by
  simp [readLE,u8At]

theorem zeroPadding (h : readLE b (p+64) 8 = 0) : readLE b (p+69) 3 = 0 := by
  have drop {q n : Nat} (eq : readLE b q (n+1) = 0) : readLE b (q+1) n = 0 := by
    rw [readLE] at eq;omega
  exact drop (drop (drop (drop (drop h))))

theorem short (j : Nat) (h : readLE c (p+start j) (width j) = value m a j) :
    readLE c (p+lo j) (size j) = value m a j := by
  by_cases h6 : j = 6
  · subst j
    change readLE c (p+48) 8 = u8At m a.version at h
    change readLE c (p+48) 1 = u8At m a.version
    have t := (byteAt c (p+48)).toNat_lt
    have u := (byteAt m a.version).toNat_lt
    rw [lowByte]
    change (byteAt c (p+48)).toNat + 256 * readLE c (p+49) 7 = _ at h
    unfold u8At at *
    omega
  by_cases h7 : j = 7
  · subst j;exact zeroPadding (p:=p) h
  rw [lo,size,ite_eq_right h6,ite_eq_right h7,ite_eq_right h7]
  exact h


theorem record (h : Bank m a j b) (he : Entry m a) (hj : j < 31)
    (wr : Wrote b c (target m a + start j) (width j) (value m a j)) : Bank m a (j+1) c := by
  have lim : start j + width j ≤ 96 := (inside ⟨j,hj⟩).1
  have tf := targetFit he h.ready
  unfold Fits at tf
  refine ⟨h.ready,?_,⟨h.count.1,?_⟩,?_⟩
  · intro q nq
    refine (wr.frame q (fun w => nq (.inl ?_))).trans (h.outside q nq)
    change Within (target m a) 96 q
    unfold Within at *
    omega
  · refine Eq.trans (GetMaxPayloadGasLimit.readLE_congr ?_) h.count.2
    intro i hi
    apply wr.frame
    have bound := (fixed he).2.1
    have le : field a + 16 ≤ target m a := by unfold target pos;omega
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · intro k hk
    by_cases same : k = j
    · subst k;exact short j wr.value
    have lt : k < j := by omega
    refine Eq.trans (GetMaxPayloadGasLimit.readLE_congr ?_) (h.elements k lt)
    intro i hi
    apply wr.frame
    have sz : lo k + size k ≤ 96 := (inside ⟨k,by omega⟩).2
    have non : lo k + size k ≤ start j ∨ start j + width j ≤ lo k :=
      away ⟨k,by omega⟩ ⟨j,hj⟩ lt
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

theorem byteEq {x : UInt8} (h : readLE b p 1 = x.toNat) : byteAt b p = x := by
  rw [lowByte,u8At] at h
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem Bank.finish (h : Bank m a 31 b) (he : Entry m a) : result m a 0 b := by
  rw [result,ite_eq_left h.ready]
  refine ⟨rfl,h.count,?_,h.outside,fun s rep => ⟨upgrade he s rep,length s rep⟩⟩
  constructor
  · intro i hi
    refine ⟨GetIndexForNewBuilder.u64At_lt _ _,?_⟩
    have k := h.elements i (by omega)
    simp only [size,lo,width,start,value,hi,ite_eq_right (show i ≠ 6 by omega),
      ite_eq_right (show i ≠ 7 by omega),ite_eq_right (show ¬(8 ≤ i ∧ i < 28) by omega),ite_true] at k
    exact k
  · exact byteEq (h.elements 6 (by decide))
  · intro i
    have k := h.elements (i.val+8) (by omega)
    have eq : byteAt b (target m a+49+i.val) = byteAt m (a.recipient+i.val) := by
      apply byteEq
      rw [Nat.add_assoc]
      simp only [lo,size,width,start,value,ite_eq_right (show i.val+8 ≠ 6 by omega),
        ite_eq_right (show i.val+8 ≠ 7 by omega),ite_eq_right (show ¬ i.val+8 < 6 by omega),
        ite_eq_left (show i.val+8 < 28 by omega),ite_eq_left (show 8 ≤ i.val+8 ∧ i.val+8 < 28 by omega),
        Nat.add_sub_cancel] at k
      exact k
    unfold target at eq
    rw [eq]
    simp [make]
  · intro i hi
    have k : readLE b (target m a+69) 3 = 0 := h.elements 7 (by decide)
    have small : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    simp only [readLE] at k
    apply byteEq
    rw [lowByte,u8At]
    change _ = 0
    rcases small with rfl|rfl|rfl
    · change (byteAt b (target m a+69)).toNat = 0;omega
    · change (byteAt b (target m a+69+1)).toNat = 0;omega
    · change (byteAt b (target m a+69+1+1)).toNat = 0;omega
  · exact ⟨(make m a).balance.toNat_lt,by rw [balance];exact h.elements 28 (by decide)⟩
  · exact ⟨(make m a).depositEpoch.toNat_lt,by rw [epoch];exact h.elements 29 (by decide)⟩
  · exact ⟨(make m a).withdrawableEpoch.toNat_lt,h.elements 30 (by decide)⟩


theorem first (f : Fits p 1) : Within p 1 (addr p) := atByte (i:=0) f (by decide)

theorem diff (f : Fits p 1) {q : Address} (h : ¬Within p 1 q) : q ≠ addr p :=
  fun eq => h (eq.symm ▸ first f)

theorem byte64 (b : Memory) (p : Nat) : (b (addr p)).zeroExtend 64 = addr (readLE b p 1) := by
  rw [lowByte]
  apply BitVec.eq_of_toNat_eq
  change ((b (addr p)).setWidth 64).toNat = (addr (b (addr p)).toNat).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem written {v : Nat} (lt : v < 256)
    (w : c (addr p) = (addr v).setWidth 8) : readLE c p 1 = v := by
  rw [lowByte]
  change (c (addr p)).toNat = _
  rw [w,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem shBound (b : Memory) (p k : Nat) : u64At b p >>> k < 2^64 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (GetIndexForNewBuilder.u64At_lt _ _)

theorem shiftWord (b : Memory) (p k : Nat) :
    addr (u64At b p) >>> k = addr (u64At b p >>> k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (GetIndexForNewBuilder.u64At_lt _ _),Nat.mod_eq_of_lt (shBound _ _ _)]

theorem byteBound (b : Memory) (p : Nat) : u8At b p < 256 := (b (addr p)).isLt

end Lantern.Proofs.AddBuilderToRegistry
