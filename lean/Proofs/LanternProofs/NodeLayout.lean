import LanternReference.NodeLayout
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.NodeLayout

open Lantern.Models Lantern.Contract NodeSize

set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

variable {a : Args} {m f g : Memory} {i j n : Nat}

theorem posMono (a : Args) {i j : Nat} (h : i ≤ j) : pos a i ≤ pos a j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [pos]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem posBound (a : Args) {i : Nat} (h : i ≤ 18) : pos a i ≤ need a := by
  rw [← end_eq]
  exact posMono a h

theorem posMin (a : Args) (i : Nat) : 6272 ≤ pos a i :=
  posMono a (Nat.zero_le i)

theorem widthAlign (a : Args) (i : Nat) (hi : i < 18) : width a i % 8 = 0 := by
  have mulRound (x y : Nat) : x * roundUp8 y % 8 = 0 := by
    unfold roundUp8; rw [← Nat.mul_assoc,Nat.mul_mod_left]
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [width,NodeSize.layout,PartSize.exact,streamStride,responseStride,listBytes,
      mulRound,DbSize.exactSize,DbSize.rootStride,DbSize.slotStride,DbSize.fixedBytes] <;>
    simp [roundUp8,Nat.add_mod,Nat.mul_mod]

theorem posAlign (a : Args) (i : Nat) (hi : i ≤ 18) : pos a i % 8 = 0 := by
  induction i with
  | zero => rw [pos];decide
  | succ i ih =>
    rw [pos,Nat.add_mod,ih (by omega),widthAlign a i (by omega)]

theorem tailBound (a : Args) :
    24 ≤ width a 10 ∧ 24 ≤ width a 11 ∧ 64 ≤ width a 12 ∧
    32 ≤ responseStride a.r ∧ width a 17 = responses a * responseStride a.r := by
  have r (p n : Nat) : p ≤ roundUp8 (p+n) := by
    unfold roundUp8
    have h := Nat.mod_add_div (p+n+7) 8
    have := Nat.mod_lt (p+n+7) (by decide : 0 < 8)
    omega
  refine ⟨r 24 (a.r .p2pOut).toNat,r 24 (a.r .engineBytes).toNat,?_,r 32 (a.r .responseBytes).toNat,rfl⟩
  change 64 ≤ (a.r .dbRoots).toNat * 8 + (a.r .dbSlots).toNat * 104 + 64
  omega

theorem respNext (a : Args) (j : Nat) :
    responseAt a (j+1) = responseAt a j + responseStride a.r := by
  rw [responseAt,responseAt,Nat.succ_mul,Nat.add_assoc]

theorem respBound (a : Args) (h : i ≤ responses a) : responseAt a i ≤ need a := by
  rw [← end_eq,show pos a 18 = pos a 17 + width a 17 from rfl,(tailBound a).2.2.2.2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private def legal : Location → Prop
  | .absolute d => 8 ≤ d ∧ d+8 ≤ 6272 ∧ d%8 = 0
  | .embedded k d => 10 ≤ k ∧ k ≤ 12 ∧ d+8 ≤ 24 ∧ d%8 = 0

private instance (l : Location) : Decidable (legal l) := by cases l <;> unfold legal <;> infer_instance

private theorem layoutValid : ∀ i : Fin 45, legal (location i) := by decide +kernel

private theorem unique : ∀ i j : Fin 45, location i = location j → i.val = j.val := by
  decide +kernel

private def locate (a : Args) : Location → Nat
  | .absolute d => d
  | .embedded k d => pos a k + d

private theorem inside (a : Args) {l : Location} (h : legal l) :
    8 ≤ locate a l ∧ locate a l + 8 ≤ pos a 17 ∧ locate a l % 8 = 0 := by
  cases l with
  | absolute d =>
    simp only [legal,locate] at *
    have := posMin a 17
    omega
  | embedded k d =>
    simp only [legal,locate] at *
    obtain ⟨h1,h2,h3,_⟩ := tailBound a
    have hw : 24 ≤ width a k := by
      have : k = 10 ∨ k = 11 ∨ k = 12 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    have le := posMono a (show k+1 ≤ 17 by omega)
    rw [pos] at le
    have := posMin a k
    have := posAlign a k (by omega)
    omega

private theorem ordered (a : Args) {k j d : Nat} (h : legal (.embedded k d)) (lt : k < j) :
    pos a k + d < pos a j := by
  have le := posMono a (show k+1 ≤ j from lt)
  rw [pos] at le
  obtain ⟨h1,h2,h3,_⟩ := tailBound a
  unfold legal at h
  have : k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases this with rfl | rfl | rfl <;> omega

private theorem distinct (a : Args) {l r : Location} (hl : legal l) (hr : legal r)
    (eq : locate a l = locate a r) : l = r := by
  cases l <;> cases r <;> simp only [locate] at eq
  · rw [eq]
  · rename_i d k b
    unfold legal at hl
    have := posMin a k
    omega
  · rename_i k b d
    unfold legal at hr
    have := posMin a k
    omega
  · rename_i k b u d
    have eqk : k = u := by
      rcases Nat.lt_trichotomy k u with h|h|h
      · have := ordered a hl h; omega
      · exact h
      · have := ordered a hr h; omega
    subst u
    rw [Nat.add_left_cancel eq]

private theorem startOffset (a : Args) (h : i < 45) : offset a i = locate a (location i) := by
  rw [offset,ite_eq_left h]; cases location i <;> rfl

private theorem past (a : Args) (h : 45 ≤ i) :
    offset a i = pos a 17 + (i-45)/4 * responseStride a.r + (i-45)%4 * 8 := by
  rw [offset,ite_eq_right (by omega),responseAt]

theorem offsetFacts (a : Args) (hi : i < words a) :
    8 ≤ offset a i ∧ offset a i + 8 ≤ need a ∧ offset a i % 8 = 0 := by
  by_cases h : i < 45
  · rw [startOffset a h]
    obtain ⟨lo,hi',ha⟩ := inside a (l := location i) (layoutValid ⟨i,h⟩)
    exact ⟨lo,Nat.le_trans hi' (posBound a (by decide)),ha⟩
  rw [past a (by omega)]
  have le := respBound a (i := (i-45)/4+1) (by unfold words at hi;omega)
  rw [respNext,responseAt] at le
  have := (tailBound a).2.2.2.1
  have := posMin a 17
  have := posAlign a 17 (by decide)
  have hm : (i-45)/4 * responseStride a.r % 8 = 0 := by
    unfold responseStride roundUp8; rw [← Nat.mul_assoc,Nat.mul_mod_left]
  omega

theorem offsetUnique (a : Args) (eq : offset a i = offset a j) : i = j := by
  by_cases hi : i < 45 <;> by_cases hj : j < 45
  · rw [startOffset a hi,startOffset a hj] at eq
    exact unique ⟨i,hi⟩ ⟨j,hj⟩ (distinct a (layoutValid _) (layoutValid _) eq)
  · rw [startOffset a hi,past a (by omega)] at eq
    have := inside a (l := location i) (layoutValid ⟨i,hi⟩)
    omega
  · rw [past a (by omega),startOffset a hj] at eq
    have := inside a (l := location j) (layoutValid ⟨j,hj⟩)
    omega
  rw [past a (by omega),past a (by omega)] at eq
  have := (tailBound a).2.2.2.1
  rcases Nat.lt_trichotomy ((i-45)/4) ((j-45)/4) with lt|e|lt
  · have h := Nat.mul_le_mul_right (responseStride a.r) lt
    rw [Nat.succ_mul] at h;omega
  · rw [e] at eq;omega
  · have h := Nat.mul_le_mul_right (responseStride a.r) lt
    rw [Nat.succ_mul] at h;omega


theorem fieldBound (h : Entry m a) (i : Nat) : field a i < 2^64 := by
  have hp (j : Nat) (hj : j ≤ 18) : pos a j < 2^64 := Nat.lt_of_le_of_lt (posBound a hj) h.valid.2
  have hw (j : Nat) (hj : j < 18) : width a j < 2^64 := by
    have ht := hp (j+1) hj
    rw [pos] at ht
    omega
  have hs := h.valid.1.1
  have hr := h.valid.1.2.1
  have hc : responses a < 2^64 := (a.r .responses).toBitVec.isLt
  unfold rawBytesLimit at hs hr
  unfold field
  split <;> first
    | exact hp _ (by decide)
    | exact hw _ (by decide)
    | exact hc
    | decide
    | (unfold streamStride roundUp8 streamFixed;omega)
    | (unfold responseStride roundUp8 responseFixed;omega)

theorem fieldResp (a : Args) (hi : 45 ≤ i) : field a i = 0 := by
  unfold field
  split <;> first | rfl | omega

theorem respOffset (a : Args) (i j : Nat) (hj : j < 4) :
    offset a (45+i*4+j) = responseAt a i + j*8 := by
  rw [past a (by omega),responseAt,show (45+i*4+j-45)/4 = i by omega,
    show (45+i*4+j-45)%4 = j by omega]

theorem respIndex (h : i < responses a) (hj : j < 4) : 45+i*4+j < words a := by
  unfold words;omega

theorem cellFit (he : Entry m a) (ok : need a ≤ a.extent) (hi : i < words a) :
    Fits (cell a i) 8 := by
  have := (offsetFacts a hi).2.1
  have := he.nodeFit
  unfold cell Fits at *
  omega

theorem cellAlign (he : Entry m a) (hi : i < words a) : cell a i % 8 = 0 := by
  rw [cell,Nat.add_mod,he.nodeAligned,(offsetFacts a hi).2.2]

theorem cellInside (ok : need a ≤ a.extent) (hi : i < words a)
    {q : Address} (hq : Within (cell a i) 8 q) : Writable a q := by
  have := (offsetFacts a hi).2.1
  unfold Writable Within cell at *
  omega

structure Filled (m : Memory) (a : Args) (n : Nat) (f : Memory) : Prop where
  frame : ∀ p, ¬touched a n p → f p = m p
  written : ∀ i, i < n → HoldsU64 f (cell a i) (field a i)

theorem initial (a : Args) (eq : ∀ p, f p = m p) : Filled m a 0 f :=
  ⟨fun p _ => eq p,by intro i hi;omega⟩

theorem Filled.next (hf : Filled m a n f) (he : Entry m a) (ok : need a ≤ a.extent)
    (hn : n < words a) (store : HoldsU64 g (cell a n) (field a n))
    (frame : ∀ q, ¬Within (cell a n) 8 q → g q = f q) : Filled m a (n+1) g := by
  constructor
  · intro q hq
    apply Eq.trans (frame q (fun hw => hq ⟨n,by omega,hw⟩))
    apply hf.frame
    rintro ⟨j,hj,h⟩
    exact hq ⟨j,by omega,h⟩
  intro i hi
  by_cases h : i = n
  · subst i;exact store
  have lt : i < n := by omega
  have bound := Nat.lt_trans lt hn
  have held := hf.written i lt
  refine ⟨held.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) held.2⟩
  intro j hj
  apply frame
  have hf' := cellFit he ok bound
  have a1 := cellAlign he bound
  have a2 := cellAlign he hn
  have diff : cell a i ≠ cell a n := fun eq => h (offsetUnique a (Nat.add_left_cancel eq))
  unfold Within Fits at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.outside (hf : Filled m a n f) (ok : need a ≤ a.extent)
    (hn : n ≤ words a) (q : Address) (hq : ¬Writable a q) : f q = m q := by
  apply hf.frame
  rintro ⟨i,hi,h⟩
  exact hq (cellInside ok (by omega : i < words a) h)

theorem roomRead (he : Entry m a) (hf : Filled m a n f) (ok : need a ≤ a.extent)
    (hn : n ≤ words a) (k : Field) :
    u64At f (a.room+k.offset) = (a.r k).toNat := by
  rw [← he.roomEq,decodeField]
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply hf.outside ok hn
  have := he.roomFit
  have := he.roomApart
  have h : k.offset+8 ≤ 152 := fieldFits k
  unfold Fits Apart Writable Within at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Post (m : Memory) (a : Args) (s : Nat) (f : Memory) :=
  result m a s f ∧ ∀ q, ¬Writable a q → f q = m q

theorem Filled.finish (hf : Filled m a (words a) f) (ok : need a ≤ a.extent) :
    Post m a 0 f := by
  refine ⟨⟨?_,?_⟩,hf.outside ok (Nat.le_refl _)⟩
  · rw [outcome,ite_eq_right (Nat.not_lt.mpr ok)];rfl
  · exact ⟨hf.written,hf.frame⟩

theorem failure (h : a.extent < need a) (eq : ∀ p, f p = m p) : Post m a 1 f := by
  refine ⟨⟨?_,?_⟩,fun p _ => eq p⟩
  · rw [outcome,ite_eq_left h];rfl
  · exact funext eq

theorem roundAddr (n : Nat) :
    (addr (n+7) &&& (-8#64)) = addr (roundUp8 n) := by
  have h (v : Address) : v &&& (-8#64) = (v >>> (3:Nat)) <<< (3:Nat) := by
    have mask : ∀ k : Fin 64, (-8#64).getLsbD k.val = !decide (k.val < 3) := by decide +kernel
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and,show (-8#64).getLsbD i = _ from mask ⟨i,hi⟩,
      BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,decide_eq_true hi]
    by_cases h : i < 3
    · simp [h]
    · simp [h,show 3 + (i-3) = i by omega]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  unfold roundUp8
  omega

theorem streamWord (a : Args) :
    (addr (a.r .requestBytes).toNat + addr 95 &&& (-8#64)) = addr (streamStride a.r) := by
  unfold addr
  rw [← BitVec.ofNat_add,show (a.r .requestBytes).toNat + 95 = 88+(a.r .requestBytes).toNat+7 by omega]
  exact roundAddr _

theorem responseWord (a : Args) :
    (addr (a.r .responseBytes).toNat + addr 39 &&& (-8#64)) = addr (responseStride a.r) := by
  unfold addr
  rw [← BitVec.ofNat_add,show (a.r .responseBytes).toNat + 39 = 32+(a.r .responseBytes).toNat+7 by omega]
  exact roundAddr _

theorem listWord (n : Nat) :
    (addr n + addr 31 &&& (-8#64)) = addr (listBytes n) := by
  unfold addr
  rw [← BitVec.ofNat_add,show n+31 = 24+n+7 by omega]
  exact roundAddr _

end Lantern.Reference.NodeLayout
