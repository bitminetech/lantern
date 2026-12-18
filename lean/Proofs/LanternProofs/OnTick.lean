import LanternReference.OnTick
import LanternProofs.ForkDataRoot

namespace Lantern.Proofs.OnTick

open Lantern.Reference Lantern.Reference.OnTick Lantern.Models
open Lantern.Reference.OnTickPerSlot (slotsPerEpoch u64At_lt)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxHeartbeats 1800000

variable {m b c : Memory} {a : Args} {i j v : Nat} {q : Address}

-- Indices 1..52 are Store words. The verdict and requested time are separate buffers.
def loc (a : Args) (i : Nat) := if i = 0 then a.verdict else if i = 53 then a.time else a.store+8*i
def mutableWord (i : Nat) := i ≤ 1 ∨ (3 ≤ i ∧ i ≤ 12) ∨ (23 ≤ i ∧ i ≤ 26)
instance (i : Nat) : Decidable (mutableWord i) := by unfold mutableWord; infer_instance

theorem fit (e : Entry m a) (hi : i ≤ 53) : Fits (loc a i) 8 := by
  have := e.fixed
  have hs := e.storeFit
  have ht := e.timeFit
  have hv := e.verdictFit
  unfold Fits at *
  unfold loc
  (repeat' split) <;> omega

theorem aligned (e : Entry m a) (i : Nat) : loc a i % 8 = 0 := by
  have := e.storeAligned
  unfold loc
  split
  · exact e.verdictAligned
  · split
    · exact e.timeAligned
    · omega

theorem read (e : Entry m a) (hi : 0 < i ∧ i ≤ 53) (hq : Within (loc a i) 8 q) :
    readable a q := by
  have := e.fixed
  unfold loc at hq
  unfold readable
  unfold Within at *
  (repeat' split at hq) <;> omega

theorem write (hi : mutableWord i) (hq : Within (loc a i) 8 q) : writable a q := by
  unfold loc at hq
  unfold mutableWord at hi
  unfold writable
  unfold Within at *
  (repeat' split at hq) <;> omega

theorem separate (e : Entry m a) (hi : i ≤ 53) (hj : j ≤ 53) (hne : i ≠ j) :
    Apart (loc a i) 8 (loc a j) 8 := by
  have := e.fixed
  have hv := e.storeVerdict
  have ht := e.storeTime
  have hb := e.timeVerdict
  unfold Apart at *
  unfold loc
  (repeat' split) <;> omega

abbrev Words := Nat → Nat
def initial (m : Memory) (a : Args) : Words := fun i => u64At m (loc a i)
def set (w : Words) (i v : Nat) : Words := fun j => if j = i then v else w j

structure Bank (m : Memory) (a : Args) (b : Memory) (w : Words) : Prop where
  value : ∀ i, i ≤ 53 → u64At b (loc a i) = w i
  frame : ∀ q, ¬writable a q → b q = m q

variable {w : Words}

theorem beginBank (h : ∀ q, b q = m q) (a : Args) : Bank m a b (initial m a) := by
  rw [funext h]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Bank.put (h : Bank m a b w) (e : Entry m a)
    (hi : mutableWord i) (d : Wrote b c (loc a i) 8 v) :
    Bank m a c (set w i v) := by
  refine ⟨?_,fun p hp => (d.frame p (fun z => hp (write hi z))).trans (h.frame p hp)⟩
  intro j hj
  unfold set
  split
  next eq => subst j; exact d.value
  next ne =>
    refine Eq.trans ?_ (h.value j hj)
    apply GetMaxPayloadGasLimit.readLE_congr
    intro k hk
    apply d.frame
    have ft := fit e hj
    have sep := separate e hj (by unfold mutableWord at hi; omega : i ≤ 53) ne
    unfold Fits at ft
    unfold Apart at sep
    simp only [Within,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (show loc a j + k < 2^64 by omega)]
    omega

theorem bound (h : Bank m a b w) (hi : i ≤ 53) : w i < 2^64 :=
  (h.value i hi) ▸ u64At_lt b (loc a i)

def prev (w : Words) := (w 1 - w 2) / w 52
def curr (w : Words) := (w 53 - w 2) / w 52
def crossed (p : Preset) (w : Words) : Prop :=
  prev w / slotsPerEpoch p < curr w / slotsPerEpoch p
instance (p : Preset) (w : Words) : Decidable (crossed p w) := by unfold crossed; infer_instance

def timed (w : Words) := set (set w 0 0) 1 (w 53)
def reset (w : Words) := set (set (set (set w 23 0) 24 0) 25 0) 26 0
def copy (w : Words) (j : Nat) : Words :=
  set (set (set (set (set w j (w (j+10))) (j+1) (w (j+11))) (j+2) (w (j+12)))
    (j+3) (w (j+13))) (j+4) (w (j+14))
def raised (w : Words) (j : Nat) := if w j < w (j+10) then copy w j else w
def changed (p : Preset) (w : Words) :=
  if prev w < curr w then
    if crossed p w then raised (raised (reset (timed w)) 3) 8 else reset (timed w)
  else timed w

theorem sameInitial (e : Entry m a) (h : ∀ q, readable a q → m q = b q)
    (hi : 0 < i ∧ i ≤ 53) : initial m a i = initial b a i := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro k hk
  apply h
  apply read e hi
  have := fit e hi.2
  unfold Fits at this
  simp only [Within,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show loc a i + k < 2^64 by omega)]
  omega

theorem invalid (e : Entry m a) (bad : initial m a 53 < initial m a 2 ∨ initial m a 1 < initial m a 2)
    (h : ∀ p, b p = m p) (d : Wrote b c a.verdict 8 4) : result m a 0 c := by
  obtain ⟨err,herr⟩ := onTick_before (projected m a) (OnTickPerSlot.configAt m
      ⟨a.preset,a.store,u64At m a.time⟩) (u64At_lt m (a.store+8)) (u64At_lt m a.time)
    (u64At_lt m (a.store+16)) (u64At_lt m (a.store+416)) e.duration bad
    (by unfold projected; rfl) (by unfold projected; rfl) (by unfold OnTickPerSlot.configAt; rfl)
  unfold result ref
  rw [herr]
  refine ⟨rfl,⟨by decide,d.value⟩,?_⟩
  intro i hi
  refine (d.frame _ ?_).trans (h _)
  have := e.storeFit
  have hv := e.storeVerdict
  unfold Fits at this
  unfold Apart at hv
  simp only [Within,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a.store + i < 2^64 by omega)]
  omega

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


private theorem copyWords {p r n : Nat}
    (h : ∀ j, j < n → u64At b (p+8*j) = u64At m (r+8*j)) :
    ∀ i, i < 8*n → b (addr (p+i)) = m (addr (r+i)) := by
  intro i hi
  have g := readLE_inj m b _ _ 8 (h (i/8) (by omega)) (i%8) (by omega)
  rw [show p+i = p+8*(i/8)+i%8 by omega, show r+i = r+8*(i/8)+i%8 by omega]
  exact g

private theorem zeros {p : Nat} (h : ∀ j, j < 4 → u64At b (p+8*j) = 0) :
    OnTickPerSlot.HoldsRoot b p (Vector.replicate 32 0) := by
  apply (OnTickPerSlot.holdsRoot_zero_iff b p).mpr
  exact copyWords (m := fun _ => 0) (n := 4) (r := 0) (fun j hj => (h j hj).trans (by rfl))

theorem crossing (p : Preset) (h : crossed p w) : prev w < curr w := by
  exact Nat.lt_of_not_ge fun hn => Nat.not_lt.mpr (Nat.div_le_div_right hn) h

def expectedWord (p : Preset) (w : Words) (i : Nat) :=
  if i = 0 then 0 else if i = 1 then w 53
  else if 23 ≤ i ∧ i ≤ 26 ∧ prev w < curr w then 0
  else if 3 ≤ i ∧ i ≤ 7 ∧ crossed p w ∧ w 3 < w 13 then w (i+10)
  else if 8 ≤ i ∧ i ≤ 12 ∧ crossed p w ∧ w 8 < w 18 then w (i+10)
  else w i

private theorem casesOf (i : Nat) (h : mutableWord i) :
    i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by
  unfold mutableWord at h; omega

private theorem cells (p : Preset) (w : Words) :
    ∀ i, mutableWord i → changed p w i = expectedWord p w i := by
  intro i hi
  have h := @crossing w p
  unfold changed raised
  by_cases hc : crossed p w
  · simp only [h hc, hc, ↓reduceIte]
    have a : reset (timed w) 3 < reset (timed w) (3+10) ↔ w 3 < w 13 := by rfl
    simp only [a]
    by_cases hj : w 3 < w 13 <;> simp only [hj, ↓reduceIte]
    all_goals
      change (if w 8 < w 18 then (_ : Words) else _) i = _
      by_cases hf : w 8 < w 18 <;>
        simp only [expectedWord, h hc, hc, hj, hf, ↓reduceIte, and_true, and_false] <;>
        rcases casesOf i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · by_cases hn : prev w < curr w <;>
      simp only [expectedWord,hc,hn,↓reduceIte,and_true,and_false,false_and,reset,timed,set] <;>
      rcases casesOf i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem higher (m : Memory) (p q : Nat) :
    (UpdateCheckpoints.checkpointAt m p).epoch < (UpdateCheckpoints.checkpointAt m q).epoch ↔
      u64At m p < u64At m q := by
  change (UInt64.ofNat (u64At m p)).toNat < (UInt64.ofNat (u64At m q)).toNat ↔ _
  rw [UInt64.toNat_ofNat_of_lt' (u64At_lt m p),UInt64.toNat_ofNat_of_lt' (u64At_lt m q)]


theorem success (e : Entry m a)
    (ho : initial m a 2 ≤ initial m a 1) (ht : initial m a 2 ≤ initial m a 53)
    (h : Bank m a b (changed a.preset (initial m a))) : result m a 0 b := by
  let w := initial m a
  have eq (i : Nat) (hi : mutableWord i) :
      u64At b (loc a i) = expectedWord a.preset w i :=
    (h.value i (by unfold mutableWord at hi; omega)).trans (cells _ _ i hi)
  have good := onTick_ok (projected m a) (OnTickPerSlot.configAt m
      ⟨a.preset,a.store,u64At m a.time⟩) (u64At_lt m (a.store+8)) (u64At_lt m a.time)
    (u64At_lt m (a.store+416)) e.duration ho ht
    (by unfold projected; rfl) (by unfold projected; rfl) (by unfold OnTickPerSlot.configAt; rfl)
  unfold result ref
  rw [good]
  refine ⟨rfl,⟨by decide,eq 0 (by decide)⟩,⟨(UInt64.ofNat (w 53)).toBitVec.isLt,?_⟩,?_,?_,?_⟩
  · change u64At b (a.store+8) = (UInt64.ofNat (u64At m a.time)).toNat
    rw [UInt64.toNat_ofNat_of_lt' (u64At_lt m _)]
    exact eq 1 (by decide)
  · change OnTickPerSlot.HoldsRoot b (a.store+184)
      (if prev w < curr w then Vector.replicate 32 0 else (projected m a).proposerBoostRoot)
    split
    next yes =>
      apply zeros
      intro j hj
      have opts : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      have r := eq (23+j) (by unfold mutableWord; omega)
      simp only [expectedWord,yes,and_true] at r
      rcases opts with rfl|rfl|rfl|rfl <;> exact r
    next no =>
      unfold projected
      apply (OnTickPerSlot.holdsRoot_rootAt_iff _ _ _ _).mpr
      apply copyWords (n := 4)
      intro j hj
      have opts : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      have r := eq (23+j) (by unfold mutableWord; omega)
      simp only [expectedWord,no,and_false] at r
      rcases opts with rfl|rfl|rfl|rfl <;> exact r
  · simp only [advance,projected]
    change UpdateCheckpoints.HoldsCheckpoint b (a.store+24)
      (promote (crossed a.preset w) (UpdateCheckpoints.checkpointAt m (a.store+24))
        (UpdateCheckpoints.checkpointAt m (a.store+104)))
    unfold promote
    simp only [higher]
    change UpdateCheckpoints.HoldsCheckpoint b (a.store+24)
      (if crossed a.preset w ∧ w 3 < w 13 then _ else _)
    split
    next yes =>
      apply (UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff _ _ _ _).mpr
      apply copyWords (n := 5)
      intro j hj
      have opts : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      have r := eq (3+j) (by unfold mutableWord; omega)
      simp only [expectedWord,yes,and_true] at r
      rcases opts with rfl|rfl|rfl|rfl|rfl <;> exact r
    next no =>
      apply (UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff _ _ _ _).mpr
      apply copyWords (n := 5)
      intro j hj
      have opts : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      have r := eq (3+j) (by unfold mutableWord; omega)
      simp only [expectedWord,no,and_false] at r
      rcases opts with rfl|rfl|rfl|rfl|rfl <;> exact r
  · simp only [advance,projected]
    change UpdateCheckpoints.HoldsCheckpoint b (a.store+64)
      (promote (crossed a.preset w) (UpdateCheckpoints.checkpointAt m (a.store+64))
        (UpdateCheckpoints.checkpointAt m (a.store+144)))
    unfold promote
    simp only [higher]
    change UpdateCheckpoints.HoldsCheckpoint b (a.store+64)
      (if crossed a.preset w ∧ w 8 < w 18 then _ else _)
    split
    next yes =>
      apply (UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff _ _ _ _).mpr
      apply copyWords (n := 5)
      intro j hj
      have opts : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      have r := eq (8+j) (by unfold mutableWord; omega)
      simp only [expectedWord,yes,and_true] at r
      rcases opts with rfl|rfl|rfl|rfl|rfl <;> exact r
    next no =>
      apply (UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff _ _ _ _).mpr
      apply copyWords (n := 5)
      intro j hj
      have opts : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      have r := eq (8+j) (by unfold mutableWord; omega)
      simp only [expectedWord,no,and_false] at r
      rcases opts with rfl|rfl|rfl|rfl|rfl <;> exact r

end Lantern.Proofs.OnTick
