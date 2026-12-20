import LanternProofs.GetCommitteeCountPerSlot.Entries

namespace Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract Lantern.Models
open GetActiveValidatorIndices (validatorsPartOffsetAt validatorsOffset validatorAddrAt)
attribute [local irreducible] count seed required keyMatches
set_option maxHeartbeats 1200000

variable {a : Args} {m b : Memory} {i n : Nat}
def baseOffset (m : Memory) (a : Args) := validatorsPartOffsetAt a.preset m a.state
def cursor (m : Memory) (a : Args) (i : Nat) := validatorAddrAt a.preset m a.state i
def cutoff (p : Preset) := maximum p * 2^divisorShift p
def low (p : Preset) := 2 * 2^divisorShift p
def live (m : Memory) (a : Args) (i : Nat) :=
  u64At m (cursor m a i+104) ≤ u64At m a.epoch ∧
    u64At m a.epoch < u64At m (cursor m a i+112)

instance (m : Memory) (a : Args) (i : Nat) : Decidable (live m a i) := by
  unfold live; infer_instance

theorem headerRoom (he : Entry m a) : validatorsOffset a.preset + 16 ≤ a.extent := by
  apply Nat.le_trans _ (stateRoom he)
  cases a.preset <;> decide

theorem cursorEq (m : Memory) (a : Args) (i : Nat) :
    cursor m a i = a.state + baseOffset m a + 128*i := rfl

theorem cursorNext (m : Memory) (a : Args) (i : Nat) :
    cursor m a (i+1) = cursor m a i + 128 := by rw [cursorEq,cursorEq];omega

theorem cursorRoom (he : Entry m a) (lt : i < total m a) :
    a.state ≤ cursor m a i ∧ cursor m a i+128 ≤ a.state+a.extent ∧
      Fits (cursor m a i) 128 ∧ cursor m a i % 8 = 0 := by
  have bound : baseOffset m a + 128*total m a ≤ a.extent := he.extent
  have e := he.stateFit
  have s := he.stateAligned
  have o : baseOffset m a % 8 = 0 := he.aligned
  rw [cursorEq]
  unfold Fits at *
  omega

theorem liveStep :
    tally m a (i+1) = tally m a i + if live m a i then 1 else 0 := activeStep

theorem liveAt (he : Entry m a) (lt : i < total m a)
    (hs : SameBytes m b a.state a.extent) (ep : SameBytes m b a.epoch 8) :
    (u64At b (cursor m a i + 104) ≤ u64At b a.epoch ∧
    u64At b a.epoch < u64At b (cursor m a i + 112)) ↔ live m a i := by
  have h := cursorRoom he lt
  rw [sameWord (x := cursor m a i+104) hs (by omega) (by omega),
    sameWord (x := cursor m a i+112) hs (by omega) (by omega),
    show u64At b a.epoch = u64At m a.epoch from sameRead ep]
  rfl

theorem countRange (p : Preset) (n : Nat) : 1 ≤ countOf p n ∧ countOf p n ≤ 64 := by
  have le : maximum p ≤ 64 := by cases p <;> decide
  unfold countOf
  omega

theorem shiftCount (p : Preset) (n : Nat) (hn : n < 2^64) :
    ((addr n) >>> divisorShift p).toNat = n / 2^divisorShift p := by
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.shiftRight_eq_div_pow]

theorem clamp (p : Preset) (n : Nat) (hn : n < 2^64) :
    let v := ((addr n) >>> divisorShift p).toNat
    let r := if v < maximum p then v else maximum p
    (if r = 0 then 1 else r) = countOf p n := by
  dsimp only
  rw [shiftCount p n hn]
  unfold countOf
  have less (x y : Nat) : (if x < y then x else y) = min y x := by
    split
    · exact (Nat.min_eq_right (by omega)).symm
    · exact (Nat.min_eq_left (by omega)).symm
  rw [less]
  generalize min (maximum p) (n / 2^divisorShift p) = k
  split <;> omega

structure Scanning (m : Memory) (a : Args) (i : Nat) : Prop where
  index : i < total m a
  below : tally m a i < cutoff a.preset

structure Completed (m : Memory) (a : Args) (n : Nat) : Prop where
  bound : n < 2^64
  correct : answer m a = countOf a.preset n

theorem beginScan (hi : low a.preset ≤ total m a) : Scanning m a 0 := by
  have pos : 0 < low a.preset := by cases a.preset <;> decide
  refine ⟨by omega,?_⟩
  change 0 < cutoff a.preset
  cases a.preset <;> decide

theorem Scanning.bound (he : Entry m a) (loop : Scanning m a i) :
    tally m a i < 2^64 ∧ tally m a (i+1) < 2^64 := by
  have h := countLt he
  have k := loop.index
  have u : tally m a i ≤ i := activeBound
  have v : tally m a (i+1) ≤ i+1 := activeBound
  omega

theorem Scanning.done (he : Entry m a) (loop : Scanning m a i)
    (exit : cutoff a.preset ≤ tally m a (i+1) ∨ i+1 = total m a) :
    Completed m a (tally m a (i+1)) := by
  refine ⟨(loop.bound he).2,?_⟩
  rcases exit with h|h
  · rw [stop he (i := i+1) loop.index h, saturated h]
  · rw [h,scan he]

theorem Scanning.more (_loop : Scanning m a i)
    (below : tally m a (i+1) < cutoff a.preset)
    (left : total m a - (i+1) ≠ 0) : Scanning m a (i+1) :=
  ⟨by omega,below⟩

theorem short (he : Entry m a) (lo : total m a < low a.preset) :
    answer m a = 1 := small he lo

theorem writeResult (enough : required m a ≤ a.room)
    (out : HoldsU64 b a.out (answer m a)) : result m a 0 b := by
  rw [result,ite_eq_left enough]
  exact ⟨rfl,out⟩

theorem shortResult (short : a.room < required m a) (keep : SameBytes m b a.out 8) :
    result m a 1 b := by
  rw [result,ite_eq_right (Nat.not_le.mpr short)]
  exact ⟨rfl,keep⟩

end Lantern.Reference.GetCommitteeCountPerSlot
