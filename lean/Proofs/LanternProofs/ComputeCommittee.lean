import LanternReference.ComputeCommittee
import LanternProofs.ShuffledPermutation

namespace Lantern.Reference.ComputeCommittee
open Lantern.Models Lantern.Contract
open ShuffledIndex (seedAt prefixIndex prefixBound rounds ofNatValue)
open ShuffledPermutation (indices indicesSize indicesValue)
open EthLib.Consensus (ShuffleError computeCommittee computeShuffledPermutation shuffledCommittee)
open GetRandaoMix (u64At_lt toEthLibPreset)
variable {m b : Memory} {a : Args} {i j : Nat}

set_option maxHeartbeats 350000
abbrev Products (m : Memory) (a : Args) :=
  u64At m a.index + 1 < 2^64 ∧ len m a * (u64At m a.index + 1) < 2^64

def Valid (m : Memory) (a : Args) :=
  u64At m a.count ≠ 0 ∧ Products m a ∧ ¬(start m a < stop m a ∧ len m a < stop m a)

theorem order (m : Memory) (a : Args) : start m a ≤ stop m a := by
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem widthLe (v : Valid m a) : width m a ≤ len m a := by
  have := v.2.2
  unfold width
  omega

theorem inRange (v : Valid m a) (hi : i < width m a) : start m a + i < len m a := by
  have := v.2.2
  unfold width at hi
  omega

def selected (m : Memory) (a : Args) (i : Nat) :=
  prefixIndex (seedAt m a.seed) (len m a) (start m a + i) (rounds a.preset)
def memberAt (m : Memory) (a : Args) (i : Nat) := value m a (selected m a i)
def members (m : Memory) (a : Args) :=
  ((List.range (width m a)).map fun i => UInt64.ofNat (memberAt m a i)).toArray

theorem selectedLt (v : Valid m a) (hi : i < width m a) : selected m a i < len m a :=
  prefixBound _ (inRange v hi) _

theorem inputSize (m : Memory) (a : Args) : (inputs m a).size = len m a := by simp [inputs]
theorem membersSize (m : Memory) (a : Args) : (members m a).size = width m a := by simp [members]

def shuffled (m : Memory) (a : Args) :=
  (indices (seedAt m a.seed) (len m a) (rounds a.preset)).map UInt64.ofNat

theorem selectedValue (v : Valid m a) (hi : i < width m a) :
    ((shuffled m a).getD (start m a + i) 0).toNat = selected m a i := by
  have lt := inRange v hi
  have fit := Nat.lt_trans (selectedLt v hi) (u64At_lt m (a.input+16))
  unfold shuffled
  unfold selected at fit ⊢
  simp [Array.getD,indicesSize,lt,indicesValue _ _ lt,Nat.mod_eq_of_lt fit]

theorem inputValue (hi : i < len m a) :
    (inputs m a).getD i 0 = UInt64.ofNat (value m a i) := by
  simp [Array.getD,inputs,hi]

private theorem bindOk {α β : Type} (x : α) (f : α → Except ShuffleError β) :
    (Except.ok x >>= f) = f x := rfl

theorem refEq (h : Entry m a) : reference m a =
    shuffledCommittee (inputs m a) (shuffled m a) (UInt64.ofNat (u64At m a.index))
      (UInt64.ofNat (u64At m a.count)) := by
  have sh : computeShuffledPermutation (toEthLibPreset a.preset) (UInt64.ofNat (inputs m a).size)
      (seedAt m a.seed) = .ok (shuffled m a) := by
    unfold computeShuffledPermutation
    rw [inputSize,ofNatValue (n := len m a) (u64At_lt m (a.input+16)),ite_eq_left h.inputLimit]
    rfl
  unfold reference computeCommittee
  rw [sh,bindOk]

theorem countZero (m : Memory) (a : Args) :
    UInt64.ofNat (u64At m a.count) = 0 ↔ u64At m a.count = 0 := by
  rw [← UInt64.toNat_inj,ofNatValue (u64At_lt m a.count)]
  rfl

def slice (m : Memory) (a : Args) :=
  ((List.range (width m a)).map fun i =>
    (inputs m a).getD ((shuffled m a).getD (start m a+i) 0).toNat 0).toArray

theorem sliceEq (v : Valid m a) : slice m a = members m a := by
  unfold slice members
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i hi
  have iw : i < width m a := List.mem_range.mp hi
  rw [selectedValue v iw,inputValue (selectedLt v iw)]
  rfl

theorem accepted (h : Entry m a) (v : Valid m a) :
    reference m a = .ok (members m a) := by
  rw [refEq h]
  unfold shuffledCommittee
  dsimp only
  simp only [countZero,ite_eq_right v.1,inputSize,ofNatValue (u64At_lt m a.index),ofNatValue (u64At_lt m a.count)]
  have fit := v.2.1
  have good := v.2.2
  unfold Products at fit
  unfold start stop at good
  rw [← sliceEq v]
  simp only [fit,good,↓reduceIte]
  rfl

theorem rejected (h : Entry m a) (v : ¬Valid m a) :
    ∃ err, reference m a = .error err ∧
      (if u64At m a.count = 0 then Status.INVALID_SHUFFLED_INDEX
       else if Products m a then Status.INVALID_SHUFFLED_INDEX else Status.INVALID_OVERFLOW) =
       errorStatus err := by
  rw [refEq h]
  unfold shuffledCommittee
  dsimp only
  by_cases hc : u64At m a.count = 0
  · simp only [hc,↓reduceIte]
    exact ⟨_,rfl,rfl⟩
  simp only [countZero,hc,↓reduceIte,inputSize,ofNatValue (u64At_lt m a.index),ofNatValue (u64At_lt m a.count)]
  by_cases fit : Products m a
  · have bad := Classical.byContradiction (fun hh => v ⟨hc,fit,hh⟩)
    unfold Products at *
    unfold start stop at bad
    simp [fit,bad]
    exact ⟨_,rfl,rfl⟩
  · unfold Products at *
    simp [fit]
    exact ⟨_,rfl,rfl⟩

end Lantern.Reference.ComputeCommittee
