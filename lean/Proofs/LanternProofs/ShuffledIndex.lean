import LanternReference.ShuffledIndex

namespace Lantern.Reference.ShuffledIndex
open Lantern.Models EthLib.Consensus.Shuffle
open GetRandaoMix (toEthLibPreset u64At_lt)

variable {m b : Memory} {a : Args} {n i k r : Nat}

def rounds (p : Preset) := (toEthLibPreset p).SHUFFLE_ROUND_COUNT.toNat

theorem roundBound (p : Preset) : rounds p < 256 := by cases p <;> decide

def prefixIndex (seed : Seed) (count index taken : Nat) :=
  (List.range taken).foldl (fun x j => indexRound seed count j x) index

theorem prefixZero (seed : Seed) : prefixIndex seed n i 0 = i := rfl

theorem prefixNext (seed : Seed) :
    prefixIndex seed n i (k+1) = indexRound seed n k (prefixIndex seed n i k) := by
  rw [prefixIndex,List.range_succ,List.foldl_append];rfl

theorem swapBound {p : Nat} {bit : Nat → Bool} (h : i < n) :
    swapOrNot n p bit i < n := by
  simp only [swapOrNot]
  split
  · exact Nat.mod_lt _ (by omega)
  · exact h

theorem prefixBound (seed : Seed) (h : i < n) (k : Nat) : prefixIndex seed n i k < n := by
  induction k with
  | zero => exact h
  | succ k ih => rw [prefixNext];exact swapBound ih

private theorem foldSame (seed : Seed) (count total : Nat) (js : List Nat)
    (bound : ∀ j ∈ js, j < total) (x : Nat) :
    js.foldl (fun y j =>
      swapOrNot count ((pivots total seed count).getD j 0)
        (fun p => bitAt (bucketBits seed j (p / 256)) p) y) x =
    js.foldl (fun y j => indexRound seed count j y) x := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    have hj := bound j (.head _)
    have val : (pivots total seed count).getD j 0 = pivot seed j count := by
      simp [Array.getD,pivots,hj]
    rw [List.foldl_cons,List.foldl_cons,val,ih (fun t ht => bound t (.tail _ ht))]
    rfl

theorem roundsEq (seed : Seed) (count index total : Nat) :
    shuffledIndex total seed count index = prefixIndex seed count index total := by
  unfold shuffledIndex shuffledIndexBy prefixIndex
  rw [show (pivots total seed count).size = total by simp [pivots]]
  exact foldSame _ _ _ _ (fun _ hj => List.mem_range.mp hj) _

theorem ofNatValue (h : n < 2^64) : (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

def Accepted (m : Memory) (a : Args) :=
  u64At m a.index < u64At m a.count ∧ u64At m a.count ≤ 2^40

def finalIndex (m : Memory) (a : Args) :=
  prefixIndex (seedAt m a.seed) (u64At m a.count) (u64At m a.index) (rounds a.preset)

theorem accepted (h : Accepted m a) :
    reference m a = .ok (UInt64.ofNat (finalIndex m a)) := by
  have hi := u64At_lt m a.index
  have hc := u64At_lt m a.count
  unfold reference EthLib.Consensus.computeShuffledIndex
  simp only [UInt64.lt_iff_toNat_lt,ofNatValue hi,ofNatValue hc,
    ite_eq_left h.1,ite_eq_left h.2,roundsEq,finalIndex,rounds]

theorem rejected (h : ¬ Accepted m a) : ∃ err, reference m a = .error err := by
  have hi := u64At_lt m a.index
  have hc := u64At_lt m a.count
  unfold reference EthLib.Consensus.computeShuffledIndex
  simp only [UInt64.lt_iff_toNat_lt,ofNatValue hi,ofNatValue hc]
  split
  · rename_i lt
    rw [ite_eq_right (fun small => h ⟨lt,small⟩)]
    exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem success (h : Accepted m a) (v : u64At b a.out = finalIndex m a) :
    result m a Status.OK b := by
  have fit : finalIndex m a < 2^64 := Nat.lt_trans (prefixBound _ h.1 _) (u64At_lt m _)
  refine .inl ⟨rfl,_,accepted h,?_⟩
  rw [ofNatValue fit]
  exact ⟨fit,v⟩

theorem failure (h : ¬Accepted m a) (same : SameBytes m b a.out 8) :
    result m a Status.INVALID_SHUFFLED_INDEX b := .inr ⟨rfl,rejected h,same⟩

end Lantern.Reference.ShuffledIndex
