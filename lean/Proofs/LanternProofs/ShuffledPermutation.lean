import LanternReference.ShuffledPermutation
import LanternProofs.ShuffledIndexMath

namespace Lantern.Reference.ShuffledPermutation
open Lantern.Models EthLib.Consensus.Shuffle
open ShuffledIndex (rounds prefixIndex prefixBound prefixNext seedAt Seed ofNatValue)
open GetRandaoMix (toEthLibPreset u64At_lt)
variable {m b : Memory} {a : Args} {n i k r : Nat}

def indices (seed : Seed) (n k : Nat) :=
  (List.range k).foldl (fun xs j => round seed n j xs) (Array.range n)

theorem indicesNext (seed : Seed) :
    indices seed n (k+1) = round seed n k (indices seed n k) := by
  rw [indices,List.range_succ,List.foldl_append];rfl

theorem indicesSize (seed : Seed) (n k : Nat) : (indices seed n k).size = n := by
  induction k with
  | zero => simp [indices]
  | succ k ih => rw [indicesNext];simp [round,ih]

theorem roundValue (seed : Seed) (k : Nat) (xs : Array Nat) (hi : i < xs.size)
    (bound : xs[i] < n) : (round seed n k xs)[i]'(by simpa [round] using hi) =
      indexRound seed n k xs[i] := by
  have pos := ShuffledIndex.positionBound (p := pivot seed k n) bound
  have lt : ShuffledIndex.position xs[i] n (pivot seed k n) / 256 < n/256 + 1 := by omega
  unfold ShuffledIndex.position ShuffledIndex.candidate at lt
  simp [round,indexRound,swapOrNot,Array.getD,lt]

theorem indicesValue (seed : Seed) (k : Nat) (hi : i < n) :
    (indices seed n k)[i]'(by rw [indicesSize];exact hi) = prefixIndex seed n i k := by
  induction k with
  | zero => simp [indices,ShuffledIndex.prefixZero]
  | succ k ih =>
    simp only [indicesNext,prefixNext]
    rw [roundValue seed k _ (by rw [indicesSize];exact hi) (by rw [ih];exact prefixBound seed hi k),ih]

theorem accepted (h : u64At m a.count ≤ 2^40) :
    reference m a = .ok ((indices (seedAt m a.seed) (u64At m a.count) (rounds a.preset)).map UInt64.ofNat) := by
  unfold reference EthLib.Consensus.computeShuffledPermutation
  rw [ofNatValue (u64At_lt m a.count),ite_eq_left h]
  rfl

theorem rejected (h : ¬u64At m a.count ≤ 2^40) : ∃ err, reference m a = .error err := by
  unfold reference EthLib.Consensus.computeShuffledPermutation
  rw [ofNatValue (u64At_lt m a.count),ite_eq_right h]
  exact ⟨_,rfl⟩

end Lantern.Reference.ShuffledPermutation
