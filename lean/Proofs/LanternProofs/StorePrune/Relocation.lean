import LanternProofs.StorePrune.Numbers

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
theorem rowEq (he : Entry m a) (hi : i < a.blocks) (hj : j < a.blocks) :
    addr (row a i) = addr (row a j) ↔ i = j := by
  have fit (k : Nat) (hk : k < a.blocks) : row a k < 2^64 := by
    have lim := (rowBounds he hk).2.2
    have sz := stride_bounds a.preset
    unfold Fits at lim;omega
  rw [addrEq (fit i hi) (fit j hj)]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have sz := stride_bounds a.preset
  by_cases ij : i < j
  · have := separated a ij;omega
  by_cases ji : j < i
  · have := separated a ji;omega
  omega

theorem indexBound (he : Entry m a) (hi : i < a.blocks) (live : keep m a f i) :
    parentIndex m a f i < 2^64 ∧ payloadIndex m a f i < 2^64 := by
  constructor
  · unfold parentIndex
    split
    · decide
    · rename_i ne
      exact remapFit he (Nat.lt_trans (parentLive he hi ne live).2.1 hi)
  · unfold payloadIndex
    rcases he.links i hi with h|h
    · have ge := Nat.not_lt.mpr (Nat.le_of_lt (counts he).1)
      rw [h,remap,ite_eq_right ge];decide
    · exact remapFit he h

theorem wordsFit (a : Args) :
    0 < stride a.preset / 8 ∧ stride a.preset / 8 ≤ 72 ∧ (8 * (stride a.preset / 8)) = stride a.preset := by
  have := stride_bounds a.preset;omega

theorem wordNext (a : Args) (i k : Nat) :
    addr (row a i + 8 * k) + 8 = addr (row a i + 8 * (k+1)) := by
  rw [show row a i + 8 * (k+1) = row a i + 8 * k + 8 by omega]
  exact addAddr _ 8

end Lantern.Reference.StorePrune
