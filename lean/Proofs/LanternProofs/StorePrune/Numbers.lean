import LanternProofs.StorePrune.Match

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
theorem blocksFit (he : Entry m a) : a.blocks < 2^64 :=
  Nat.lt_trans (counts he).1 (by decide)

theorem remapFit (he : Entry m a) (hi : i < a.blocks) : remap m a f i < 2^64 := by
  rw [remap,ite_eq_left hi]
  split
  · exact Nat.lt_of_le_of_lt (rank_le _ _ _ _) (Nat.lt_trans hi (blocksFit he))
  · decide

theorem voterNext (a : Args) (i : Nat) : addr (voter a i) + 32 = addr (voter a (i+1)) := by
  rw [show voter a (i+1) = voter a i + 32 by unfold voter;omega]
  exact addAddr _ 32

theorem voteLeft (he : Entry m a) (hi : i < a.validators) : addr (a.validators-i) ≠ 0 := by
  have fit := (counts he).2.2.1
  exact fun bad => (Nat.ne_of_gt (Nat.sub_pos_of_lt hi)) ((addrEq (x:=a.validators-i) (p:=0) (by omega) (by decide)).mp bad)

theorem voteDec (hi : i < a.validators) : addr (a.validators-i) - 1 = addr (a.validators-(i+1)) := by
  rw [show a.validators-i = a.validators-(i+1)+1 by omega,prevIndex]

theorem cellAddr (a : Args) (i : Nat) :
    addr (table a) + addr i * 8 = addr (cell a i) := by
  unfold cell
  rw [Nat.mul_comm 8,← addAddr]
  exact congrArg (addr (table a) + ·) (multAddr i 8)

theorem cellShift (a : Args) (i : Nat) :
    addr (table a) + (addr i <<< (3 : Nat)) = addr (cell a i) := by
  rw [prod8,addAddr,cell]

theorem cellAdd (a : Args) (i : Nat) :
    addr (8*i) + addr (table a) = addr (cell a i) := by
  rw [BitVec.add_comm,addAddr,cell]

theorem incAddr (i : Nat) : addr i + 1 = addr (i+1) := addAddr _ 1

end Lantern.Reference.StorePrune
