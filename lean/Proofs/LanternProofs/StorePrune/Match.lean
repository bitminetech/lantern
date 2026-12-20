import LanternProofs.StorePrune.Address

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
theorem nonzeroIndex (he : Entry m a) (hi : i < a.blocks) : addr (i+1) ≠ 0 := by
  have lim := (counts he).1
  unfold missing Ancestor.missing at lim
  exact fun h => Nat.succ_ne_zero i ((addrEq (x:=i+1) (p:=0) (by omega) (by decide)).mp h)

theorem prevIndex (i : Nat) : addr (i+1) - 1 = addr i := by
  rw [← addAddr]
  exact BitVec.add_sub_cancel _ _

theorem multAddr (i j : Nat) : addr i * addr j = addr (i*j) := (BitVec.ofNat_mul ..).symm

theorem matched_le (m : Memory) (a : Args) (i : Nat) : matched m a i ≤ 4 := by
  unfold matched;dsimp only;repeat' first | split | omega


theorem limb1_0 (_prior : 0 ≤ matched m a i) :
    (¬ (addr (u64At m (row a i+0)) = addr (u64At m (a.store+72)))) ↔ matched m a i < 1 := by
  simp only [addrEq (u64At_lt _ _) (u64At_lt _ _),matched,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at *
  repeat' first | split at * | omega

theorem limb1_1 (_prior : 1 ≤ matched m a i) :
    (¬ (addr (u64At m (row a i+8)) = addr (u64At m (a.store+80)))) ↔ matched m a i < 2 := by
  simp only [addrEq (u64At_lt _ _) (u64At_lt _ _),matched,Nat.add_assoc,Nat.reduceAdd] at *
  repeat' first | split at * | omega

theorem limb1_2 (_prior : 2 ≤ matched m a i) :
    (¬ (addr (u64At m (row a i+16)) = addr (u64At m (a.store+88)))) ↔ matched m a i < 3 := by
  simp only [addrEq (u64At_lt _ _) (u64At_lt _ _),matched,Nat.add_assoc,Nat.reduceAdd] at *
  repeat' first | split at * | omega

theorem limb1_3 (_prior : 3 ≤ matched m a i) :
    (¬ (addr (u64At m (row a i+24)) = addr (u64At m (a.store+96)))) ↔ matched m a i < 4 := by
  simp only [addrEq (u64At_lt _ _) (u64At_lt _ _),matched,Nat.add_assoc,Nat.reduceAdd] at *
  repeat' first | split at * | omega

theorem limb2_0 (_prior : 0 ≤ matched m a i) :
    (¬ (addr (u64At m (row a i+0)) = addr (u64At m (a.store+72)) ∧ addr (u64At m (row a i+8)) = addr (u64At m (a.store+80)))) ↔ matched m a i < 2 := by
  simp only [addrEq (u64At_lt _ _) (u64At_lt _ _),matched,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at *
  repeat' first | split at * | omega

theorem limb2_2 (_prior : 2 ≤ matched m a i) :
    (¬ (addr (u64At m (row a i+16)) = addr (u64At m (a.store+88)) ∧ addr (u64At m (row a i+24)) = addr (u64At m (a.store+96)))) ↔ matched m a i < 4 := by
  simp only [addrEq (u64At_lt _ _) (u64At_lt _ _),matched,Nat.add_assoc,Nat.reduceAdd] at *
  repeat' first | split at * | omega

end Lantern.Reference.StorePrune
