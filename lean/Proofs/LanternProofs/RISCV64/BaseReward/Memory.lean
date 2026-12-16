import LanternProofs.RISCV64.BaseReward.Sample

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BaseReward

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetBaseRewardPerIncrement

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def mkEnv (c : CPU) : Env :=
  { sail := sail
    cpu := c
    base := 0x800bfa00
    textBytes := 60
    entryOffset := 0
    bound := 176
    calleeName := fun p =>
      if p = site.callee then "lantern_get_total_active_balance"
      else if p = site.epoch then "lantern_get_current_epoch"
      else if p = site.slot then "lantern_compute_epoch_at_slot"
      else if p = site.root then "lantern_integer_squareroot" else ""
    view := StateAgrees cr sail c
    board := ScalarBoard sail
    placed := RAMWindow 0x800bfa00 62 ∧ (0x800bfa00 : Addr).toNat % 4 = 0 ∧
      ∀ i < 60, c.mem ((0x800bfa00 : Addr) + BitVec.ofNat 64 i) = linkedByte site.hi site.lo site.rh site.rl i
    imageRead := ∀ q, Within 0x800bfa00 62 q → cr q 1 = true
    canRead := cr
    canWrite := cw
    execRun := SailDWalk cr 0 }

def env := mkEnv cpu

theorem count :
    GetTotalActiveBalance.validatorsCount cells.data sample = 0 := by
  decide

theorem entry : Entry cells.data sample := by
  refine ⟨by decide,?_⟩
  · have off : GetTotalActiveBalance.validatorsPartOffset cells.data sample = 0x3948 := by
      decide
    have sc : GetTotalActiveBalance.scratchSize cells.data sample = 32 := by
      decide
    unfold GetTotalActiveBalance.entry GetTotalActiveBalance.layout
    rw [count,off,sc]
    refine ⟨by decide,by unfold Fits; decide,by decide,by decide,by unfold Fits; decide,
      ⟨by decide,?_,?_⟩,by decide,by unfold Fits; decide,by unfold Apart; decide,by unfold Apart; decide,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,
      ?_,by unfold Fits; decide,by decide,Nat.zero_le _,?_,?_,?_,rfl,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide⟩
    all_goals first | decide | unfold Fits; decide

theorem readRange (p : BitVec 64) (hp : readable cells.data sample p) :
    0x81000000 ≤ p.toNat ∧ p.toNat < 0x83000000 := by
  unfold readable GetTotalActiveBalance.readable at hp
  rw [count] at hp
  change Within 0x81000000 0x1be8 p ∨ Within _ (128 * 0) p ∨ Within 0x82000000 8 p at hp
  unfold Within at hp
  omega


theorem memoryAt (p : Addr) :
    env.cpu.mem p =
    if 0x800bfa00 ≤ p.toNat ∧ p.toNat < 0x800bfa00 + 60 then
      linkedByte site.hi site.lo site.rh site.rl (p.toNat - 0x800bfa00)
    else if 0x800bf6e0 ≤ p.toNat ∧ p.toNat < 0x800bf6e0 + 226 then
      _root_.Lantern.RISCV64.lantern_get_total_active_balance.linkedByte .minimal site.hi1 site.lo1 (p.toNat - 0x800bf6e0)
    else if 0x800bf4b0 ≤ p.toNat ∧ p.toNat < 0x800bf4b0 + 22 then epochByte site (p.toNat - 0x800bf4b0)
    else if 0x800bf2f0 ≤ p.toNat ∧ p.toNat < 0x800bf2f0 + 10 then (slotCode site)[p.toNat - 0x800bf2f0]!.toBitVec
    else if 0x800bf000 ≤ p.toNat ∧ p.toNat < 0x800bf000 + 50 then _root_.Lantern.Proofs.RISCV64.lantern_integer_squareroot.linkedByte (p.toNat - 0x800bf000)
    else data.data p := rfl

theorem ownBytes (i : Nat) (hi : i < 60) :
    env.cpu.mem (env.base + BitVec.ofNat 64 i) = linkedByte site.hi site.lo site.rh site.rl i := by
  have hadd : (env.base + BitVec.ofNat 64 i).toNat = 0x800bfa00 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show env.base.toNat = 0x800bfa00 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem activeBytes (i : Nat) (hi : i < 226) :
    env.cpu.mem (site.callee + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_get_total_active_balance.linkedByte .minimal site.hi1 site.lo1 i := by
  have hadd : (site.callee + BitVec.ofNat 64 i).toNat = 0x800bf6e0 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.callee.toNat = 0x800bf6e0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem epochBytes (i : Nat) (hi : i < 22) :
    env.cpu.mem (site.epoch + BitVec.ofNat 64 i) = epochByte site i := by
  have hadd : (site.epoch + BitVec.ofNat 64 i).toNat = 0x800bf4b0 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.epoch.toNat = 0x800bf4b0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem slotBytes (i : Nat) (hi : i < 10) :
    env.cpu.mem (site.slot + BitVec.ofNat 64 i) = (slotCode site)[i]!.toBitVec := by
  have hadd : (site.slot + BitVec.ofNat 64 i).toNat = 0x800bf2f0 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.slot.toNat = 0x800bf2f0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem rootBytes (i : Nat) (hi : i < 50) :
    env.cpu.mem (site.root + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_integer_squareroot.linkedByte i := by
  have hadd : (site.root + BitVec.ofNat 64 i).toNat = 0x800bf000 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.root.toNat = 0x800bf000 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

end Lantern.Proofs.RISCV64.BaseReward
