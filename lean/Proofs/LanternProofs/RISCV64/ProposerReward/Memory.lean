import LanternProofs.RISCV64.ProposerReward.Sample

noncomputable section
namespace Lantern.Proofs.RISCV64.ProposerReward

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

open Lantern.Reference.GetProposerReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

open _root_.Lantern.Proofs.RISCV64.ValidatorReward (slotCode epochByte)

def mkEnv (c : CPU) : Env :=
  { sail := sail
    cpu := c
    base := 0x800bfc00
    textBytes := 40
    entryOffset := 0
    bound := 224
    calleeName := fun p =>
      if p = site.target then "lantern_get_base_reward"
      else if p = site.base.callee then "lantern_get_total_active_balance"
      else if p = site.base.epoch then "lantern_get_current_epoch"
      else if p = site.base.slot then "lantern_compute_epoch_at_slot"
      else if p = site.base.root then "lantern_integer_squareroot" else ""
    view := StateAgrees cr sail c
    board := ScalarBoard sail
    placed := RAMWindow 0x800bfc00 42 ∧ (0x800bfc00 : Addr).toNat % 4 = 0 ∧
      ∀ i < 40, c.mem ((0x800bfc00 : Addr) + BitVec.ofNat 64 i) = site.byte i
    imageRead := ∀ q, Within 0x800bfc00 42 q → cr q 1 = true
    canRead := cr
    canWrite := cw
    execRun := Walk cr }

def env := mkEnv cpu

theorem count :
    GetTotalActiveBalance.validatorsCount cells.data sample.toArgs = 1 := by
  decide

theorem entry : Entry cells.data sample := by
  refine ⟨rfl,?_⟩
  refine ⟨?_,by decide,by unfold Fits;decide,by unfold Apart;decide,by unfold Apart;decide,?_,?_⟩
  · have off : GetTotalActiveBalance.validatorsPartOffset cells.data sample.toArgs = 0x3948 := by
      decide
    have sc : GetTotalActiveBalance.scratchSize cells.data sample.toArgs = 40 := by
      decide
    unfold GetTotalActiveBalance.entry GetTotalActiveBalance.layout
    rw [count,off,sc]
    refine ⟨by decide,by unfold Fits; decide,by decide,by decide,by unfold Fits; decide,
      ⟨by decide,?_,?_⟩,by decide,by unfold Fits; decide,by unfold Apart; decide,by unfold Apart; decide,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,
      ?_,by unfold Fits; decide,by decide,by decide,?_,?_,?_,rfl,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide⟩
    all_goals first | decide | unfold Fits; decide

  · rw [count];decide
  · intro _
    have val : GetBaseReward.effective cells.data sample = 1 := by decide
    rw [val];decide

theorem readRange (p : BitVec 64) (hp : readable cells.data sample p) :
    0x81000000 ≤ p.toNat ∧ p.toNat < 0x83000000 := by
  unfold readable GetBaseReward.readable GetTotalActiveBalance.readable at hp
  have off : GetTotalActiveBalance.validatorsPartOffset cells.data sample.toArgs = 0x3948 := by decide
  rw [count,off] at hp
  change (Within 0x81000000 0x1be8 p ∨ Within 0x81003948 128 p ∨ Within 0x82000000 8 p) ∨
    Within 0x82200000 8 p at hp
  unfold Within at hp
  omega


theorem memoryAt (p : Addr) :
    env.cpu.mem p =
    if 0x800bfc00 ≤ p.toNat ∧ p.toNat < 0x800bfc00 + 40 then site.byte (p.toNat - 0x800bfc00)
    else if 0x800bfa00 ≤ p.toNat ∧ p.toNat < 0x800bfa00 + 108 then
      site.base.byte (p.toNat - 0x800bfa00)
    else if 0x800bf6e0 ≤ p.toNat ∧ p.toNat < 0x800bf6e0 + 226 then
      _root_.Lantern.RISCV64.lantern_get_total_active_balance.linkedByte .minimal site.base.hi1 site.base.lo1 (p.toNat - 0x800bf6e0)
    else if 0x800bf4b0 ≤ p.toNat ∧ p.toNat < 0x800bf4b0 + 22 then epochByte site.base (p.toNat - 0x800bf4b0)
    else if 0x800bf2f0 ≤ p.toNat ∧ p.toNat < 0x800bf2f0 + 10 then (slotCode site.base)[p.toNat - 0x800bf2f0]!.toBitVec
    else if 0x800bf000 ≤ p.toNat ∧ p.toNat < 0x800bf000 + 50 then _root_.Lantern.Proofs.RISCV64.lantern_integer_squareroot.linkedByte (p.toNat - 0x800bf000)
    else data.data p := rfl

theorem ownBytes (i : Nat) (hi : i < 40) :
    env.cpu.mem (env.base + BitVec.ofNat 64 i) = site.byte i := by
  have hadd : (env.base + BitVec.ofNat 64 i).toNat = 0x800bfc00 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show env.base.toNat = 0x800bfc00 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem baseBytes (i : Nat) (hi : i < 108) :
    env.cpu.mem (site.target + BitVec.ofNat 64 i) = site.base.byte i := by
  have hadd : (site.target + BitVec.ofNat 64 i).toNat = 0x800bfa00 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.target.toNat = 0x800bfa00 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem activeBytes (i : Nat) (hi : i < 226) :
    env.cpu.mem (site.base.callee + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_get_total_active_balance.linkedByte .minimal site.base.hi1 site.base.lo1 i := by
  have hadd : (site.base.callee + BitVec.ofNat 64 i).toNat = 0x800bf6e0 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.base.callee.toNat = 0x800bf6e0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem epochBytes (i : Nat) (hi : i < 22) :
    env.cpu.mem (site.base.epoch + BitVec.ofNat 64 i) = epochByte site.base i := by
  have hadd : (site.base.epoch + BitVec.ofNat 64 i).toNat = 0x800bf4b0 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.base.epoch.toNat = 0x800bf4b0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem slotBytes (i : Nat) (hi : i < 10) :
    env.cpu.mem (site.base.slot + BitVec.ofNat 64 i) = (slotCode site.base)[i]!.toBitVec := by
  have hadd : (site.base.slot + BitVec.ofNat 64 i).toNat = 0x800bf2f0 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.base.slot.toNat = 0x800bf2f0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem rootBytes (i : Nat) (hi : i < 50) :
    env.cpu.mem (site.base.root + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_integer_squareroot.linkedByte i := by
  have hadd : (site.base.root + BitVec.ofNat 64 i).toNat = 0x800bf000 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.base.root.toNat = 0x800bf000 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

end Lantern.Proofs.RISCV64.ProposerReward
