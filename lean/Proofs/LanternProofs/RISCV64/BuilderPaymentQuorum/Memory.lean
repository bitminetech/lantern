import LanternProofs.RISCV64.BuilderPaymentQuorum.Sample

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BuilderPaymentQuorum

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

open Lantern.Reference.BuilderPaymentQuorum

variable {k : Preset} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def mkEnv (k : Preset) (c : CPU) : Env :=
  { sail := sail k
    cpu := c
    base := 0x800bfa00
    textBytes := 124
    entryOffset := 0
    bound := 240
    calleeName := fun p =>
      if p = site.callee then "lantern_get_total_active_balance"
      else if p = site.epoch then "lantern_get_current_epoch"
      else if p = site.slot then "lantern_compute_epoch_at_slot"
      else ""
    view := StateAgrees cr (sail k) c
    board := ScalarBoard (sail k)
    placed := RAMWindow 0x800bfa00 126 ∧ (0x800bfa00 : Addr).toNat % 4 = 0 ∧
      ∀ i < 124, c.mem ((0x800bfa00 : Addr) + BitVec.ofNat 64 i) = linkedByte k site.hi site.lo i
    imageRead := ∀ q, Within 0x800bfa00 126 q → cr q 1 = true
    canRead := cr
    canWrite := cw
    execRun := SailDWalk cr 0 }

def env (k : Preset) := mkEnv k (cpu k)

theorem count (k : Preset) :
    GetTotalActiveBalance.validatorsCount (cells k).data sample = 0 := by
  cases k <;> decide

theorem entry (k : Preset) : Entry (cells k).data sample := by
  refine ⟨rfl,?_⟩
  · have off : GetTotalActiveBalance.validatorsPartOffset (cells k).data sample = 0x3948 := by
      cases k <;> decide
    have sc : GetTotalActiveBalance.scratchSize (cells k).data sample = 32 := by
      cases k <;> decide
    unfold GetTotalActiveBalance.entry GetTotalActiveBalance.layout
    rw [count,off,sc]
    refine ⟨by decide,by unfold Fits; decide,by decide,by decide,by unfold Fits; decide,
      ⟨by decide,?_,?_⟩,by decide,by unfold Fits; decide,by unfold Apart; decide,by unfold Apart; decide,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,
      ?_,by unfold Fits; decide,by decide,Nat.zero_le _,?_,?_,?_,rfl,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide⟩
    all_goals cases k <;> first | decide | unfold Fits; decide

theorem readRange (k : Preset) (p : BitVec 64) (hp : readable (cells k).data sample p) :
    0x81000000 ≤ p.toNat ∧ p.toNat < 0x83000000 := by
  unfold readable GetTotalActiveBalance.readable at hp
  rw [count] at hp
  change Within 0x81000000 0x1be8 p ∨ Within _ (128 * 0) p ∨ Within 0x82000000 8 p at hp
  unfold Within at hp
  omega


theorem memoryAt (k : Preset) (p : Addr) :
    (env k).cpu.mem p =
    if 0x800bfa00 ≤ p.toNat ∧ p.toNat < 0x800bfa00 + 124 then
      linkedByte k site.hi site.lo (p.toNat - 0x800bfa00)
    else if 0x800bf6e0 ≤ p.toNat ∧ p.toNat < 0x800bf6e0 + 226 then
      _root_.Lantern.RISCV64.lantern_get_total_active_balance.linkedByte .minimal site.hi1 site.lo1 (p.toNat - 0x800bf6e0)
    else if 0x800bf4b0 ≤ p.toNat ∧ p.toNat < 0x800bf4b0 + 22 then epochByte site (p.toNat - 0x800bf4b0)
    else if 0x800bf2f0 ≤ p.toNat ∧ p.toNat < 0x800bf2f0 + 10 then (slotCode site)[p.toNat - 0x800bf2f0]!.toBitVec
    else data.data p := rfl

theorem ownBytes (k : Preset) (i : Nat) (hi : i < 124) :
    (env k).cpu.mem ((env k).base + BitVec.ofNat 64 i) = linkedByte k site.hi site.lo i := by
  have hadd : ((env k).base + BitVec.ofNat 64 i).toNat = 0x800bfa00 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (env k).base.toNat = 0x800bfa00 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem activeBytes (k : Preset) (i : Nat) (hi : i < 226) :
    (env k).cpu.mem (site.callee + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_get_total_active_balance.linkedByte .minimal site.hi1 site.lo1 i := by
  have hadd : (site.callee + BitVec.ofNat 64 i).toNat = 0x800bf6e0 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.callee.toNat = 0x800bf6e0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem epochBytes (k : Preset) (i : Nat) (hi : i < 22) :
    (env k).cpu.mem (site.epoch + BitVec.ofNat 64 i) = epochByte site i := by
  have hadd : (site.epoch + BitVec.ofNat 64 i).toNat = 0x800bf4b0 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.epoch.toNat = 0x800bf4b0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem slotBytes (k : Preset) (i : Nat) (hi : i < 10) :
    (env k).cpu.mem (site.slot + BitVec.ofNat 64 i) = (slotCode site)[i]!.toBitVec := by
  have hadd : (site.slot + BitVec.ofNat 64 i).toNat = 0x800bf2f0 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.slot.toNat = 0x800bf2f0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memoryAt,hadd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

end Lantern.Proofs.RISCV64.BuilderPaymentQuorum
