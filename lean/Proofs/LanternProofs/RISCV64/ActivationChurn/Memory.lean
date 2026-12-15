import LanternProofs.RISCV64.ActivationChurn.Sample

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

open Lantern.Proofs.RISCV64.BalanceChurn (SailDWalk)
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

open Lantern.Reference.ActivationChurn

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def mkEnv (k : Kind) (c : CPU) : Env :=
  { sail := sail k
    cpu := c
    base := 0x800bfe00
    textBytes := (length k)
    entryOffset := 0
    bound := 224
    calleeName := fun p =>
      if p = (site k).target then (Lantern.Reference.BalanceChurn.spec k).name
      else if p = Lantern.Proofs.RISCV64.BalanceChurn.site.callee then "lantern_get_total_active_balance"
      else if p = Lantern.Proofs.RISCV64.BalanceChurn.site.epoch then "lantern_get_current_epoch"
      else if p = Lantern.Proofs.RISCV64.BalanceChurn.site.slot then "lantern_compute_epoch_at_slot"
      else ""
    view := StateAgrees cr (sail k) c
    board := ScalarBoard (sail k)
    placed := RAMWindow 0x800bfe00 (extent k) ∧ (0x800bfe00 : Addr).toNat % 4 = 0 ∧
      ∀ i < (length k), c.mem ((0x800bfe00 : Addr) + BitVec.ofNat 64 i) = linkedByte k (site k).hi (site k).lo i
    imageRead := ∀ q, Within 0x800bfe00 (extent k) q → cr q 1 = true
    canRead := cr
    canWrite := cw
    execRun := SailDWalk cr 0 }

def env (k : Kind) := mkEnv k (cpu k)

theorem count (k : Kind) :
    GetTotalActiveBalance.validatorsCount (cells k).data sample.toBalance = 0 := by
  cases k <;> decide

theorem entry (k : Kind) : Entry k (cells k).data sample := by
  refine ⟨?_,?_,by unfold Fits; decide,by decide,by unfold Apart; decide,
    by unfold Apart; decide,?_⟩
  · cases k <;> simp [Lantern.Reference.BalanceChurn.supported,sample,Lantern.Proofs.RISCV64.BalanceChurn.sample]
  · have off : GetTotalActiveBalance.validatorsPartOffset (cells k).data sample.toBalance = 0x3948 := by
      cases k <;> decide
    have sc : GetTotalActiveBalance.scratchSize (cells k).data sample.toBalance = 32 := by
      cases k <;> decide
    unfold GetTotalActiveBalance.entry GetTotalActiveBalance.layout
    rw [count,off,sc]
    refine ⟨by decide,by unfold Fits; decide,by decide,by decide,by unfold Fits; decide,
      ⟨by decide,?_,?_⟩,by decide,by unfold Fits; decide,by unfold Apart; decide,by unfold Apart; decide,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,
      ?_,by unfold Fits; decide,by decide,Nat.zero_le _,?_,?_,?_,rfl,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide⟩
    all_goals cases k <;> first | decide | unfold Fits; decide
  · cases k <;> decide

theorem readRange (k : Kind) (p : BitVec 64) (hp : readable k (cells k).data sample p) :
    0x81000000 ≤ p.toNat ∧ p.toNat < 0x83000000 := by
  rcases hp with hp|hc
  rotate_left
  · change Within (0x81800000 + capOffset k) 8 p at hc
    have : capOffset k ≤ 1384 := by cases k <;> decide
    unfold Within at hc; omega
  unfold Lantern.Reference.BalanceChurn.readable GetTotalActiveBalance.readable at hp
  rw [count] at hp
  have bound : Lantern.Reference.BalanceChurn.divisorOffset k ≤ 1368 := by cases k <;> decide
  change (Within 0x81000000 0x1be8 p ∨ Within _ (128 * 0) p ∨ Within 0x82000000 8 p) ∨
    Within (0x81800000 + Lantern.Reference.BalanceChurn.divisorOffset k) 8 p ∨ Within (0x81800000 + 176) 8 p at hp
  unfold Within at hp
  omega



theorem memAt (k : Kind) (p : Addr) :
    (env k).cpu.mem p =
    if 0x800bfe00 ≤ p.toNat ∧ p.toNat < 0x800bfe00 + length k then
      linkedByte k (site k).hi (site k).lo (p.toNat - 0x800bfe00)
    else (Lantern.Proofs.RISCV64.BalanceChurn.env k).cpu.mem p := rfl

theorem lower (k : Kind) (p : Addr) (hp : p.toNat < 0x800bfe00) :
    (env k).cpu.mem p = (Lantern.Proofs.RISCV64.BalanceChurn.env k).cpu.mem p := by
  rw [memAt,ite_eq_right (by omega)]
theorem ownBytes (k : Kind) (i : Nat) (hi : i < (length k)) :
    (env k).cpu.mem ((env k).base + BitVec.ofNat 64 i) = linkedByte k (site k).hi (site k).lo i := by
  have : length k ≤ 50 := by cases k <;> decide
  have hadd : ((env k).base + BitVec.ofNat 64 i).toNat = 0x800bfe00 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (env k).base.toNat = 0x800bfe00 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memAt,hadd,ite_eq_left (by omega),Nat.add_sub_cancel_left]


theorem nestedOwn (k : Kind) (i : Nat) (hi : i < 74) :
    (env k).cpu.mem ((site k).target + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.BalanceChurn.linkedByte k Lantern.Proofs.RISCV64.BalanceChurn.site.hi Lantern.Proofs.RISCV64.BalanceChurn.site.lo i := by
  rw [lower]
  · rw [show (site k).target = (Lantern.Proofs.RISCV64.BalanceChurn.env k).base from rfl,Lantern.Proofs.RISCV64.BalanceChurn.ownBytes k i hi]
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (site k).target.toNat = 0x800bfa00 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem nestedActive (k : Kind) (i : Nat) (hi : i < 226) :
    (env k).cpu.mem (Lantern.Proofs.RISCV64.BalanceChurn.site.callee + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_get_total_active_balance.linkedByte .minimal Lantern.Proofs.RISCV64.BalanceChurn.site.hi1 Lantern.Proofs.RISCV64.BalanceChurn.site.lo1 i := by
  rw [lower]
  · exact Lantern.Proofs.RISCV64.BalanceChurn.activeBytes k i hi
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat,show Lantern.Proofs.RISCV64.BalanceChurn.site.callee.toNat = 0x800bf6e0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem nestedEpoch (k : Kind) (i : Nat) (hi : i < 22) :
    (env k).cpu.mem (Lantern.Proofs.RISCV64.BalanceChurn.site.epoch + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.BalanceChurn.epochByte Lantern.Proofs.RISCV64.BalanceChurn.site i := by
  rw [lower]
  · exact Lantern.Proofs.RISCV64.BalanceChurn.epochBytes k i hi
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat,show Lantern.Proofs.RISCV64.BalanceChurn.site.epoch.toNat = 0x800bf4b0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem nestedSlot (k : Kind) (i : Nat) (hi : i < 10) :
    (env k).cpu.mem (Lantern.Proofs.RISCV64.BalanceChurn.site.slot + BitVec.ofNat 64 i) = (Lantern.Proofs.RISCV64.BalanceChurn.slotCode Lantern.Proofs.RISCV64.BalanceChurn.site)[i]!.toBitVec := by
  rw [lower]
  · exact Lantern.Proofs.RISCV64.BalanceChurn.slotBytes k i hi
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat,show Lantern.Proofs.RISCV64.BalanceChurn.site.slot.toNat = 0x800bf2f0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

end Lantern.Proofs.RISCV64.ActivationChurn
