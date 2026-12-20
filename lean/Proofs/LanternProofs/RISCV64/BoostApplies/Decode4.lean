import LanternProofs.RISCV64.BoostApplies.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.BoostApplies

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BoostApplies
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

theorem wide160 (δ : Preset) : isRVC (half δ 160) = false := by cases δ <;> decide

theorem decode160 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 160 (addi 10 0 0) := by
  have h : word δ 160 = 0x513 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide164 (δ : Preset) : isRVC (half δ 164) = false := by cases δ <;> decide

theorem decode164 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 164 (publish 10 13 0) := by
  have h : word δ 164 = 0xa6b023 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide168 (δ : Preset) : isRVC (half δ 168) = false := by cases δ <;> decide

theorem decode168 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 168 (return32) := by
  have h : word δ 168 = 0x8067 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide172 (δ : Preset) : isRVC (half δ 172) = false := by cases δ <;> decide

theorem decode172 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 172 (addi 10 0 4) := by
  have h : word δ 172 = 0x400513 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide176 (δ : Preset) : isRVC (half δ 176) = false := by cases δ <;> decide

theorem decode176 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 176 (return32) := by
  have h : word δ 176 = 0x8067 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide180 (δ : Preset) : isRVC (half δ 180) = false := by cases δ <;> decide

theorem decode180 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 180 (addi 10 0 31) := by
  have h : word δ 180 = 0x1f00513 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide184 (δ : Preset) : isRVC (half δ 184) = false := by cases δ <;> decide

theorem decode184 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 184 (return32) := by
  have h : word δ 184 = 0x8067 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.BoostApplies
