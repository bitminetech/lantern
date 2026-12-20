import LanternProofs.RISCV64.AttestationScore.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.AttestationScore

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

theorem wide200 (δ : Preset) : isRVC (half δ 200) = false := by cases δ <;> decide

theorem decode200 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 200 (alu 30 30 14 .ADD) := by
  have h : word δ 200 = 0xef0f33 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide204 (δ : Preset) : isRVC (half δ 204) = false := by cases δ <;> decide

theorem decode204 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 204 (jump (-28)) := by
  have h : word δ 204 = 0xfe5ff06f := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide208 (δ : Preset) : isRVC (half δ 208) = false := by cases δ <;> decide

theorem decode208 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 208 (alu 30 30 14 .SUB) := by
  have h : word δ 208 = 0x40ef0f33 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide212 (δ : Preset) : isRVC (half δ 212) = false := by cases δ <;> decide

theorem decode212 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 212 (readAt 10 11 0) := by
  have h : word δ 212 = 0x5b503 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide216 (δ : Preset) : isRVC (half δ 216) = false := by cases δ <;> decide

theorem decode216 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 216 (br 30 10 32 .BNE) := by
  have h : word δ 216 = 0x2af1063 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide220 (δ : Preset) : isRVC (half δ 220) = false := by cases δ <;> decide

theorem decode220 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 220 (readAt 30 11 8) := by
  have h : word δ 220 = 0x85bf03 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide224 (δ : Preset) : isRVC (half δ 224) = false := by cases δ <;> decide

theorem decode224 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 224 (br 30 7 8 .BGEU) := by
  have h : word δ 224 = 0x7f7463 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide228 (δ : Preset) : isRVC (half δ 228) = false := by cases δ <;> decide

theorem decode228 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 228 (br 30 31 20 .BNE) := by
  have h : word δ 228 = 0x1ff1a63 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide232 (δ : Preset) : isRVC (half δ 232) = false := by cases δ <;> decide

theorem decode232 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 232 (readAt 30 13 16) := by
  have h : word δ 232 = 0x106bf03 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide236 (δ : Preset) : isRVC (half δ 236) = false := by cases δ <;> decide

theorem decode236 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 236 (alu 17 17 30 .ADD) := by
  have h : word δ 236 = 0x1e888b3 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.AttestationScore
