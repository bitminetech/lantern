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

theorem wide40 (δ : Preset) : isRVC (half δ 40) = false := by cases δ <;> decide

theorem decode40 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 40 (br 17 6 16 .BNE) := by
  have h : word δ 40 = 0x689863 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide44 (δ : Preset) : isRVC (half δ 44) = false := by cases δ <;> decide

theorem decode44 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 44 (readAt 17 15 16) := by
  have h : word δ 44 = 0x107b883 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide48 (δ : Preset) : isRVC (half δ 48) = false := by cases δ <;> decide

theorem decode48 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 48 (alu 14 14 17 .ADD) := by
  have h : word δ 48 = 0x1170733 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide52 (δ : Preset) : isRVC (half δ 52) = false := by cases δ <;> decide

theorem decode52 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 52 (br 14 17 120 .BLTU) := by
  have h : word δ 52 = 0x7176c63 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide56 (δ : Preset) : isRVC (half δ 56) = false := by cases δ <;> decide

theorem decode56 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 56 (addi 15 15 32) := by
  have h : word δ 56 = 0x2078793 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide60 (δ : Preset) : isRVC (half δ 60) = false := by cases δ <;> decide

theorem decode60 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 60 (addi 16 16 4095) := by
  have h : word δ 60 = 0xfff80813 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide64 (δ : Preset) : isRVC (half δ 64) = false := by cases δ <;> decide

theorem decode64 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 64 (jump (-40)) := by
  have h : word δ 64 = 0xfd9ff06f := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide68 (δ : Preset) : isRVC (half δ 68) = false := by cases δ <;> decide

theorem decode68 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 68 (readAt 17 12 0) := by
  have h : word δ 68 = 0x63883 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide72 (δ : Preset) : isRVC (half δ 72) = false := by cases δ <;> decide

theorem decode72 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 72 (br 14 17 72 .BGEU) := by
  have h : word δ 72 = 0x5177463 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide76 (δ : Preset) : isRVC (half δ 76) = false := by cases δ <;> decide

theorem decode76 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 76 (readAt 12 11 64) := by
  have h : word δ 76 = 0x405b603 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.BoostApplies
