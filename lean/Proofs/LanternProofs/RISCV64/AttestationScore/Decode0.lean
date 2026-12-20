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

theorem wide0 (δ : Preset) : isRVC (half δ 0) = false := by cases δ <;> decide

theorem decode0 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 0 (readAt 14 10 264) := by
  have h : word δ 0 = 0x10853703 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide4 (δ : Preset) : isRVC (half δ 4) = false := by cases δ <;> decide

theorem decode4 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 4 (alu 14 14 10 .ADD) := by
  have h : word δ 4 = 0xa70733 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide8 (δ : Preset) : isRVC (half δ 8) = false := by cases δ <;> decide

theorem decode8 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 8 (readAt 15 11 0) := by
  have h : word δ 8 = 0x5b783 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide12 (δ : Preset) : isRVC (half δ 12) = false := by cases δ <;> decide

theorem decode12 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 12 (alu 15 15 14 .ADD) := by
  have h : word δ 12 = 0xe787b3 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide16 (δ : Preset) : isRVC (half δ 16) = false := by cases δ <;> decide

theorem decode16 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 16 (readAt 15 15 64) := by
  have h : word δ 16 = 0x407b783 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide20 (δ : Preset) : isRVC (half δ 20) = false := by cases δ <;> decide

theorem decode20 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 20 (readAt 13 10 280) := by
  have h : word δ 20 = 0x11853683 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide24 (δ : Preset) : isRVC (half δ 24) = false := by cases δ <;> decide

theorem decode24 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 24 (alu 13 13 10 .ADD) := by
  have h : word δ 24 = 0xa686b3 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide28 (δ : Preset) : isRVC (half δ 28) = false := by cases δ <;> decide

theorem decode28 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 28 (readAt 16 10 288) := by
  have h : word δ 28 = 0x12053803 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide32 (δ : Preset) : isRVC (half δ 32) = false := by cases δ <;> decide

theorem decode32 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 32 (alu 16 16 16 .ADD) := by
  have h : word δ 32 = 0x1080833 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide36 (δ : Preset) : isRVC (half δ 36) = false := by cases δ <;> decide

theorem decode36 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 36 (addi 17 0 0) := by
  have h : word δ 36 = 0x893 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.AttestationScore
