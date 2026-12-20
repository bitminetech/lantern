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

theorem wide120 (δ : Preset) : isRVC (half δ 120) = false := by cases δ <;> decide

theorem decode120 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 120 (br 17 14 12 .BNE) := by
  have h : word δ 120 = 0xe89663 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide124 (δ : Preset) : isRVC (half δ 124) = false := by cases δ <;> decide

theorem decode124 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 124 (readAt 17 15 64) := by
  have h : word δ 124 = 0x407b883 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide128 (δ : Preset) : isRVC (half δ 128) = false := by cases δ <;> decide

theorem decode128 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 128 (br 17 12 32 .BEQ) := by
  have h : word δ 128 = 0x2c88063 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide132 (δ : Preset) : isRVC (half δ 132) = false := by cases δ <;> decide

theorem decode132 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 132 (addi 15 15 (if δ = .mainnet then 576 else 328)) := by
  have h : word δ 132 = (if δ = .mainnet then 0x24078793 else 0x14878793) := by cases δ <;> decide
  rw [Dec32, h]
  cases δ <;> simp only [ite_true, ite_false, reduceCtorEq] <;> (
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl)

theorem wide136 (δ : Preset) : isRVC (half δ 136) = false := by cases δ <;> decide

theorem decode136 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 136 (addi 16 16 4095) := by
  have h : word δ 136 = 0xfff80813 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide140 (δ : Preset) : isRVC (half δ 140) = false := by cases δ <;> decide

theorem decode140 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 140 (jump (-44)) := by
  have h : word δ 140 = 0xfd5ff06f := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide144 (δ : Preset) : isRVC (half δ 144) = false := by cases δ <;> decide

theorem decode144 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 144 (addi 17 0 1) := by
  have h : word δ 144 = 0x100893 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide148 (δ : Preset) : isRVC (half δ 148) = false := by cases δ <;> decide

theorem decode148 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 148 (publish 17 13 0) := by
  have h : word δ 148 = 0x116b023 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide152 (δ : Preset) : isRVC (half δ 152) = false := by cases δ <;> decide

theorem decode152 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 152 (addi 10 0 0) := by
  have h : word δ 152 = 0x513 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide156 (δ : Preset) : isRVC (half δ 156) = false := by cases δ <;> decide

theorem decode156 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 156 (return32) := by
  have h : word δ 156 = 0x8067 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.BoostApplies
