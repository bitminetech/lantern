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

theorem wide40 (δ : Preset) : isRVC (half δ 40) = false := by cases δ <;> decide

theorem decode40 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 40 (addi 5 0 (if δ = .mainnet then 576 else 328)) := by
  have h : word δ 40 = (if δ = .mainnet then 0x24000293 else 0x14800293) := by cases δ <;> decide
  rw [Dec32, h]
  cases δ <;> simp only [ite_true, ite_false, reduceCtorEq] <;> (
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl)

theorem wide44 (δ : Preset) : isRVC (half δ 44) = false := by cases δ <;> decide

theorem decode44 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 44 (addi 6 0 4095) := by
  have h : word δ 44 = 0xfff00313 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide48 (δ : Preset) : isRVC (half δ 48) = false := by cases δ <;> decide

theorem decode48 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 48 (addi 7 0 2) := by
  have h : word δ 48 = 0x200393 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide52 (δ : Preset) : isRVC (half δ 52) = false := by cases δ <;> decide

theorem decode52 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 52 (addi 28 0 1) := by
  have h : word δ 52 = 0x100e13 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide56 (δ : Preset) : isRVC (half δ 56) = false := by cases δ <;> decide

theorem decode56 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 56 (addi 29 0 3) := by
  have h : word δ 56 = 0x300e93 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide60 (δ : Preset) : isRVC (half δ 60) = false := by cases δ <;> decide

theorem decode60 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 60 (br 16 7 200 .BLTU) := by
  have h : word δ 60 = 0xc786463 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide64 (δ : Preset) : isRVC (half δ 64) = false := by cases δ <;> decide

theorem decode64 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 64 (readAt 30 13 24) := by
  have h : word δ 64 = 0x186bf03 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide68 (δ : Preset) : isRVC (half δ 68) = false := by cases δ <;> decide

theorem decode68 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 68 (.Make_instruction_I (.ITYPE (3,.Regidx 30,.Regidx 30,.ANDI))) := by
  have h : word δ 68 = 0x3f7f13 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide72 (δ : Preset) : isRVC (half δ 72) = false := by cases δ <;> decide

theorem decode72 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 72 (br 30 28 176 .BNE) := by
  have h : word δ 72 = 0xbcf1863 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide76 (δ : Preset) : isRVC (half δ 76) = false := by cases δ <;> decide

theorem decode76 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 76 (readAt 30 13 8) := by
  have h : word δ 76 = 0x86bf03 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.AttestationScore
