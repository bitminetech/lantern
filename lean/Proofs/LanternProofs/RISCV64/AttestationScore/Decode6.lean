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

theorem wide240 (δ : Preset) : isRVC (half δ 240) = false := by cases δ <;> decide

theorem decode240 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 240 (br 17 30 8 .BGEU) := by
  have h : word δ 240 = 0x1e8f463 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide244 (δ : Preset) : isRVC (half δ 244) = false := by cases δ <;> decide

theorem decode244 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 244 (.Make_instruction_I (.ITYPE (1,.Regidx 16,.Regidx 16,.ORI))) := by
  have h : word δ 244 = 0x186813 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide248 (δ : Preset) : isRVC (half δ 248) = false := by cases δ <;> decide

theorem decode248 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 248 (addi 13 13 32) := by
  have h : word δ 248 = 0x2068693 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide252 (δ : Preset) : isRVC (half δ 252) = false := by cases δ <;> decide

theorem decode252 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 252 (addi 16 16 4094) := by
  have h : word δ 252 = 0xffe80813 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide256 (δ : Preset) : isRVC (half δ 256) = false := by cases δ <;> decide

theorem decode256 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 256 (jump (-196)) := by
  have h : word δ 256 = 0xf3dff06f := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide260 (δ : Preset) : isRVC (half δ 260) = false := by cases δ <;> decide

theorem decode260 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 260 (br 16 0 (16) .BNE) := by
  have h : word δ 260 = 0x81863 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide264 (δ : Preset) : isRVC (half δ 264) = false := by cases δ <;> decide

theorem decode264 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 264 (publish 17 12 0) := by
  have h : word δ 264 = 0x1163023 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide268 (δ : Preset) : isRVC (half δ 268) = false := by cases δ <;> decide

theorem decode268 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 268 (addi 10 0 0) := by
  have h : word δ 268 = 0x513 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide272 (δ : Preset) : isRVC (half δ 272) = false := by cases δ <;> decide

theorem decode272 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 272 (return32) := by
  have h : word δ 272 = 0x8067 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide276 (δ : Preset) : isRVC (half δ 276) = false := by cases δ <;> decide

theorem decode276 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 276 (addi 10 0 4) := by
  have h : word δ 276 = 0x400513 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.AttestationScore
