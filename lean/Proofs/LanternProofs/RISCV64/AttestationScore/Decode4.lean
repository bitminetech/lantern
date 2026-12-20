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

private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  have hm : _get_Misa_M 0x800000000014112d#64 = 1#1 := by decide
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa, hm] <;> rfl

theorem wide160 (δ : Preset) : isRVC (half δ 160) = false := by cases δ <;> decide

theorem decode160 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 160 (jump (16)) := by
  have h : word δ 160 = 0x100006f := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide164 (δ : Preset) : isRVC (half δ 164) = false := by cases δ <;> decide

theorem decode164 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 164 (addi 31 0 0) := by
  have h : word δ 164 = 0xf93 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide168 (δ : Preset) : isRVC (half δ 168) = false := by cases δ <;> decide

theorem decode168 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 168 (jump (8)) := by
  have h : word δ 168 = 0x80006f := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide172 (δ : Preset) : isRVC (half δ 172) = false := by cases δ <;> decide

theorem decode172 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 172 (addi 31 0 2) := by
  have h : word δ 172 = 0x200f93 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide176 (δ : Preset) : isRVC (half δ 176) = false := by cases δ <;> decide

theorem decode176 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 176 (readAt 10 30 64) := by
  have h : word δ 176 = 0x40f3503 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide180 (δ : Preset) : isRVC (half δ 180) = false := by cases δ <;> decide

theorem decode180 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 180 (br 15 10 28 .BGEU) := by
  have h : word δ 180 = 0xa7fe63 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide184 (δ : Preset) : isRVC (half δ 184) = false := by cases δ <;> decide

theorem decode184 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 184 (readAt 31 30 256) := by
  have h : word δ 184 = 0x100f3f83 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide188 (δ : Preset) : isRVC (half δ 188) = false := by cases δ <;> decide

theorem decode188 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 188 (readAt 30 30 80) := by
  have h : word δ 188 = 0x50f3f03 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide192 (δ : Preset) : isRVC (half δ 192) = false := by cases δ <;> decide

theorem decode192 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 192 (br 30 6 92 .BEQ) := by
  have h : word δ 192 = 0x46f0e63 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide196 (δ : Preset) : isRVC (half δ 196) = false := by cases δ <;> decide

theorem decode196 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 196 (.Make_instruction_M (.MUL (.Regidx 5,.Regidx 30,.Regidx 30,lantern_store_size.mulOp))) := by
  have h : word δ 196 = 0x25f0f33#32 := by cases δ <;> decide
  rw [Dec32, h]
  have hb : BitVec.extractLsb' 12 (14 - 12 + 1) 0x25f0f33#32 = 0#3 := by decide
  have hop : (encdec_mul_op_backwards 0#3).run m = .ok lantern_store_size.mulOp m := rfl
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_orM, hb, hop,
    run_encdec_reg_ok, run_pause_ok, run_zicfilp_off m b.bare, runM m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

end Lantern.Proofs.RISCV64.AttestationScore
