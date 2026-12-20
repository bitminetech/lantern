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

theorem wide80 (δ : Preset) : isRVC (half δ 80) = false := by cases δ <;> decide

theorem decode80 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 80 (br 30 6 168 .BEQ) := by
  have h : word δ 80 = 0xa6f0463 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide84 (δ : Preset) : isRVC (half δ 84) = false := by cases δ <;> decide

theorem decode84 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 84 (.Make_instruction_M (.MUL (.Regidx 5,.Regidx 30,.Regidx 30,lantern_store_size.mulOp))) := by
  have h : word δ 84 = 0x25f0f33#32 := by cases δ <;> decide
  rw [Dec32, h]
  have hb : BitVec.extractLsb' 12 (14 - 12 + 1) 0x25f0f33#32 = 0#3 := by decide
  have hop : (encdec_mul_op_backwards 0#3).run m = .ok lantern_store_size.mulOp m := rfl
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_orM, hb, hop,
    run_encdec_reg_ok, run_pause_ok, run_zicfilp_off m b.bare, runM m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem wide88 (δ : Preset) : isRVC (half δ 88) = false := by cases δ <;> decide

theorem decode88 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 88 (alu 30 30 14 .ADD) := by
  have h : word δ 88 = 0xef0f33 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide92 (δ : Preset) : isRVC (half δ 92) = false := by cases δ <;> decide

theorem decode92 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 92 (readAt 31 11 8) := by
  have h : word δ 92 = 0x85bf83 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide96 (δ : Preset) : isRVC (half δ 96) = false := by cases δ <;> decide

theorem decode96 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 96 (br 31 29 52 .BEQ) := by
  have h : word δ 96 = 0x3df8a63 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide100 (δ : Preset) : isRVC (half δ 100) = false := by cases δ <;> decide

theorem decode100 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 100 (readAt 31 30 264) := by
  have h : word δ 100 = 0x108f3f83 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide104 (δ : Preset) : isRVC (half δ 104) = false := by cases δ <;> decide

theorem decode104 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 104 (br 31 6 20 .BEQ) := by
  have h : word δ 104 = 0x6f8a63 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide108 (δ : Preset) : isRVC (half δ 108) = false := by cases δ <;> decide

theorem decode108 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 108 (.Make_instruction_M (.MUL (.Regidx 5,.Regidx 31,.Regidx 31,lantern_store_size.mulOp))) := by
  have h : word δ 108 = 0x25f8fb3#32 := by cases δ <;> decide
  rw [Dec32, h]
  have hb : BitVec.extractLsb' 12 (14 - 12 + 1) 0x25f8fb3#32 = 0#3 := by decide
  have hop : (encdec_mul_op_backwards 0#3).run m = .ok lantern_store_size.mulOp m := rfl
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_orM, hb, hop,
    run_encdec_reg_ok, run_pause_ok, run_zicfilp_off m b.bare, runM m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem wide112 (δ : Preset) : isRVC (half δ 112) = false := by cases δ <;> decide

theorem decode112 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 112 (alu 31 31 14 .ADD) := by
  have h : word δ 112 = 0xef8fb3 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem wide116 (δ : Preset) : isRVC (half δ 116) = false := by cases δ <;> decide

theorem decode116 (δ : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 δ m 116 (readAt 31 31 208) := by
  have h : word δ 116 = 0xd0fbf83 := by cases δ <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

end Lantern.Proofs.RISCV64.AttestationScore
