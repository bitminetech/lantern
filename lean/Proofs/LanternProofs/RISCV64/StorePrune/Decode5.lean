import LanternReference.GetIndexForNewBuilder
import LanternProofs.RISCV64.StorePrune.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}

theorem width156 (pr : Preset) : isRVC (half pr 156) = false := by cases pr <;> decide

theorem decode156 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 156 (.Make_instruction_M (.MUL (.Regidx 31,.Regidx 22,.Regidx 6,lantern_store_size.mulOp))) := by
  have h : word pr 156 = 0x3fb0333#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width160 (pr : Preset) : isRVC (half pr 160) = true := by cases pr <;> decide

theorem decode160 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 160 (.Make_instruction_C (.C_ADD (.Regidx 6,.Regidx 21))) := by
  have h : half pr 160 = 0x9356#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width162 (pr : Preset) : isRVC (half pr 162) = false := by cases pr <;> decide

theorem decode162 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 162 (readAt 7 6 80) := by
  have h : word pr 162 = 0x5033383#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width166 (pr : Preset) : isRVC (half pr 166) = true := by cases pr <;> decide

theorem decode166 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 166 (.Make_instruction_C (.C_LI (63,.Regidx 28))) := by
  have h : half pr 166 = 0x5e7d#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width168 (pr : Preset) : isRVC (half pr 168) = false := by cases pr <;> decide

theorem decode168 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 168 (br 7 28 28 .BEQ) := by
  have h : word pr 168 = 0x1c38e63#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width172 (pr : Preset) : isRVC (half pr 172) = false := by cases pr <;> decide

theorem decode172 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 172 (br 7 20 24 .BLTU) := by
  have h : word pr 172 = 0x143ec63#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width176 (pr : Preset) : isRVC (half pr 176) = false := by cases pr <;> decide

theorem decode176 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 176 (shift 28 7 3 .SLLI) := by
  have h : word pr 176 = 0x339e13#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width180 (pr : Preset) : isRVC (half pr 180) = true := by cases pr <;> decide

theorem decode180 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 180 (.Make_instruction_C (.C_ADD (.Regidx 28,.Regidx 18))) := by
  have h : half pr 180 = 0x9e4a#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width182 (pr : Preset) : isRVC (half pr 182) = false := by cases pr <;> decide

theorem decode182 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 182 (readAt 28 28 0) := by
  have h : word pr 182 = 0xe3e03#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width186 (pr : Preset) : isRVC (half pr 186) = true := by cases pr <;> decide

theorem decode186 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 186 (.Make_instruction_C (.C_LI (63,.Regidx 29))) := by
  have h : half pr 186 = 0x5efd#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

end Lantern.Proofs.RISCV64.StorePrune
