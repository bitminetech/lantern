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

theorem width188 (pr : Preset) : isRVC (half pr 188) = false := by cases pr <;> decide

theorem decode188 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 188 (br 28 29 8 .BEQ) := by
  have h : word pr 188 = 0x1de0463#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width192 (pr : Preset) : isRVC (half pr 192) = true := by cases pr <;> decide

theorem decode192 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 192 (.Make_instruction_C (.C_MV (.Regidx 5,.Regidx 23))) := by
  have h : half pr 192 = 0x82de#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width194 (pr : Preset) : isRVC (half pr 194) = true := by cases pr <;> decide

theorem decode194 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 194 (.Make_instruction_C (.C_ADDI (1,.Regidx 23))) := by
  have h : half pr 194 = 0xb85#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width196 (pr : Preset) : isRVC (half pr 196) = false := by cases pr <;> decide

theorem decode196 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 196 (shift 6 22 3 .SLLI) := by
  have h : word pr 196 = 0x3b1313#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width200 (pr : Preset) : isRVC (half pr 200) = true := by cases pr <;> decide

theorem decode200 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 200 (.Make_instruction_C (.C_ADD (.Regidx 6,.Regidx 18))) := by
  have h : half pr 200 = 0x934a#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width202 (pr : Preset) : isRVC (half pr 202) = false := by cases pr <;> decide

theorem decode202 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 202 (publish 5 6 0) := by
  have h : word pr 202 = 0x533023#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width206 (pr : Preset) : isRVC (half pr 206) = true := by cases pr <;> decide

theorem decode206 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 206 (.Make_instruction_C (.C_ADDI (1,.Regidx 22))) := by
  have h : half pr 206 = 0xb05#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width208 (pr : Preset) : isRVC (half pr 208) = true := by cases pr <;> decide

theorem decode208 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 208 (.Make_instruction_C (.C_J 2015)) := by
  have h : half pr 208 = 0xbf7d#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width210 (pr : Preset) : isRVC (half pr 210) = true := by cases pr <;> decide

theorem decode210 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 210 (.Make_instruction_C (.C_MV (.Regidx 22,.Regidx 20))) := by
  have h : half pr 210 = 0x8b52#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width212 (pr : Preset) : isRVC (half pr 212) = false := by cases pr <;> decide

theorem decode212 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 212 (br 22 19 108 .BGEU) := by
  have h : word pr 212 = 0x73b7663#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

end Lantern.Proofs.RISCV64.StorePrune
