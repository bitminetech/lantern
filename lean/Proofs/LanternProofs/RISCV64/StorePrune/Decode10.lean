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

theorem width304 (pr : Preset) : isRVC (half pr 304) = false := by cases pr <;> decide

theorem decode304 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 304 (br 29 0 (-14) .BNE) := by
  have h : word pr 304 = 0xfe0e99e3#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width308 (pr : Preset) : isRVC (half pr 308) = false := by cases pr <;> decide

theorem decode308 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 308 (publish 28 7 80) := by
  have h : word pr 308 = 0x5c3b823#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width312 (pr : Preset) : isRVC (half pr 312) = false := by cases pr <;> decide

theorem decode312 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 312 (publish 12 7 264) := by
  have h : word pr 312 = 0x10c3b423#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width316 (pr : Preset) : isRVC (half pr 316) = true := by cases pr <;> decide

theorem decode316 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 316 (.Make_instruction_C (.C_ADDI (1,.Regidx 22))) := by
  have h : half pr 316 = 0xb05#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width318 (pr : Preset) : isRVC (half pr 318) = true := by cases pr <;> decide

theorem decode318 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 318 (.Make_instruction_C (.C_J 1995)) := by
  have h : half pr 318 = 0xbf59#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width320 (pr : Preset) : isRVC (half pr 320) = false := by cases pr <;> decide

theorem decode320 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 320 (readAt 6 9 288) := by
  have h : word pr 320 = 0x1204b303#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width324 (pr : Preset) : isRVC (half pr 324) = false := by cases pr <;> decide

theorem decode324 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 324 (readAt 5 9 280) := by
  have h : word pr 324 = 0x1184b283#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width328 (pr : Preset) : isRVC (half pr 328) = true := by cases pr <;> decide

theorem decode328 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 328 (.Make_instruction_C (.C_ADD (.Regidx 5,.Regidx 9))) := by
  have h : half pr 328 = 0x92a6#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width330 (pr : Preset) : isRVC (half pr 330) = false := by cases pr <;> decide

theorem decode330 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 330 (br 6 0 32 .BEQ) := by
  have h : word pr 330 = 0x2030063#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width334 (pr : Preset) : isRVC (half pr 334) = false := by cases pr <;> decide

theorem decode334 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 334 (readAt 7 5 8) := by
  have h : word pr 334 = 0x82b383#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

end Lantern.Proofs.RISCV64.StorePrune
