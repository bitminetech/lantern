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

theorem width276 (pr : Preset) : isRVC (half pr 276) = true := by cases pr <;> decide

theorem decode276 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 276 (.Make_instruction_C (.C_LD (0,.Cregidx 4,.Cregidx 4))) := by
  have h : half pr 276 = 0x6210#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width278 (pr : Preset) : isRVC (half pr 278) = false := by cases pr <;> decide

theorem decode278 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 278 (br 6 7 30 .BEQ) := by
  have h : word pr 278 = 0x730f63#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width282 (pr : Preset) : isRVC (half pr 282) = false := by cases pr <;> decide

theorem decode282 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 282 (addi 29 0 (if pr = .mainnet then 72 else 41)) := by
  have h : word pr 282 = (if pr = .mainnet then 0x4800e93#32 else 0x2900e93#32) := by cases pr <;> decide
  rw [Dec32, h]
  split <;> simp_all only [↓reduceIte]
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width286 (pr : Preset) : isRVC (half pr 286) = true := by cases pr <;> decide

theorem decode286 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 286 (.Make_instruction_C (.C_MV (.Regidx 30,.Regidx 6))) := by
  have h : half pr 286 = 0x8f1a#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width288 (pr : Preset) : isRVC (half pr 288) = true := by cases pr <;> decide

theorem decode288 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 288 (.Make_instruction_C (.C_MV (.Regidx 16,.Regidx 7))) := by
  have h : half pr 288 = 0x881e#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width290 (pr : Preset) : isRVC (half pr 290) = false := by cases pr <;> decide

theorem decode290 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 290 (readAt 17 30 0) := by
  have h : word pr 290 = 0xf3883#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width294 (pr : Preset) : isRVC (half pr 294) = false := by cases pr <;> decide

theorem decode294 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 294 (publish 17 16 0) := by
  have h : word pr 294 = 0x1183023#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width298 (pr : Preset) : isRVC (half pr 298) = true := by cases pr <;> decide

theorem decode298 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 298 (.Make_instruction_C (.C_ADDI (8,.Regidx 30))) := by
  have h : half pr 298 = 0xf21#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width300 (pr : Preset) : isRVC (half pr 300) = true := by cases pr <;> decide

theorem decode300 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 300 (.Make_instruction_C (.C_ADDI (8,.Regidx 16))) := by
  have h : half pr 300 = 0x821#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width302 (pr : Preset) : isRVC (half pr 302) = true := by cases pr <;> decide

theorem decode302 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 302 (.Make_instruction_C (.C_ADDI (63,.Regidx 29))) := by
  have h : half pr 302 = 0x1efd#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

end Lantern.Proofs.RISCV64.StorePrune
