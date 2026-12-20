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

theorem width368 (pr : Preset) : isRVC (half pr 368) = true := by cases pr <;> decide

theorem decode368 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 368 (.Make_instruction_C (.C_LDSP (0,.Regidx 1))) := by
  have h : half pr 368 = 0x6082#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width370 (pr : Preset) : isRVC (half pr 370) = true := by cases pr <;> decide

theorem decode370 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 370 (.Make_instruction_C (.C_LDSP (1,.Regidx 9))) := by
  have h : half pr 370 = 0x64a2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width372 (pr : Preset) : isRVC (half pr 372) = true := by cases pr <;> decide

theorem decode372 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 372 (.Make_instruction_C (.C_LDSP (2,.Regidx 18))) := by
  have h : half pr 372 = 0x6942#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width374 (pr : Preset) : isRVC (half pr 374) = true := by cases pr <;> decide

theorem decode374 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 374 (.Make_instruction_C (.C_LDSP (3,.Regidx 19))) := by
  have h : half pr 374 = 0x69e2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width376 (pr : Preset) : isRVC (half pr 376) = true := by cases pr <;> decide

theorem decode376 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 376 (.Make_instruction_C (.C_LDSP (4,.Regidx 20))) := by
  have h : half pr 376 = 0x7a02#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width378 (pr : Preset) : isRVC (half pr 378) = true := by cases pr <;> decide

theorem decode378 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 378 (.Make_instruction_C (.C_LDSP (5,.Regidx 21))) := by
  have h : half pr 378 = 0x7aa2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width380 (pr : Preset) : isRVC (half pr 380) = true := by cases pr <;> decide

theorem decode380 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 380 (.Make_instruction_C (.C_LDSP (6,.Regidx 22))) := by
  have h : half pr 380 = 0x7b42#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width382 (pr : Preset) : isRVC (half pr 382) = true := by cases pr <;> decide

theorem decode382 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 382 (.Make_instruction_C (.C_LDSP (7,.Regidx 23))) := by
  have h : half pr 382 = 0x7be2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width384 (pr : Preset) : isRVC (half pr 384) = true := by cases pr <;> decide

theorem decode384 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 384 (.Make_instruction_C (.C_LDSP (8,.Regidx 24))) := by
  have h : half pr 384 = 0x6c06#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width386 (pr : Preset) : isRVC (half pr 386) = true := by cases pr <;> decide

theorem decode386 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 386 (.Make_instruction_C (.C_LDSP (9,.Regidx 25))) := by
  have h : half pr 386 = 0x6ca6#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

end Lantern.Proofs.RISCV64.StorePrune
