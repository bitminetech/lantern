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

theorem width410 (pr : Preset) : isRVC (half pr 410) = true := by cases pr <;> decide

theorem decode410 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 410 (.Make_instruction_C (.C_LDSP (6,.Regidx 22))) := by
  have h : half pr 410 = 0x7b42#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width412 (pr : Preset) : isRVC (half pr 412) = true := by cases pr <;> decide

theorem decode412 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 412 (.Make_instruction_C (.C_LDSP (7,.Regidx 23))) := by
  have h : half pr 412 = 0x7be2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width414 (pr : Preset) : isRVC (half pr 414) = true := by cases pr <;> decide

theorem decode414 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 414 (.Make_instruction_C (.C_LDSP (8,.Regidx 24))) := by
  have h : half pr 414 = 0x6c06#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width416 (pr : Preset) : isRVC (half pr 416) = true := by cases pr <;> decide

theorem decode416 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 416 (.Make_instruction_C (.C_LDSP (9,.Regidx 25))) := by
  have h : half pr 416 = 0x6ca6#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width418 (pr : Preset) : isRVC (half pr 418) = true := by cases pr <;> decide

theorem decode418 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 418 (.Make_instruction_C (.C_LDSP (10,.Regidx 26))) := by
  have h : half pr 418 = 0x6d46#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width420 (pr : Preset) : isRVC (half pr 420) = true := by cases pr <;> decide

theorem decode420 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 420 (.Make_instruction_C (.C_ADDI16SP 6)) := by
  have h : half pr 420 = 0x6125#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width422 (pr : Preset) : isRVC (half pr 422) = true := by cases pr <;> decide

theorem decode422 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 422 (.Make_instruction_C (.C_JR (.Regidx 1))) := by
  have h : half pr 422 = 0x8082#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width424 (pr : Preset) : isRVC (half pr 424) = true := by cases pr <;> decide

theorem decode424 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 424 (.Make_instruction_C (.C_LI (1,.Regidx 10))) := by
  have h : half pr 424 = 0x4505#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width426 (pr : Preset) : isRVC (half pr 426) = true := by cases pr <;> decide

theorem decode426 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 426 (.Make_instruction_C (.C_LDSP (0,.Regidx 1))) := by
  have h : half pr 426 = 0x6082#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width428 (pr : Preset) : isRVC (half pr 428) = true := by cases pr <;> decide

theorem decode428 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 428 (.Make_instruction_C (.C_LDSP (1,.Regidx 9))) := by
  have h : half pr 428 = 0x64a2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

end Lantern.Proofs.RISCV64.StorePrune
