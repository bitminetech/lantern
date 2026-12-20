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

theorem width0 (pr : Preset) : isRVC (half pr 0) = true := by cases pr <;> decide

theorem decode0 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 0 (.Make_instruction_C (.C_ADDI16SP 58)) := by
  have h : half pr 0 = 0x711d#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width2 (pr : Preset) : isRVC (half pr 2) = true := by cases pr <;> decide

theorem decode2 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 2 (.Make_instruction_C (.C_SDSP (0,.Regidx 1))) := by
  have h : half pr 2 = 0xe006#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width4 (pr : Preset) : isRVC (half pr 4) = true := by cases pr <;> decide

theorem decode4 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 4 (.Make_instruction_C (.C_SDSP (1,.Regidx 9))) := by
  have h : half pr 4 = 0xe426#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width6 (pr : Preset) : isRVC (half pr 6) = true := by cases pr <;> decide

theorem decode6 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 6 (.Make_instruction_C (.C_SDSP (2,.Regidx 18))) := by
  have h : half pr 6 = 0xe84a#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width8 (pr : Preset) : isRVC (half pr 8) = true := by cases pr <;> decide

theorem decode8 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 8 (.Make_instruction_C (.C_SDSP (3,.Regidx 19))) := by
  have h : half pr 8 = 0xec4e#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width10 (pr : Preset) : isRVC (half pr 10) = true := by cases pr <;> decide

theorem decode10 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 10 (.Make_instruction_C (.C_SDSP (4,.Regidx 20))) := by
  have h : half pr 10 = 0xf052#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width12 (pr : Preset) : isRVC (half pr 12) = true := by cases pr <;> decide

theorem decode12 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 12 (.Make_instruction_C (.C_SDSP (5,.Regidx 21))) := by
  have h : half pr 12 = 0xf456#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width14 (pr : Preset) : isRVC (half pr 14) = true := by cases pr <;> decide

theorem decode14 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 14 (.Make_instruction_C (.C_SDSP (6,.Regidx 22))) := by
  have h : half pr 14 = 0xf85a#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width16 (pr : Preset) : isRVC (half pr 16) = true := by cases pr <;> decide

theorem decode16 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 16 (.Make_instruction_C (.C_SDSP (7,.Regidx 23))) := by
  have h : half pr 16 = 0xfc5e#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width18 (pr : Preset) : isRVC (half pr 18) = true := by cases pr <;> decide

theorem decode18 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 18 (.Make_instruction_C (.C_SDSP (8,.Regidx 24))) := by
  have h : half pr 18 = 0xe0e2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

end Lantern.Proofs.RISCV64.StorePrune
