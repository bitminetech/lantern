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

theorem width430 (pr : Preset) : isRVC (half pr 430) = true := by cases pr <;> decide

theorem decode430 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 430 (.Make_instruction_C (.C_LDSP (2,.Regidx 18))) := by
  have h : half pr 430 = 0x6942#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width432 (pr : Preset) : isRVC (half pr 432) = true := by cases pr <;> decide

theorem decode432 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 432 (.Make_instruction_C (.C_LDSP (3,.Regidx 19))) := by
  have h : half pr 432 = 0x69e2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width434 (pr : Preset) : isRVC (half pr 434) = true := by cases pr <;> decide

theorem decode434 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 434 (.Make_instruction_C (.C_LDSP (4,.Regidx 20))) := by
  have h : half pr 434 = 0x7a02#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width436 (pr : Preset) : isRVC (half pr 436) = true := by cases pr <;> decide

theorem decode436 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 436 (.Make_instruction_C (.C_LDSP (5,.Regidx 21))) := by
  have h : half pr 436 = 0x7aa2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width438 (pr : Preset) : isRVC (half pr 438) = true := by cases pr <;> decide

theorem decode438 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 438 (.Make_instruction_C (.C_LDSP (6,.Regidx 22))) := by
  have h : half pr 438 = 0x7b42#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width440 (pr : Preset) : isRVC (half pr 440) = true := by cases pr <;> decide

theorem decode440 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 440 (.Make_instruction_C (.C_LDSP (7,.Regidx 23))) := by
  have h : half pr 440 = 0x7be2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width442 (pr : Preset) : isRVC (half pr 442) = true := by cases pr <;> decide

theorem decode442 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 442 (.Make_instruction_C (.C_LDSP (8,.Regidx 24))) := by
  have h : half pr 442 = 0x6c06#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width444 (pr : Preset) : isRVC (half pr 444) = true := by cases pr <;> decide

theorem decode444 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 444 (.Make_instruction_C (.C_LDSP (9,.Regidx 25))) := by
  have h : half pr 444 = 0x6ca6#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width446 (pr : Preset) : isRVC (half pr 446) = true := by cases pr <;> decide

theorem decode446 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 446 (.Make_instruction_C (.C_LDSP (10,.Regidx 26))) := by
  have h : half pr 446 = 0x6d46#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width448 (pr : Preset) : isRVC (half pr 448) = true := by cases pr <;> decide

theorem decode448 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 448 (.Make_instruction_C (.C_ADDI16SP 6)) := by
  have h : half pr 448 = 0x6125#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

end Lantern.Proofs.RISCV64.StorePrune
