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

theorem width388 (pr : Preset) : isRVC (half pr 388) = true := by cases pr <;> decide

theorem decode388 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 388 (.Make_instruction_C (.C_LDSP (10,.Regidx 26))) := by
  have h : half pr 388 = 0x6d46#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width390 (pr : Preset) : isRVC (half pr 390) = true := by cases pr <;> decide

theorem decode390 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 390 (.Make_instruction_C (.C_ADDI16SP 6)) := by
  have h : half pr 390 = 0x6125#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width392 (pr : Preset) : isRVC (half pr 392) = true := by cases pr <;> decide

theorem decode392 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 392 (.Make_instruction_C (.C_JR (.Regidx 1))) := by
  have h : half pr 392 = 0x8082#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width394 (pr : Preset) : isRVC (half pr 394) = false := by cases pr <;> decide

theorem decode394 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 394 (addi 10 0 33) := by
  have h : word pr 394 = 0x2100513#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width398 (pr : Preset) : isRVC (half pr 398) = true := by cases pr <;> decide

theorem decode398 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 398 (.Make_instruction_C (.C_LDSP (0,.Regidx 1))) := by
  have h : half pr 398 = 0x6082#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width400 (pr : Preset) : isRVC (half pr 400) = true := by cases pr <;> decide

theorem decode400 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 400 (.Make_instruction_C (.C_LDSP (1,.Regidx 9))) := by
  have h : half pr 400 = 0x64a2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width402 (pr : Preset) : isRVC (half pr 402) = true := by cases pr <;> decide

theorem decode402 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 402 (.Make_instruction_C (.C_LDSP (2,.Regidx 18))) := by
  have h : half pr 402 = 0x6942#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width404 (pr : Preset) : isRVC (half pr 404) = true := by cases pr <;> decide

theorem decode404 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 404 (.Make_instruction_C (.C_LDSP (3,.Regidx 19))) := by
  have h : half pr 404 = 0x69e2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width406 (pr : Preset) : isRVC (half pr 406) = true := by cases pr <;> decide

theorem decode406 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 406 (.Make_instruction_C (.C_LDSP (4,.Regidx 20))) := by
  have h : half pr 406 = 0x7a02#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width408 (pr : Preset) : isRVC (half pr 408) = true := by cases pr <;> decide

theorem decode408 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 408 (.Make_instruction_C (.C_LDSP (5,.Regidx 21))) := by
  have h : half pr 408 = 0x7aa2#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

end Lantern.Proofs.RISCV64.StorePrune
