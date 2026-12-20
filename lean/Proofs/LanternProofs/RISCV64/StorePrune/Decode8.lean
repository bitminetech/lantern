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

theorem width246 (pr : Preset) : isRVC (half pr 246) = false := by cases pr <;> decide

theorem decode246 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 246 (br 22 20 16 .BEQ) := by
  have h : word pr 246 = 0x14b0863#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width250 (pr : Preset) : isRVC (half pr 250) = false := by cases pr <;> decide

theorem decode250 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 250 (readAt 29 6 80) := by
  have h : word pr 250 = 0x5033e83#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width254 (pr : Preset) : isRVC (half pr 254) = true := by cases pr <;> decide

theorem decode254 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 254 (.Make_instruction_C (.C_SLLI (3,.Regidx 29))) := by
  have h : half pr 254 = 0xe8e#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width256 (pr : Preset) : isRVC (half pr 256) = true := by cases pr <;> decide

theorem decode256 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 256 (.Make_instruction_C (.C_ADD (.Regidx 29,.Regidx 18))) := by
  have h : half pr 256 = 0x9eca#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width258 (pr : Preset) : isRVC (half pr 258) = false := by cases pr <;> decide

theorem decode258 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 258 (readAt 28 29 0) := by
  have h : word pr 258 = 0xebe03#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width262 (pr : Preset) : isRVC (half pr 262) = false := by cases pr <;> decide

theorem decode262 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 262 (readAt 12 6 264) := by
  have h : word pr 262 = 0x10833603#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width266 (pr : Preset) : isRVC (half pr 266) = true := by cases pr <;> decide

theorem decode266 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 266 (.Make_instruction_C (.C_LI (63,.Regidx 29))) := by
  have h : half pr 266 = 0x5efd#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width268 (pr : Preset) : isRVC (half pr 268) = false := by cases pr <;> decide

theorem decode268 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 268 (br 12 29 10 .BEQ) := by
  have h : word pr 268 = 0x1d60563#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width272 (pr : Preset) : isRVC (half pr 272) = true := by cases pr <;> decide

theorem decode272 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 272 (.Make_instruction_C (.C_SLLI (3,.Regidx 12))) := by
  have h : half pr 272 = 0x60e#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width274 (pr : Preset) : isRVC (half pr 274) = true := by cases pr <;> decide

theorem decode274 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 274 (.Make_instruction_C (.C_ADD (.Regidx 12,.Regidx 18))) := by
  have h : half pr 274 = 0x964a#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

end Lantern.Proofs.RISCV64.StorePrune
