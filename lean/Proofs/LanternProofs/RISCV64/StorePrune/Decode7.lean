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

theorem width216 (pr : Preset) : isRVC (half pr 216) = false := by cases pr <;> decide

theorem decode216 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 216 (shift 5 22 3 .SLLI) := by
  have h : word pr 216 = 0x3b1293#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width220 (pr : Preset) : isRVC (half pr 220) = true := by cases pr <;> decide

theorem decode220 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 220 (.Make_instruction_C (.C_ADD (.Regidx 5,.Regidx 18))) := by
  have h : half pr 220 = 0x92ca#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width222 (pr : Preset) : isRVC (half pr 222) = false := by cases pr <;> decide

theorem decode222 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 222 (readAt 5 5 0) := by
  have h : word pr 222 = 0x2b283#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width226 (pr : Preset) : isRVC (half pr 226) = true := by cases pr <;> decide

theorem decode226 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 226 (.Make_instruction_C (.C_LI (63,.Regidx 6))) := by
  have h : half pr 226 = 0x537d#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width228 (pr : Preset) : isRVC (half pr 228) = false := by cases pr <;> decide

theorem decode228 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 228 (br 5 6 88 .BEQ) := by
  have h : word pr 228 = 0x4628c63#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width232 (pr : Preset) : isRVC (half pr 232) = false := by cases pr <;> decide

theorem decode232 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 232 (.Make_instruction_M (.MUL (.Regidx 31,.Regidx 22,.Regidx 6,lantern_store_size.mulOp))) := by
  have h : word pr 232 = 0x3fb0333#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width236 (pr : Preset) : isRVC (half pr 236) = true := by cases pr <;> decide

theorem decode236 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 236 (.Make_instruction_C (.C_ADD (.Regidx 6,.Regidx 21))) := by
  have h : half pr 236 = 0x9356#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width238 (pr : Preset) : isRVC (half pr 238) = false := by cases pr <;> decide

theorem decode238 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 238 (.Make_instruction_M (.MUL (.Regidx 31,.Regidx 5,.Regidx 7,lantern_store_size.mulOp))) := by
  have h : word pr 238 = 0x3f283b3#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width242 (pr : Preset) : isRVC (half pr 242) = true := by cases pr <;> decide

theorem decode242 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 242 (.Make_instruction_C (.C_ADD (.Regidx 7,.Regidx 21))) := by
  have h : half pr 242 = 0x93d6#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width244 (pr : Preset) : isRVC (half pr 244) = true := by cases pr <;> decide

theorem decode244 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 244 (.Make_instruction_C (.C_LI (63,.Regidx 28))) := by
  have h : half pr 244 = 0x5e7d#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

end Lantern.Proofs.RISCV64.StorePrune
