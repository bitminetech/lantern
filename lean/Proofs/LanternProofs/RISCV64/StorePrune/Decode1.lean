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

theorem width20 (pr : Preset) : isRVC (half pr 20) = true := by cases pr <;> decide

theorem decode20 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 20 (.Make_instruction_C (.C_SDSP (9,.Regidx 25))) := by
  have h : half pr 20 = 0xe4e6#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width22 (pr : Preset) : isRVC (half pr 22) = true := by cases pr <;> decide

theorem decode22 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 22 (.Make_instruction_C (.C_SDSP (10,.Regidx 26))) := by
  have h : half pr 22 = 0xe8ea#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width24 (pr : Preset) : isRVC (half pr 24) = true := by cases pr <;> decide

theorem decode24 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 24 (.Make_instruction_C (.C_MV (.Regidx 9,.Regidx 10))) := by
  have h : half pr 24 = 0x84aa#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width26 (pr : Preset) : isRVC (half pr 26) = false := by cases pr <;> decide

theorem decode26 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 26 (readAt 19 9 272) := by
  have h : word pr 26 = 0x1104b983#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width30 (pr : Preset) : isRVC (half pr 30) = false := by cases pr <;> decide

theorem decode30 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 30 (readAt 5 11 0) := by
  have h : word pr 30 = 0x5b283#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width34 (pr : Preset) : isRVC (half pr 34) = false := by cases pr <;> decide

theorem decode34 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 34 (shift 6 19 3 .SLLI) := by
  have h : word pr 34 = 0x399313#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width38 (pr : Preset) : isRVC (half pr 38) = false := by cases pr <;> decide

theorem decode38 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 38 (high 7 256) := by
  have h : word pr 38 = 0x1003b7#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width42 (pr : Preset) : isRVC (half pr 42) = true := by cases pr <;> decide

theorem decode42 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 42 (.Make_instruction_C (.C_ADDI (24,.Regidx 7))) := by
  have h : half pr 42 = 0x3e1#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width44 (pr : Preset) : isRVC (half pr 44) = true := by cases pr <;> decide

theorem decode44 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 44 (.Make_instruction_C (.C_ADD (.Regidx 7,.Regidx 6))) := by
  have h : half pr 44 = 0x939a#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width46 (pr : Preset) : isRVC (half pr 46) = false := by cases pr <;> decide

theorem decode46 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 46 (br 5 7 378 .BLTU) := by
  have h : word pr 46 = 0x1672ed63#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

end Lantern.Proofs.RISCV64.StorePrune
