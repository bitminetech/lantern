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

theorem width338 (pr : Preset) : isRVC (half pr 338) = false := by cases pr <;> decide

theorem decode338 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 338 (br 7 19 16 .BGEU) := by
  have h : word pr 338 = 0x133f863#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width342 (pr : Preset) : isRVC (half pr 342) = true := by cases pr <;> decide

theorem decode342 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 342 (.Make_instruction_C (.C_SLLI (3,.Regidx 7))) := by
  have h : half pr 342 = 0x38e#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width344 (pr : Preset) : isRVC (half pr 344) = true := by cases pr <;> decide

theorem decode344 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 344 (.Make_instruction_C (.C_ADD (.Regidx 7,.Regidx 18))) := by
  have h : half pr 344 = 0x93ca#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width346 (pr : Preset) : isRVC (half pr 346) = false := by cases pr <;> decide

theorem decode346 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 346 (readAt 7 7 0) := by
  have h : word pr 346 = 0x3b383#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width350 (pr : Preset) : isRVC (half pr 350) = false := by cases pr <;> decide

theorem decode350 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 350 (publish 7 5 8) := by
  have h : word pr 350 = 0x72b423#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width354 (pr : Preset) : isRVC (half pr 354) = false := by cases pr <;> decide

theorem decode354 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 354 (addi 5 5 32) := by
  have h : word pr 354 = 0x2028293#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width358 (pr : Preset) : isRVC (half pr 358) = true := by cases pr <;> decide

theorem decode358 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 358 (.Make_instruction_C (.C_ADDI (63,.Regidx 6))) := by
  have h : half pr 358 = 0x137d#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width360 (pr : Preset) : isRVC (half pr 360) = true := by cases pr <;> decide

theorem decode360 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 360 (.Make_instruction_C (.C_J 2033)) := by
  have h : half pr 360 = 0xb7cd#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width362 (pr : Preset) : isRVC (half pr 362) = false := by cases pr <;> decide

theorem decode362 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 362 (publish 23 9 272) := by
  have h : word pr 362 = 0x1174b823#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width366 (pr : Preset) : isRVC (half pr 366) = true := by cases pr <;> decide

theorem decode366 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 366 (.Make_instruction_C (.C_LI (0,.Regidx 10))) := by
  have h : half pr 366 = 0x4501#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

end Lantern.Proofs.RISCV64.StorePrune
