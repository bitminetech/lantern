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

theorem width50 (pr : Preset) : isRVC (half pr 50) = false := by cases pr <;> decide

theorem decode50 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 50 (.Make_instruction_I (.ITYPE (4088,.Regidx 5,.Regidx 5,.ANDI))) := by
  have h : word pr 50 = 0xff82f293#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width54 (pr : Preset) : isRVC (half pr 54) = false := by cases pr <;> decide

theorem decode54 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 54 (alu 5 5 6 .SUB) := by
  have h : word pr 54 = 0x406282b3#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width58 (pr : Preset) : isRVC (half pr 58) = false := by cases pr <;> decide

theorem decode58 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 58 (alu 18 11 5 .ADD) := by
  have h : word pr 58 = 0x558933#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width62 (pr : Preset) : isRVC (half pr 62) = false := by cases pr <;> decide

theorem decode62 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 62 (readAt 21 9 264) := by
  have h : word pr 62 = 0x1084ba83#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width66 (pr : Preset) : isRVC (half pr 66) = true := by cases pr <;> decide

theorem decode66 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 66 (.Make_instruction_C (.C_ADD (.Regidx 21,.Regidx 9))) := by
  have h : half pr 66 = 0x9aa6#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width68 (pr : Preset) : isRVC (half pr 68) = false := by cases pr <;> decide

theorem decode68 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 68 (addi 28 9 72) := by
  have h : word pr 68 = 0x4848e13#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width72 (pr : Preset) : isRVC (half pr 72) = false := by cases pr <;> decide

theorem decode72 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 72 (readAt 12 28 0) := by
  have h : word pr 72 = 0xe3603#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width76 (pr : Preset) : isRVC (half pr 76) = false := by cases pr <;> decide

theorem decode76 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 76 (readAt 13 28 8) := by
  have h : word pr 76 = 0x8e3683#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width80 (pr : Preset) : isRVC (half pr 80) = false := by cases pr <;> decide

theorem decode80 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 80 (readAt 14 28 16) := by
  have h : word pr 80 = 0x10e3703#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width84 (pr : Preset) : isRVC (half pr 84) = false := by cases pr <;> decide

theorem decode84 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 84 (readAt 15 28 24) := by
  have h : word pr 84 = 0x18e3783#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

end Lantern.Proofs.RISCV64.StorePrune
