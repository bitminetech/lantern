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

theorem width122 (pr : Preset) : isRVC (half pr 122) = false := by cases pr <;> decide

theorem decode122 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 122 (readAt 6 5 16) := by
  have h : word pr 122 = 0x102b303#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width126 (pr : Preset) : isRVC (half pr 126) = false := by cases pr <;> decide

theorem decode126 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 126 (br 6 14 8160 .BNE) := by
  have h : word pr 126 = 0xfee310e3#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width130 (pr : Preset) : isRVC (half pr 130) = false := by cases pr <;> decide

theorem decode130 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 130 (readAt 6 5 24) := by
  have h : word pr 130 = 0x182b303#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width134 (pr : Preset) : isRVC (half pr 134) = false := by cases pr <;> decide

theorem decode134 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 134 (br 6 15 8152 .BNE) := by
  have h : word pr 134 = 0xfcf31ce3#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width138 (pr : Preset) : isRVC (half pr 138) = true := by cases pr <;> decide

theorem decode138 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 138 (.Make_instruction_C (.C_LI (0,.Regidx 22))) := by
  have h : half pr 138 = 0x4b01#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width140 (pr : Preset) : isRVC (half pr 140) = true := by cases pr <;> decide

theorem decode140 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 140 (.Make_instruction_C (.C_LI (0,.Regidx 23))) := by
  have h : half pr 140 = 0x4b81#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width142 (pr : Preset) : isRVC (half pr 142) = false := by cases pr <;> decide

theorem decode142 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 142 (br 22 19 68 .BGEU) := by
  have h : word pr 142 = 0x53b7263#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width146 (pr : Preset) : isRVC (half pr 146) = true := by cases pr <;> decide

theorem decode146 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 146 (.Make_instruction_C (.C_LI (63,.Regidx 5))) := by
  have h : half pr 146 = 0x52fd#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width148 (pr : Preset) : isRVC (half pr 148) = false := by cases pr <;> decide

theorem decode148 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 148 (br 22 20 48 .BLTU) := by
  have h : word pr 148 = 0x34b6863#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width152 (pr : Preset) : isRVC (half pr 152) = false := by cases pr <;> decide

theorem decode152 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 152 (br 22 20 40 .BEQ) := by
  have h : word pr 152 = 0x34b0463#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

end Lantern.Proofs.RISCV64.StorePrune
