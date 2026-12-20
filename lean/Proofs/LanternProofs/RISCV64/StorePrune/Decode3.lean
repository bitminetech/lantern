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

theorem width88 (pr : Preset) : isRVC (half pr 88) = false := by cases pr <;> decide

theorem decode88 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 88 (addi 31 0 (if pr = .mainnet then 576 else 328)) := by
  have h : word pr 88 = (if pr = .mainnet then 0x24000f93#32 else 0x14800f93#32) := by cases pr <;> decide
  rw [Dec32, h]
  split <;> simp_all only [↓reduceIte]
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width92 (pr : Preset) : isRVC (half pr 92) = true := by cases pr <;> decide

theorem decode92 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 92 (.Make_instruction_C (.C_MV (.Regidx 20,.Regidx 19))) := by
  have h : half pr 92 = 0x8a4e#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width94 (pr : Preset) : isRVC (half pr 94) = false := by cases pr <;> decide

theorem decode94 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 94 (br 20 0 300 .BEQ) := by
  have h : word pr 94 = 0x120a0663#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width98 (pr : Preset) : isRVC (half pr 98) = true := by cases pr <;> decide

theorem decode98 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 98 (.Make_instruction_C (.C_ADDI (63,.Regidx 20))) := by
  have h : half pr 98 = 0x1a7d#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width100 (pr : Preset) : isRVC (half pr 100) = false := by cases pr <;> decide

theorem decode100 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 100 (.Make_instruction_M (.MUL (.Regidx 31,.Regidx 20,.Regidx 5,lantern_store_size.mulOp))) := by
  have h : word pr 100 = 0x3fa02b3#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width104 (pr : Preset) : isRVC (half pr 104) = true := by cases pr <;> decide

theorem decode104 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr m 104 (.Make_instruction_C (.C_ADD (.Regidx 5,.Regidx 21))) := by
  have h : half pr 104 = 0x92d6#16 := by cases pr <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,run_orM,sp,zero_extend,Sail.BitVec.zeroExtend,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards]

theorem width106 (pr : Preset) : isRVC (half pr 106) = false := by cases pr <;> decide

theorem decode106 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 106 (readAt 6 5 0) := by
  have h : word pr 106 = 0x2b303#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width110 (pr : Preset) : isRVC (half pr 110) = false := by cases pr <;> decide

theorem decode110 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 110 (br 6 12 8176 .BNE) := by
  have h : word pr 110 = 0xfec318e3#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width114 (pr : Preset) : isRVC (half pr 114) = false := by cases pr <;> decide

theorem decode114 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 114 (readAt 6 5 8) := by
  have h : word pr 114 = 0x82b303#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem width118 (pr : Preset) : isRVC (half pr 118) = false := by cases pr <;> decide

theorem decode118 (pr : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr m 118 (br 6 13 8168 .BNE) := by
  have h : word pr 118 = 0xfed314e3#32 := by cases pr <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

end Lantern.Proofs.RISCV64.StorePrune
