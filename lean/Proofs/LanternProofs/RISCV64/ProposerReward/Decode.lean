import LanternProofs.RISCV64.ProposerReward.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.ProposerReward

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetProposerReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false


def halfAt (b : Nat → BitVec 8) (i : Nat) := (b (i+1)).append (b i)
def wordAt (b : Nat → BitVec 8) (i : Nat) := (((b (i+3)).append (b (i+2))).append (b (i+1))).append (b i)

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl


abbrev op1101 : instruction := .Make_instruction_C (.C_ADDI (32#6,.Regidx 2))
theorem decop1101 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x1101#16).run m = .ok op1101 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op1101
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev ope806 : instruction := .Make_instruction_C (.C_SDSP (2,.Regidx 1))
theorem decope806 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe806#16).run m = .ok ope806 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope806
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev ope036 : instruction := .Make_instruction_C (.C_SDSP (0,.Regidx 13))
theorem decope036 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe036#16).run m = .ok ope036 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope036
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op0034 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 5,2))
theorem decop0034 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x34#16).run m = .ok op0034 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op0034
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev ope909 : instruction := .Make_instruction_C (.C_BNEZ (9,.Cregidx 2))
theorem decope909 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe909#16).run m = .ok ope909 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope909
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op62a2 : instruction := .Make_instruction_C (.C_LDSP (1,.Regidx 5))
theorem decop62a2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x62a2#16).run m = .ok op62a2 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op62a2
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op4321 : instruction := .Make_instruction_C (.C_LI (8,.Regidx 6))
theorem decop4321 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4321#16).run m = .ok op4321 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op4321
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op0262d2b3 : instruction := .Make_instruction_D (.DIV (.Regidx 6,.Regidx 5,.Regidx 5,true))
theorem decop0262d2b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x262d2b3#32).run m = .ok op0262d2b3 m := by
  unfold ext_decode encdec_backwards op0262d2b3
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_extM_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl


abbrev op6302 : instruction := .Make_instruction_C (.C_LDSP (0,.Regidx 6))
theorem decop6302 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6302#16).run m = .ok op6302 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6302
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op00533023 : instruction := .Make_instruction_S (.STORE (0,.Regidx 5,.Regidx 6,8))
theorem decop00533023 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x533023#32).run m = .ok op00533023 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op4501 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 10))
theorem decop4501 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok op4501 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op4501
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op60c2 : instruction := .Make_instruction_C (.C_LDSP (2,.Regidx 1))
theorem decop60c2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x60c2#16).run m = .ok op60c2 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op60c2
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op6105 : instruction := .Make_instruction_C (.C_ADDI16SP 2#6)
theorem decop6105 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6105#16).run m = .ok op6105 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6105
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op8082 : instruction := .Make_instruction_C (.C_JR (.Regidx 1))
theorem decop8082 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok op8082 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op8082
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

end Lantern.Proofs.RISCV64.ProposerReward
