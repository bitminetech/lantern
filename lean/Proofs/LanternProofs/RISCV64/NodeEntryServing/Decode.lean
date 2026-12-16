import LanternProofs.RISCV64.NodeEntryServing.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.NodeEntryServing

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

open Lantern.Reference.NodeEntryServing

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false


def halfAt (b : Nat → BitVec 8) (i : Nat) := (b (i+1)).append (b i)
def wordAt (b : Nat → BitVec 8) (i : Nat) := (((b (i+3)).append (b (i+2))).append (b (i+1))).append (b i)

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl


abbrev op7179 : instruction := .Make_instruction_C (.C_ADDI16SP 61#6)
theorem decop7179 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7179#16).run m = .ok op7179 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op7179
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev opf006 : instruction := .Make_instruction_C (.C_SDSP (4,.Regidx 1))
theorem decopf006 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf006#16).run m = .ok opf006 m := by
  unfold ext_decode_compressed encdec_compressed_backwards opf006
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev ope02a : instruction := .Make_instruction_C (.C_SDSP (0,.Regidx 10))
theorem decope02a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe02a#16).run m = .ok ope02a m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope02a
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev ope42e : instruction := .Make_instruction_C (.C_SDSP (1,.Regidx 11))
theorem decope42e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe42e#16).run m = .ok ope42e m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope42e
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev ope832 : instruction := .Make_instruction_C (.C_SDSP (2,.Regidx 12))
theorem decope832 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe832#16).run m = .ok ope832 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope832
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev opec36 : instruction := .Make_instruction_C (.C_SDSP (3,.Regidx 13))
theorem decopec36 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xec36#16).run m = .ok opec36 m := by
  unfold ext_decode_compressed encdec_compressed_backwards opec36
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op04860613 : instruction := .Make_instruction_I (.ITYPE (72,.Regidx 12,.Regidx 12,.ADDI))
theorem decop04860613 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04860613#32).run m = .ok op04860613 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op66e2 : instruction := .Make_instruction_C (.C_LDSP (3,.Regidx 13))
theorem decop66e2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x66e2#16).run m = .ok op66e2 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op66e2
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op0006b283 : instruction := .Make_instruction_L (.LOAD (0,.Regidx 13,.Regidx 5,false,8))
theorem decop0006b283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0006b283#32).run m = .ok op0006b283 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op00029b63 : instruction := .Make_instruction_B (.BTYPE (22,.Regidx 0,.Regidx 5,.BNE))
theorem decop00029b63 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00029b63#32).run m = .ok op00029b63 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op6502 : instruction := .Make_instruction_C (.C_LDSP (0,.Regidx 10))
theorem decop6502 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6502#16).run m = .ok op6502 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6502
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op65a2 : instruction := .Make_instruction_C (.C_LDSP (1,.Regidx 11))
theorem decop65a2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x65a2#16).run m = .ok op65a2 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op65a2
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op6642 : instruction := .Make_instruction_C (.C_LDSP (2,.Regidx 12))
theorem decop6642 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6642#16).run m = .ok op6642 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6642
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op0d860613 : instruction := .Make_instruction_I (.ITYPE (216,.Regidx 12,.Regidx 12,.ADDI))
theorem decop0d860613 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0d860613#32).run m = .ok op0d860613 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op7082 : instruction := .Make_instruction_C (.C_LDSP (4,.Regidx 1))
theorem decop7082 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7082#16).run m = .ok op7082 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op7082
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op6145 : instruction := .Make_instruction_C (.C_ADDI16SP 3#6)
theorem decop6145 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6145#16).run m = .ok op6145 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6145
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

end Lantern.Proofs.RISCV64.NodeEntryServing
