import LanternProofs.RISCV64.ValidatorReward.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.ValidatorReward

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

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false


def halfAt (b : Nat → BitVec 8) (i : Nat) := (b (i+1)).append (b i)
def wordAt (b : Nat → BitVec 8) (i : Nat) := (((b (i+3)).append (b (i+2))).append (b (i+1))).append (b i)

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl


abbrev op7139 : instruction := .Make_instruction_C (.C_ADDI16SP 60#6)
theorem decop7139 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7139#16).run m = .ok op7139 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op7139
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev opf806 : instruction := .Make_instruction_C (.C_SDSP (6,.Regidx 1))
theorem decopf806 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf806#16).run m = .ok opf806 m := by
  unfold ext_decode_compressed encdec_compressed_backwards opf806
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

abbrev ope836 : instruction := .Make_instruction_C (.C_SDSP (2,.Regidx 13))
theorem decope836 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe836#16).run m = .ok ope836 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope836
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op85b2 : instruction := .Make_instruction_C (.C_MV (.Regidx 11,.Regidx 12))
theorem decop85b2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x85b2#16).run m = .ok op85b2 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op85b2
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op0830 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4,6))
theorem decop0830 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x830#16).run m = .ok op0830 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op0830
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev ope931 : instruction := .Make_instruction_C (.C_BNEZ (42,.Cregidx 2))
theorem decope931 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe931#16).run m = .ok ope931 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope931
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op0828 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 2,6))
theorem decop0828 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x828#16).run m = .ok op0828 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op0828
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op100c : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3,8))
theorem decop100c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x100c#16).run m = .ok op100c m := by
  unfold ext_decode_compressed encdec_compressed_backwards op100c
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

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

abbrev op618c : instruction := .Make_instruction_C (.C_LD (0,.Cregidx 3,.Cregidx 3))
theorem decop618c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x618c#16).run m = .ok op618c m := by
  unfold ext_decode_compressed encdec_compressed_backwards op618c
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op000808b7 : instruction := .Make_instruction_U (.UTYPE (128,.Regidx 17,.LUI))
theorem decop000808b7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x808b7#32).run m = .ok op000808b7 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op13088893 : instruction := .Make_instruction_I (.ITYPE (304,.Regidx 17,.Regidx 17,.ADDI))
theorem decop13088893 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x13088893#32).run m = .ok op13088893 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op98aa : instruction := .Make_instruction_C (.C_ADD (.Regidx 17,.Regidx 10))
theorem decop98aa (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok op98aa m := by
  unfold ext_decode_compressed encdec_compressed_backwards op98aa
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op0008b303 : instruction := .Make_instruction_L (.LOAD (0,.Regidx 17,.Regidx 6,false,8))
theorem decop0008b303 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x8b303#32).run m = .ok op0008b303 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op12888893 : instruction := .Make_instruction_I (.ITYPE (296,.Regidx 17,.Regidx 17,.ADDI))
theorem decop12888893 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x12888893#32).run m = .ok op12888893 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op0008b283 : instruction := .Make_instruction_L (.LOAD (0,.Regidx 17,.Regidx 5,false,8))
theorem decop0008b283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x8b283#32).run m = .ok op0008b283 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op92aa : instruction := .Make_instruction_C (.C_ADD (.Regidx 5,.Regidx 10))
theorem decop92aa (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x92aa#16).run m = .ok op92aa m := by
  unfold ext_decode_compressed encdec_compressed_backwards op92aa
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op059e : instruction := .Make_instruction_C (.C_SLLI (7,.Regidx 11))
theorem decop059e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x59e#16).run m = .ok op059e m := by
  unfold ext_decode_compressed encdec_compressed_backwards op059e
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op92ae : instruction := .Make_instruction_C (.C_ADD (.Regidx 5,.Regidx 11))
theorem decop92ae (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x92ae#16).run m = .ok op92ae m := by
  unfold ext_decode_compressed encdec_compressed_backwards op92ae
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op0502b283 : instruction := .Make_instruction_L (.LOAD (80,.Regidx 5,.Regidx 5,false,8))
theorem decop0502b283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x502b283#32).run m = .ok op0502b283 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op04000313 : instruction := .Make_instruction_I (.ITYPE (64,.Regidx 0,.Regidx 6,.ADDI))
theorem decop04000313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x4000313#32).run m = .ok op04000313 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op026282b3 : instruction := .Make_instruction_M (.MUL (.Regidx 6,.Regidx 5,.Regidx 5,{ result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
theorem decop026282b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x26282b3#32).run m = .ok op026282b3 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x26282b3#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards op026282b3
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

abbrev op7302 : instruction := .Make_instruction_C (.C_LDSP (4,.Regidx 6))
theorem decop7302 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7302#16).run m = .ok op7302 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op7302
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


abbrev op0022d293 : instruction := .Make_instruction_S (.SHIFTIOP (2,.Regidx 5,.Regidx 5,.SRLI))
theorem decop0022d293 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x22d293#32).run m = .ok op0022d293 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op6e42 : instruction := .Make_instruction_C (.C_LDSP (2,.Regidx 28))
theorem decop6e42 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6e42#16).run m = .ok op6e42 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6e42
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op005e3023 : instruction := .Make_instruction_S (.STORE (0,.Regidx 5,.Regidx 28,8))
theorem decop005e3023 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x5e3023#32).run m = .ok op005e3023 m := by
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

abbrev op70c2 : instruction := .Make_instruction_C (.C_LDSP (6,.Regidx 1))
theorem decop70c2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x70c2#16).run m = .ok op70c2 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op70c2
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op6121 : instruction := .Make_instruction_C (.C_ADDI16SP 4#6)
theorem decop6121 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6121#16).run m = .ok op6121 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6121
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

abbrev ope521 : instruction := .Make_instruction_C (.C_BNEZ (36,.Cregidx 2))
theorem decope521 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe521#16).run m = .ok ope521 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope521
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op3b9ad337 : instruction := .Make_instruction_U (.UTYPE (0x3b9ad,.Regidx 6,.LUI))
theorem decop3b9ad337 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x3b9ad337#32).run m = .ok op3b9ad337 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev opa0030313 : instruction := .Make_instruction_I (.ITYPE (0xa00,.Regidx 6,.Regidx 6,.ADDI))
theorem decopa0030313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xa0030313#32).run m = .ok opa0030313 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op63e2 : instruction := .Make_instruction_C (.C_LDSP (3,.Regidx 7))
theorem decop63e2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x63e2#16).run m = .ok op63e2 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op63e2
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op027282b3 : instruction := .Make_instruction_M (.MUL (.Regidx 7,.Regidx 5,.Regidx 5,{ result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
theorem decop027282b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x27282b3#32).run m = .ok op027282b3 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x27282b3#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards op027282b3
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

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

abbrev ope921 : instruction := .Make_instruction_C (.C_BNEZ (40,.Cregidx 2))
theorem decope921 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe921#16).run m = .ok ope921 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope921
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op6885 : instruction := .Make_instruction_C (.C_LUI (1,.Regidx 17))
theorem decop6885 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6885#16).run m = .ok op6885 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6885
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev ope131 : instruction := .Make_instruction_C (.C_BNEZ (34,.Cregidx 2))
theorem decope131 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe131#16).run m = .ok ope131 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope131
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

end Lantern.Proofs.RISCV64.ValidatorReward
