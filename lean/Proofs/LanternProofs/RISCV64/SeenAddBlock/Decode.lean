import LanternProofs.RISCV64.SeenAddBlock.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBlock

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

open Lantern.Reference.SeenAddBlock

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false


def halfAt (b : Nat → BitVec 8) (i : Nat) := (b (i+1)).append (b i)
def wordAt (b : Nat → BitVec 8) (i : Nat) := (((b (i+3)).append (b (i+2))).append (b (i+1))).append (b i)

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl


abbrev op7159 : instruction := .Make_instruction_C (.C_ADDI16SP 57#6)
theorem decop7159 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7159#16).run m = .ok op7159 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op7159
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev opf086 : instruction := .Make_instruction_C (.C_SDSP (12,.Regidx 1))
theorem decopf086 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf086#16).run m = .ok opf086 m := by
  unfold ext_decode_compressed encdec_compressed_backwards opf086
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op6210 : instruction := .Make_instruction_C (.C_LD (0,.Cregidx 4,.Cregidx 4))
theorem decop6210 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6210#16).run m = .ok op6210 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6210
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op6294 : instruction := .Make_instruction_C (.C_LD (0,.Cregidx 5,.Cregidx 5))
theorem decop6294 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6294#16).run m = .ok op6294 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6294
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

abbrev op02853283 : instruction := .Make_instruction_L (.LOAD (40,.Regidx 10,.Regidx 5,false,8))
theorem decop02853283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02853283#32).run m = .ok op02853283 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op03053303 : instruction := .Make_instruction_L (.LOAD (48,.Regidx 10,.Regidx 6,false,8))
theorem decop03053303 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03053303#32).run m = .ok op03053303 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op9516 : instruction := .Make_instruction_C (.C_ADD (.Regidx 10,.Regidx 5))
theorem decop9516 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x9516#16).run m = .ok op9516 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op9516
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op03000393 : instruction := .Make_instruction_I (.ITYPE (48,.Regidx 0,.Regidx 7,.ADDI))
theorem decop03000393 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03000393#32).run m = .ok op03000393 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op1010 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4, 8))
theorem decop1010 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x1010#16).run m = .ok op1010 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op1010
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op02663023 : instruction := .Make_instruction_S (.STORE (32,.Regidx 6,.Regidx 12,8))
theorem decop02663023 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02663023#32).run m = .ok op02663023 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op02763423 : instruction := .Make_instruction_S (.STORE (40,.Regidx 7,.Regidx 12,8))
theorem decop02763423 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02763423#32).run m = .ok op02763423 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev opfe08 : instruction := .Make_instruction_C (.C_SD (7,.Cregidx 4,.Cregidx 2))
theorem decopfe08 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xfe08#16).run m = .ok opfe08 m := by
  unfold ext_decode_compressed encdec_compressed_backwards opfe08
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op0005b283 : instruction := .Make_instruction_L (.LOAD (0,.Regidx 11,.Regidx 5,false,8))
theorem decop0005b283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0005b283#32).run m = .ok op0005b283 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op0085b303 : instruction := .Make_instruction_L (.LOAD (8,.Regidx 11,.Regidx 6,false,8))
theorem decop0085b303 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0085b303#32).run m = .ok op0085b303 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op00563023 : instruction := .Make_instruction_S (.STORE (0,.Regidx 5,.Regidx 12,8))
theorem decop00563023 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00563023#32).run m = .ok op00563023 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op00663423 : instruction := .Make_instruction_S (.STORE (8,.Regidx 6,.Regidx 12,8))
theorem decop00663423 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00663423#32).run m = .ok op00663423 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op0105b283 : instruction := .Make_instruction_L (.LOAD (16,.Regidx 11,.Regidx 5,false,8))
theorem decop0105b283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0105b283#32).run m = .ok op0105b283 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op0185b303 : instruction := .Make_instruction_L (.LOAD (24,.Regidx 11,.Regidx 6,false,8))
theorem decop0185b303 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0185b303#32).run m = .ok op0185b303 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op00563823 : instruction := .Make_instruction_S (.STORE (16,.Regidx 5,.Regidx 12,8))
theorem decop00563823 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00563823#32).run m = .ok op00563823 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op00663c23 : instruction := .Make_instruction_S (.STORE (24,.Regidx 6,.Regidx 12,8))
theorem decop00663c23 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00663c23#32).run m = .ok op00663c23 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op85b2 : instruction := .Make_instruction_C (.C_MV (.Regidx 11,.Regidx 12))
theorem decop85b2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x85b2#16).run m = .ok op85b2 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op85b2
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op03060613 : instruction := .Make_instruction_I (.ITYPE (48,.Regidx 12,.Regidx 12,.ADDI))
theorem decop03060613 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03060613#32).run m = .ok op03060613 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op62c6 : instruction := .Make_instruction_C (.C_LDSP (10,.Regidx 5))
theorem decop62c6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x62c6#16).run m = .ok op62c6 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op62c6
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op6366 : instruction := .Make_instruction_C (.C_LDSP (11,.Regidx 6))
theorem decop6366 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6366#16).run m = .ok op6366 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6366
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op53fd : instruction := .Make_instruction_C (.C_LI (63,.Regidx 7))
theorem decop53fd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x53fd#16).run m = .ok op53fd m := by
  unfold ext_decode_compressed encdec_compressed_backwards op53fd
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op4501 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 10))
theorem decop4501 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok op4501 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op4501
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op00728863 : instruction := .Make_instruction_B (.BTYPE (16,.Regidx 7,.Regidx 5,.BEQ))
theorem decop00728863 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00728863#32).run m = .ok op00728863 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op027282b3 : instruction := .Make_instruction_M (.MUL (.Regidx 7,.Regidx 5,.Regidx 5,{ result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
theorem decop027282b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x027282b3#32).run m = .ok op027282b3 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op00530533 : instruction := .Make_instruction_R (.RTYPE (.Regidx 5,.Regidx 6,.Regidx 10,.ADD))
theorem decop00530533 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00530533#32).run m = .ok op00530533 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev ope939 : instruction := .Make_instruction_C (.C_BNEZ (43,.Cregidx 2))
theorem decope939 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe939#16).run m = .ok ope939 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope939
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

abbrev op92aa : instruction := .Make_instruction_C (.C_ADD (.Regidx 5,.Regidx 10))
theorem decop92aa (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x92aa#16).run m = .ok op92aa m := by
  unfold ext_decode_compressed encdec_compressed_backwards op92aa
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op06053383 : instruction := .Make_instruction_L (.LOAD (96,.Regidx 10,.Regidx 7,false,8))
theorem decop06053383 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06053383#32).run m = .ok op06053383 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op02853e03 : instruction := .Make_instruction_L (.LOAD (40,.Regidx 10,.Regidx 28,false,8))
theorem decop02853e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02853e03#32).run m = .ok op02853e03 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op41c383b3 : instruction := .Make_instruction_R (.RTYPE (.Regidx 28,.Regidx 7,.Regidx 7,.SUB))
theorem decop41c383b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x41c383b3#32).run m = .ok op41c383b3 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op03000e13 : instruction := .Make_instruction_I (.ITYPE (48,.Regidx 0,.Regidx 28,.ADDI))
theorem decop03000e13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03000e13#32).run m = .ok op03000e13 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op03c3d3b3 : instruction := .Make_instruction_D (.DIV (.Regidx 28,.Regidx 7,.Regidx 7,true))
theorem decop03c3d3b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03c3d3b3#32).run m = .ok op03c3d3b3 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op04737163 : instruction := .Make_instruction_B (.BTYPE (66,.Regidx 7,.Regidx 6,.BGEU))
theorem decop04737163 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04737163#32).run m = .ok op04737163 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op03c303b3 : instruction := .Make_instruction_M (.MUL (.Regidx 28,.Regidx 6,.Regidx 7,{ result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
theorem decop03c303b3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03c303b3#32).run m = .ok op03c303b3 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op929e : instruction := .Make_instruction_C (.C_ADD (.Regidx 5,.Regidx 7))
theorem decop929e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x929e#16).run m = .ok op929e m := by
  unfold ext_decode_compressed encdec_compressed_backwards op929e
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op0305 : instruction := .Make_instruction_C (.C_ADDI (1,.Regidx 6))
theorem decop0305 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0305#16).run m = .ok op0305 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op0305
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op02653823 : instruction := .Make_instruction_S (.STORE (48,.Regidx 6,.Regidx 10,8))
theorem decop02653823 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02653823#32).run m = .ok op02653823 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op0005b803 : instruction := .Make_instruction_L (.LOAD (0,.Regidx 11,.Regidx 16,false,8))
theorem decop0005b803 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0005b803#32).run m = .ok op0005b803 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op0085b883 : instruction := .Make_instruction_L (.LOAD (8,.Regidx 11,.Regidx 17,false,8))
theorem decop0085b883 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0085b883#32).run m = .ok op0085b883 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op0102b023 : instruction := .Make_instruction_S (.STORE (0,.Regidx 16,.Regidx 5,8))
theorem decop0102b023 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0102b023#32).run m = .ok op0102b023 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op0112b423 : instruction := .Make_instruction_S (.STORE (8,.Regidx 17,.Regidx 5,8))
theorem decop0112b423 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0112b423#32).run m = .ok op0112b423 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op0105b803 : instruction := .Make_instruction_L (.LOAD (16,.Regidx 11,.Regidx 16,false,8))
theorem decop0105b803 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0105b803#32).run m = .ok op0105b803 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op0185b883 : instruction := .Make_instruction_L (.LOAD (24,.Regidx 11,.Regidx 17,false,8))
theorem decop0185b883 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0185b883#32).run m = .ok op0185b883 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op0102b823 : instruction := .Make_instruction_S (.STORE (16,.Regidx 16,.Regidx 5,8))
theorem decop0102b823 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0102b823#32).run m = .ok op0102b823 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op0112bc23 : instruction := .Make_instruction_S (.STORE (24,.Regidx 17,.Regidx 5,8))
theorem decop0112bc23 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0112bc23#32).run m = .ok op0112bc23 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards]
  all_goals rfl

abbrev op8516 : instruction := .Make_instruction_C (.C_MV (.Regidx 10,.Regidx 5))
theorem decop8516 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8516#16).run m = .ok op8516 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op8516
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

abbrev opf110 : instruction := .Make_instruction_C (.C_SD (4,.Cregidx 2,.Cregidx 4))
theorem decopf110 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf110#16).run m = .ok opf110 m := by
  unfold ext_decode_compressed encdec_compressed_backwards opf110
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op6662 : instruction := .Make_instruction_C (.C_LDSP (3,.Regidx 12))
theorem decop6662 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6662#16).run m = .ok op6662 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6662
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev opf510 : instruction := .Make_instruction_C (.C_SD (5,.Cregidx 2,.Cregidx 4))
theorem decopf510 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf510#16).run m = .ok opf510 m := by
  unfold ext_decode_compressed encdec_compressed_backwards opf510
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op7086 : instruction := .Make_instruction_C (.C_LDSP (12,.Regidx 1))
theorem decop7086 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7086#16).run m = .ok op7086 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op7086
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op6165 : instruction := .Make_instruction_C (.C_ADDI16SP 7#6)
theorem decop6165 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6165#16).run m = .ok op6165 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6165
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

abbrev op4505 : instruction := .Make_instruction_C (.C_LI (1,.Regidx 10))
theorem decop4505 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4505#16).run m = .ok op4505 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op4505
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

end Lantern.Proofs.RISCV64.SeenAddBlock
