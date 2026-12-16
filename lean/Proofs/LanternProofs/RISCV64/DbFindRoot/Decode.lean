import LanternProofs.RISCV64.DbFindRoot.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.DbFindRoot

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

open Lantern.Reference.DbFindRoot

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false


def halfAt (b : Nat → BitVec 8) (i : Nat) := (b (i+1)).append (b i)
def wordAt (b : Nat → BitVec 8) (i : Nat) := (((b (i+3)).append (b (i+2))).append (b (i+1))).append (b i)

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

abbrev ope02a : instruction := .Make_instruction_C (.C_SDSP (0,.Regidx 10))
theorem decope02a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe02a#16).run m = .ok ope02a m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope02a
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev ope432 : instruction := .Make_instruction_C (.C_SDSP (1,.Regidx 12))
theorem decope432 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe432#16).run m = .ok ope432 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ope432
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

abbrev op0002b503 : instruction := .Make_instruction_L (.LOAD (0,.Regidx 5,.Regidx 10,false,8))
theorem decop0002b503 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0002b503#32).run m = .ok op0002b503 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op52fd : instruction := .Make_instruction_C (.C_LI (63,.Regidx 5))
theorem decop52fd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x52fd#16).run m = .ok op52fd m := by
  unfold ext_decode_compressed encdec_compressed_backwards op52fd
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op00550663 : instruction := .Make_instruction_B (.BTYPE (12,.Regidx 5,.Regidx 10,.BEQ))
theorem decop00550663 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00550663#32).run m = .ok op00550663 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op6282 : instruction := .Make_instruction_C (.C_LDSP (0,.Regidx 5))
theorem decop6282 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6282#16).run m = .ok op6282 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op6282
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op0082b283 : instruction := .Make_instruction_L (.LOAD (8,.Regidx 5,.Regidx 5,false,8))
theorem decop0082b283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0082b283#32).run m = .ok op0082b283 m := by
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]
  all_goals rfl

abbrev op9516 : instruction := .Make_instruction_C (.C_ADD (.Regidx 10,.Regidx 5))
theorem decop9516 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x9516#16).run m = .ok op9516 m := by
  unfold ext_decode_compressed encdec_compressed_backwards op9516
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,sp,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev op00a2b023 : instruction := .Make_instruction_S (.STORE (0,.Regidx 10,.Regidx 5,8))
theorem decop00a2b023 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00a2b023#32).run m = .ok op00a2b023 m := by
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

end Lantern.Proofs.RISCV64.DbFindRoot
