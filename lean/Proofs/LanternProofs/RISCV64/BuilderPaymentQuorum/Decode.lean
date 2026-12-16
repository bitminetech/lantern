import LanternReference.QuorumCall
import LanternModels.RISCV64.lantern_get_builder_payment_quorum_thresholdImage
import LanternProofs.RISCV64.lantern_get_total_active_balance.Control

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BuilderPaymentQuorum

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

open Lantern.Reference.BuilderPaymentQuorum

abbrev cpuStep := _root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep
abbrev mkEvent := _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
abbrev SailDWalk := _root_.Lantern.RISCV64.lantern_get_total_active_balance.SailDWalk

def stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  40 + _root_.Lantern.RISCV64.lantern_get_total_active_balance.stepBound m a

abbrev iAddi16spSub : instruction := .Make_instruction_C (.C_ADDI16SP 57#6)
abbrev iAuipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
abbrev iJalr (lo : BitVec 12)  : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
abbrev iBnez : instruction := .Make_instruction_C (.C_BNEZ (17#8, .Cregidx 2#3))
abbrev iDiv5 : instruction := .Make_instruction_D (.DIV (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, true))
abbrev iMul : instruction := .Make_instruction_M (.MUL (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5,
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
abbrev iSd : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 9#5, 8))
abbrev iCli10_0     : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
abbrev iAddi16spAdd : instruction := .Make_instruction_C (.C_ADDI16SP 7#6)
abbrev iJrRa        : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl


abbrev iMulhu : instruction := .Make_instruction_M (.MUL (.Regidx 6#5, .Regidx 5#5, .Regidx 7#5,
  { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
abbrev iOverflow : instruction := .Make_instruction_B (.BTYPE (46#13, .Regidx 0#5, .Regidx 7#5, .BNE))
abbrev iShift (k : Preset) : instruction :=
  .Make_instruction_S (.SHIFTIOP (if k = .mainnet then 5#6 else 3#6, .Regidx 5#5, .Regidx 5#5, .SRLI))
abbrev iSdsp2_1 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5))
theorem dec_sdsp2_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe806#16).run m = .ok iSdsp2_1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp2_1
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare]

abbrev iSdsp3_9 : instruction := .Make_instruction_C (.C_SDSP (3#6, .Regidx 9#5))
theorem dec_sdsp3_9 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xec26#16).run m = .ok iSdsp3_9 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp3_9
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare]

abbrev iSdsp4_18 : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 18#5))
theorem dec_sdsp4_18 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf04a#16).run m = .ok iSdsp4_18 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp4_18
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare]

abbrev iSdsp5_19 : instruction := .Make_instruction_C (.C_SDSP (5#6, .Regidx 19#5))
theorem dec_sdsp5_19 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf44e#16).run m = .ok iSdsp5_19 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp5_19
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare]

abbrev iSdsp6_20 : instruction := .Make_instruction_C (.C_SDSP (6#6, .Regidx 20#5))
theorem dec_sdsp6_20 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf852#16).run m = .ok iSdsp6_20 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp6_20
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare]

abbrev iSdsp7_21 : instruction := .Make_instruction_C (.C_SDSP (7#6, .Regidx 21#5))
theorem dec_sdsp7_21 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xfc56#16).run m = .ok iSdsp7_21 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp7_21
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare]

abbrev iSdsp8_22 : instruction := .Make_instruction_C (.C_SDSP (8#6, .Regidx 22#5))
theorem dec_sdsp8_22 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe0da#16).run m = .ok iSdsp8_22 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp8_22
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare]

abbrev iSdsp9_23 : instruction := .Make_instruction_C (.C_SDSP (9#6, .Regidx 23#5))
theorem dec_sdsp9_23 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe4de#16).run m = .ok iSdsp9_23 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp9_23
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare]

abbrev iSdsp10_24 : instruction := .Make_instruction_C (.C_SDSP (10#6, .Regidx 24#5))
theorem dec_sdsp10_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe8e2#16).run m = .ok iSdsp10_24 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp10_24
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare]

abbrev iSdsp11_25 : instruction := .Make_instruction_C (.C_SDSP (11#6, .Regidx 25#5))
theorem dec_sdsp11_25 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xece6#16).run m = .ok iSdsp11_25 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp11_25
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare]

abbrev iSdsp12_26 : instruction := .Make_instruction_C (.C_SDSP (12#6, .Regidx 26#5))
theorem dec_sdsp12_26 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf0ea#16).run m = .ok iSdsp12_26 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp12_26
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare]

abbrev iLdsp2_1 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5))
theorem dec_ldsp2_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x60c2#16).run m = .ok iLdsp2_1 m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp2_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp3_9 : instruction := .Make_instruction_C (.C_LDSP (3#6, .Regidx 9#5))
theorem dec_ldsp3_9 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x64e2#16).run m = .ok iLdsp3_9 m := by
  have hne : (regidx.Regidx 9#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp3_9
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp4_18 : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 18#5))
theorem dec_ldsp4_18 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7902#16).run m = .ok iLdsp4_18 m := by
  have hne : (regidx.Regidx 18#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp4_18
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp5_19 : instruction := .Make_instruction_C (.C_LDSP (5#6, .Regidx 19#5))
theorem dec_ldsp5_19 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x79a2#16).run m = .ok iLdsp5_19 m := by
  have hne : (regidx.Regidx 19#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp5_19
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp6_20 : instruction := .Make_instruction_C (.C_LDSP (6#6, .Regidx 20#5))
theorem dec_ldsp6_20 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7a42#16).run m = .ok iLdsp6_20 m := by
  have hne : (regidx.Regidx 20#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp6_20
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp7_21 : instruction := .Make_instruction_C (.C_LDSP (7#6, .Regidx 21#5))
theorem dec_ldsp7_21 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7ae2#16).run m = .ok iLdsp7_21 m := by
  have hne : (regidx.Regidx 21#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp7_21
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp8_22 : instruction := .Make_instruction_C (.C_LDSP (8#6, .Regidx 22#5))
theorem dec_ldsp8_22 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6b06#16).run m = .ok iLdsp8_22 m := by
  have hne : (regidx.Regidx 22#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp8_22
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp9_23 : instruction := .Make_instruction_C (.C_LDSP (9#6, .Regidx 23#5))
theorem dec_ldsp9_23 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6ba6#16).run m = .ok iLdsp9_23 m := by
  have hne : (regidx.Regidx 23#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp9_23
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp10_24 : instruction := .Make_instruction_C (.C_LDSP (10#6, .Regidx 24#5))
theorem dec_ldsp10_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6c46#16).run m = .ok iLdsp10_24 m := by
  have hne : (regidx.Regidx 24#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp10_24
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp11_25 : instruction := .Make_instruction_C (.C_LDSP (11#6, .Regidx 25#5))
theorem dec_ldsp11_25 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6ce6#16).run m = .ok iLdsp11_25 m := by
  have hne : (regidx.Regidx 25#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp11_25
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp12_26 : instruction := .Make_instruction_C (.C_LDSP (12#6, .Regidx 26#5))
theorem dec_ldsp12_26 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7d06#16).run m = .ok iLdsp12_26 m := by
  have hne : (regidx.Regidx 26#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp12_26
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp0_5 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 5#5))
theorem dec_ldsp0_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6282#16).run m = .ok iLdsp0_5 m := by
  have hne : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp0_5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iCmv9_12 : instruction := .Make_instruction_C (.C_MV (.Regidx 9#5, .Regidx 12#5))
theorem dec_cmv9_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x84b2#16).run m = .ok iCmv9_12 m := by
  have hne : (regidx.Regidx 9#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  have hne2 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCmv9_12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne2]

abbrev iCmv12_2 : instruction := .Make_instruction_C (.C_MV (.Regidx 12#5, .Regidx 2#5))
theorem dec_cmv12_2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x860a#16).run m = .ok iCmv12_2 m := by
  have hne : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  have hne2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCmv12_2
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne2]

abbrev iCli6_6     : instruction := .Make_instruction_C (.C_LI (6#6, .Regidx 6#5))
theorem dec_cli6_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4319#16).run m = .ok iCli6_6 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli6_6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

abbrev iCli6_10     : instruction := .Make_instruction_C (.C_LI (10#6, .Regidx 6#5))
theorem dec_cli6_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4329#16).run m = .ok iCli6_10 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli6_10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_addi16sp_sub (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7159#16).run m = .ok iAddi16spSub m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi16spSub
  simp (config := {decide := true}) [run_andM, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_bnez (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe10d#16).run m = .ok iBnez m := by
  unfold ext_decode_compressed encdec_compressed_backwards iBnez
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_cli10_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iCli10_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli10_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_addi16sp_add (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6165#16).run m = .ok iAddi16spAdd m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi16spAdd
  simp (config := {decide := true}) [run_andM, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_jr_ra (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iJrRa m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iJrRa
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_sd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0054b023#32).run m = .ok iSd m := by
  unfold ext_decode encdec_backwards iSd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_div5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0262d2b3#32).run m = .ok iDiv5 m := by
  unfold ext_decode encdec_backwards iDiv5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_extM_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_mul (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x026282b3#32).run m = .ok iMul m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x026282b3#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards iMul
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_mulhu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0262b3b3#32).run m = .ok iMulhu m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x0262b3b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards iMulhu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl


set_option maxHeartbeats 40000000 in
theorem dec_overflow (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02039763#32).run m = .ok iOverflow m := by
  unfold ext_decode encdec_backwards iOverflow
  simp (config := {decide := true}) [run_encdec_reg_ok,run_pause_ok,
    run_zicfilp_off m b.bare,Sail.BitVec.extractLsb,
    BitVec.extractLsb,encdec_bop_backwards] <;> rfl

set_option maxHeartbeats 40000000 in
theorem dec_shift (k : Preset) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (if k = .mainnet then 0x0052d293#32 else 0x0032d293#32)).run m = .ok (iShift k) m := by
  cases k <;> unfold ext_decode encdec_backwards iShift <;>
    simp (config := {decide := true}) [run_encdec_reg_ok,run_pause_ok,
      run_zicfilp_off m b.bare,Sail.BitVec.extractLsb,
      BitVec.extractLsb] <;> rfl

end Lantern.Proofs.RISCV64.BuilderPaymentQuorum
