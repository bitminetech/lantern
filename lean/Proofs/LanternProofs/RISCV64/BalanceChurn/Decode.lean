import LanternReference.BalanceCall
import LanternModels.RISCV64.lantern_get_balance_churn_limitImage
import LanternModels.RISCV64.lantern_get_exit_churn_limitImage
import LanternProofs.RISCV64.lantern_get_total_active_balance.Control

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BalanceChurn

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

open Lantern.Reference.BalanceChurn

abbrev cpuStep := _root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep
abbrev mkEvent := _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
abbrev SailDWalk := _root_.Lantern.RISCV64.lantern_get_total_active_balance.SailDWalk

def stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  26 + _root_.Lantern.RISCV64.lantern_get_total_active_balance.stepBound m a.toBalance

abbrev iAddi16spSub : instruction := .Make_instruction_C (.C_ADDI16SP 61#6)
abbrev iSdsp4_1     : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5))
abbrev iSdsp0_11    : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5))
abbrev iSdsp1_13    : instruction := .Make_instruction_C (.C_SDSP (1#6, .Regidx 13#5))
abbrev iAddi4spn12  : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4#3, 4#8))
abbrev iAuipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
abbrev iJalr (lo : BitVec 12)  : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
abbrev iLdsp0_11    : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5))
abbrev iLdsp2_5     : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 5#5))

abbrev iCmv11_12 : instruction := .Make_instruction_C (.C_MV (.Regidx 11#5, .Regidx 12#5))
abbrev iBnez : instruction := .Make_instruction_C (.C_BNEZ (24#8, .Cregidx 2#3))
abbrev iLdsp1_13 : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 13#5))
abbrev iLd160 : instruction := .Make_instruction_L (.LOAD (160#12, .Regidx 11#5, .Regidx 6#5, false, 8))
abbrev iLd1368 : instruction := .Make_instruction_L (.LOAD (1368#12, .Regidx 11#5, .Regidx 6#5, false, 8))
abbrev iLd176 : instruction := .Make_instruction_L (.LOAD (176#12, .Regidx 11#5, .Regidx 6#5, false, 8))
abbrev iBltu : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 5#5, .Regidx 6#5, .BLTU))
abbrev iDiv5 : instruction := .Make_instruction_D (.DIV (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, true))
abbrev iDiv7 : instruction := .Make_instruction_D (.DIV (.Regidx 6#5, .Regidx 5#5, .Regidx 7#5, true))
abbrev iLui : instruction := .Make_instruction_U (.UTYPE (0x3b9ad#20, .Regidx 6#5, .LUI))
abbrev iAddi : instruction := .Make_instruction_I (.ITYPE (0xa00#12, .Regidx 6#5, .Regidx 6#5, .ADDI))
abbrev iMul : instruction := .Make_instruction_M (.MUL (.Regidx 6#5, .Regidx 7#5, .Regidx 5#5,
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
abbrev iSd : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 13#5, 8))
abbrev iCmv5_6      : instruction := .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 6#5))
abbrev iCli10_0     : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
abbrev iLdsp4_1     : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5))
abbrev iAddi16spAdd : instruction := .Make_instruction_C (.C_ADDI16SP 3#6)
abbrev iJrRa        : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

theorem dec_addi16sp_sub (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7179#16).run m = .ok iAddi16spSub m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi16spSub
  simp (config := {decide := true}) [run_andM, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_sdsp4_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf006#16).run m = .ok iSdsp4_1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp4_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_sdsp0_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe02e#16).run m = .ok iSdsp0_11 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp0_11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_sdsp1_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe436#16).run m = .ok iSdsp1_13 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp1_13
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_addi4spn12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0810#16).run m = .ok iAddi4spn12 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi4spn12
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_ldsp0_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6582#16).run m = .ok iLdsp0_11 m := by
  have hne : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp0_11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

theorem dec_ldsp2_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x62c2#16).run m = .ok iLdsp2_5 m := by
  have hne : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp2_5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

theorem dec_cmv11_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x85b2#16).run m = .ok iCmv11_12 m := by
  have hne : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  have hne2 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCmv11_12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne2]

theorem dec_bnez (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe905#16).run m = .ok iBnez m := by
  unfold ext_decode_compressed encdec_compressed_backwards iBnez
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_cmv5_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x829a#16).run m = .ok iCmv5_6 m := by
  have hne : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  have hne2 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCmv5_6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne2]

theorem dec_ldsp1_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x66a2#16).run m = .ok iLdsp1_13 m := by
  have hne : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp1_13
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

theorem dec_cli10_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iCli10_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli10_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_ldsp4_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7082#16).run m = .ok iLdsp4_1 m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp4_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

theorem dec_addi16sp_add (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6145#16).run m = .ok iAddi16spAdd m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi16spAdd
  simp (config := {decide := true}) [run_andM, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_jr_ra (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iJrRa m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iJrRa
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_ld160 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a05b303#32).run m = .ok iLd160 m := by
  unfold ext_decode encdec_backwards iLd160
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_ld1368 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x5585b303#32).run m = .ok iLd1368 m := by
  unfold ext_decode encdec_backwards iLd1368
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_ld176 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0b05b303#32).run m = .ok iLd176 m := by
  unfold ext_decode encdec_backwards iLd176
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_bltu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00536363#32).run m = .ok iBltu m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_lui (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x3b9ad337#32).run m = .ok iLui m := by
  unfold ext_decode encdec_backwards iLui
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_addi (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xa0030313#32).run m = .ok iAddi m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_sd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0056b023#32).run m = .ok iSd m := by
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
set_option maxHeartbeats 40000000 in
theorem dec_div7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0262d3b3#32).run m = .ok iDiv7 m := by
  unfold ext_decode encdec_backwards iDiv7
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_extM_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_mul (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x026382b3#32).run m = .ok iMul m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x026382b3#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards iMul
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

end Lantern.Proofs.RISCV64.BalanceChurn
