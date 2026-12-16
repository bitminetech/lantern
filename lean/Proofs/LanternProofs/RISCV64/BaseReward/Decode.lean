import LanternReference.RewardCall
import LanternModels.RISCV64.lantern_get_base_reward_per_incrementImage
import LanternProofs.RISCV64.lantern_get_total_active_balance.Control
import LanternProofs.RISCV64.lantern_integer_squareroot.Equal

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BaseReward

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

open Lantern.Reference.GetBaseRewardPerIncrement

abbrev cpuStep := _root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep
abbrev mkEvent := _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
abbrev SailDWalk := _root_.Lantern.RISCV64.lantern_get_total_active_balance.SailDWalk

def stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  416 + _root_.Lantern.RISCV64.lantern_get_total_active_balance.stepBound m a

abbrev iAddi16spSub : instruction := .Make_instruction_C (.C_ADDI16SP 61#6)
abbrev iSdsp4_1     : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5))
abbrev iSdsp0_12    : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 12#5))
abbrev iAddi4spn12  : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4#3, 2#8))
abbrev iAddi4spn10  : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 2#3, 2#8))
abbrev iAddi4spn11  : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 4#8))
abbrev iAuipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
abbrev iJalr (lo : BitVec 12)  : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
abbrev iLdsp2_5     : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 5#5))
abbrev iBnez : instruction := .Make_instruction_C (.C_BNEZ (19#8, .Cregidx 2#3))
abbrev iLui : instruction := .Make_instruction_U (.UTYPE (0x1dd#20, .Regidx 6#5, .LUI))
abbrev iAddi : instruction := .Make_instruction_I (.ITYPE (0xd65#12, .Regidx 6#5, .Regidx 6#5, .ADDI))
abbrev iShift : instruction := .Make_instruction_C (.C_SLLI (15#6, .Regidx 6#5))
abbrev iDiv6 : instruction := .Make_instruction_D (.DIV (.Regidx 5#5, .Regidx 6#5, .Regidx 6#5, true))
abbrev iLdsp0_7 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 7#5))
abbrev iSd : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 7#5, 8))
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

theorem dec_sdsp0_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe032#16).run m = .ok iSdsp0_12 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp0_12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_addi4spn12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0030#16).run m = .ok iAddi4spn12 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi4spn12
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_addi4spn10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0028#16).run m = .ok iAddi4spn10 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi4spn10
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_addi4spn11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x080c#16).run m = .ok iAddi4spn11 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi4spn11
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_ldsp0_7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6382#16).run m = .ok iLdsp0_7 m := by
  have hne : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp0_7
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

theorem dec_shift (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x033e#16).run m = .ok iShift m := by
  unfold ext_decode_compressed encdec_compressed_backwards iShift
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_ldsp2_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x62c2#16).run m = .ok iLdsp2_5 m := by
  have hne : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp2_5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

theorem dec_bnez (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe11d#16).run m = .ok iBnez m := by
  unfold ext_decode_compressed encdec_compressed_backwards iBnez
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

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
theorem dec_lui (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x001dd337#32).run m = .ok iLui m := by
  unfold ext_decode encdec_backwards iLui
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_addi (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xd6530313#32).run m = .ok iAddi m := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_sd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0063b023#32).run m = .ok iSd m := by
  unfold ext_decode encdec_backwards iSd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_div6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02535333#32).run m = .ok iDiv6 m := by
  unfold ext_decode encdec_backwards iDiv6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_extM_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl


end Lantern.Proofs.RISCV64.BaseReward
