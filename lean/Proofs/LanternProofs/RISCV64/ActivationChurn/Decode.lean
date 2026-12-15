import LanternReference.ActivationCall
import LanternModels.RISCV64.lantern_get_activation_exit_churn_limitImage
import LanternModels.RISCV64.lantern_get_activation_churn_limitImage
import LanternProofs.RISCV64.BalanceChurn.Equal

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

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

open Lantern.Reference.ActivationChurn


def stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  20 + Lantern.Proofs.RISCV64.BalanceChurn.stepBound m a

abbrev iBnez : instruction := .Make_instruction_C (.C_BNEZ (12#8, .Cregidx 2#3))
abbrev iBltu : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 6#5, .Regidx 5#5, .BLTU))
abbrev iSdsp0_10 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5))
theorem dec_sdsp0_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe02a#16).run m = .ok iSdsp0_10 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp0_10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

abbrev iSdsp1_11 : instruction := .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5))
theorem dec_sdsp1_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe42e#16).run m = .ok iSdsp1_11 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp1_11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

abbrev iSdsp2_13 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 13#5))
theorem dec_sdsp2_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe836#16).run m = .ok iSdsp2_13 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp2_13
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

abbrev iLdsp1_11 : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 11#5))
theorem dec_ldsp1_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x65a2#16).run m = .ok iLdsp1_11 m := by
  have hne : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp1_11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp3_5 : instruction := .Make_instruction_C (.C_LDSP (3#6, .Regidx 5#5))
theorem dec_ldsp3_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x62e2#16).run m = .ok iLdsp3_5 m := by
  have hne : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp3_5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iLdsp2_13 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 13#5))
theorem dec_ldsp2_13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x66c2#16).run m = .ok iLdsp2_13 m := by
  have hne : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp2_13
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

abbrev iAddi4spn13_4 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 5#3, 4#8))
theorem dec_addi4spn13_4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0814#16).run m = .ok iAddi4spn13_4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi4spn13_4
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

abbrev iAddi4spn13_6 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 5#3, 6#8))
theorem dec_addi4spn13_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0834#16).run m = .ok iAddi4spn13_6 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi4spn13_6
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

abbrev iLd184 : instruction := .Make_instruction_L (.LOAD (184#12, .Regidx 11#5, .Regidx 6#5, false, 8))
theorem dec_ld184 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0b85b303#32).run m = .ok iLd184 m := by
  unfold ext_decode encdec_backwards iLd184
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

abbrev iLd1384 : instruction := .Make_instruction_L (.LOAD (1384#12, .Regidx 11#5, .Regidx 6#5, false, 8))
theorem dec_ld1384 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x5685b303#32).run m = .ok iLd1384 m := by
  unfold ext_decode encdec_backwards iLd1384
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem dec_bnez (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xed01#16).run m = .ok iBnez m := by
  unfold ext_decode_compressed encdec_compressed_backwards iBnez
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_bltu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0062e363#32).run m = .ok iBltu m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl


end Lantern.Proofs.RISCV64.ActivationChurn
