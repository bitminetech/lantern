import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compute_time_at_slotImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.ComputeTimeAtSlot

/-!
Formal verification of `lantern_compute_time_at_slot` on RISC-V (`RV64GC`, LP64D) against
`Lantern.Reference.ComputeTimeAtSlot.spec` and the built-code image
`Lantern.Models.RISCV64.lantern_compute_time_at_slot.{bytes0, relocations0}`, executing on the
pinned Sail model (`Lantern.Models.RISCV64.stepScalar`).
-/

noncomputable section

namespace Lantern.RISCV64.lantern_compute_time_at_slot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compute_time_at_slot (bytes0 relocations0 variants Variant)
open Lantern.Reference
open Lantern.Reference.ComputeTimeAtSlot
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

abbrev spec := Lantern.Reference.ComputeTimeAtSlot.spec

def argsList (a : Args) : List Nat :=
  [a.genesisTime, a.slot, a.config, a.out]

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 17

/-! ## Linked Built-Code Image (`bytes0` + `relocations0`) -/

private def linkedBytes : ByteArray :=
  if relocations0 == [
    ⟨0x10, ".local+0x16", "R_RISCV_BRANCH"⟩,
    ⟨0x1e, ".local+0x38", "R_RISCV_BRANCH"⟩,
    ⟨0x28, ".local+0x38", "R_RISCV_BRANCH"⟩
  ] then
    let b1 := bytes0.data.set! 17 (bytes0.data[17]! ||| (0x03 : UInt8))
    let b2 := b1.set! 31 (b1[31]! ||| (0x0d : UInt8))
    let b3 := b2.set! 41 (b2[41]! ||| (0x08 : UInt8))
    ByteArray.mk b3
  else
    bytes0

private theorem bytes0_size : bytes0.size = 60 := by decide
private theorem linkedBytes_size : linkedBytes.size = 60 := by decide

private def linkedByte (i : Nat) : BitVec 8 :=
  (linkedBytes.data[i]!).toBitVec

private def lHalf (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private def lWord (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
    (linkedByte (off + 1))).append (linkedByte off)

private theorem lh_00 : lHalf 0x00 = 0x6118#16 := by decide
private theorem lh_02 : lHalf 0x02 = 0x619c#16 := by decide
private theorem lw_04 : lWord 0x04 = 0x3e800813#32 := by decide
private theorem lw_08 : lWord 0x08 = 0x030732b3#32 := by decide
private theorem lw_0c : lWord 0x0c = 0x03070333#32 := by decide
private theorem lw_10 : lWord 0x10 = 0x00028363#32 := by decide
private theorem lh_14 : lHalf 0x14 = 0x537d#16 := by decide
private theorem lw_16 : lWord 0x16 = 0x07863383#32 := by decide
private theorem lw_1a : lWord 0x1a = 0x0277b2b3#32 := by decide
private theorem lw_1e : lWord 0x1e = 0x00029d63#32 := by decide
private theorem lw_22 : lWord 0x22 = 0x027782b3#32 := by decide
private theorem lh_26 : lHalf 0x26 = 0x9316#16 := by decide
private theorem lw_28 : lWord 0x28 = 0x00536863#32 := by decide
private theorem lw_2c : lWord 0x2c = 0x03035333#32 := by decide
private theorem lw_30 : lWord 0x30 = 0x0066b023#32 := by decide
private theorem lh_34 : lHalf 0x34 = 0x4501#16 := by decide
private theorem lh_36 : lHalf 0x36 = 0x8082#16 := by decide
private theorem lh_38 : lHalf 0x38 = 0x4511#16 := by decide
private theorem lh_3a : lHalf 0x3a = 0x8082#16 := by decide

private theorem rvc_00 : isRVC 0x6118#16 = true := by decide
private theorem rvc_02 : isRVC 0x619c#16 = true := by decide
private theorem rvc_14 : isRVC 0x537d#16 = true := by decide
private theorem rvc_26 : isRVC 0x9316#16 = true := by decide
private theorem rvc_34 : isRVC 0x4501#16 = true := by decide
private theorem rvc_36 : isRVC 0x8082#16 = true := by decide
private theorem rvc_38 : isRVC 0x4511#16 = true := by decide
private theorem rvc_3a : isRVC 0x8082#16 = true := by decide

private theorem not_rvc_04 : isRVC (lHalf 0x04) = false := by decide
private theorem not_rvc_08 : isRVC (lHalf 0x08) = false := by decide
private theorem not_rvc_0c : isRVC (lHalf 0x0c) = false := by decide
private theorem not_rvc_10 : isRVC (lHalf 0x10) = false := by decide
private theorem not_rvc_16 : isRVC (lHalf 0x16) = false := by decide
private theorem not_rvc_1a : isRVC (lHalf 0x1a) = false := by decide
private theorem not_rvc_1e : isRVC (lHalf 0x1e) = false := by decide
private theorem not_rvc_22 : isRVC (lHalf 0x22) = false := by decide
private theorem not_rvc_28 : isRVC (lHalf 0x28) = false := by decide
private theorem not_rvc_2c : isRVC (lHalf 0x2c) = false := by decide
private theorem not_rvc_30 : isRVC (lHalf 0x30) = false := by decide

/-! ## Decoded Instructions -/

private abbrev i_cld_g    : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 6#3))
private abbrev i_cld_s    : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 7#3))
private abbrev i_addi1000 : instruction := .Make_instruction_I (.ITYPE (1000#12, .Regidx 0#5, .Regidx 16#5, .ADDI))
private abbrev i_mulhu1   : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 14#5, .Regidx 5#5,
  { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
private abbrev i_mul1     : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 14#5, .Regidx 6#5,
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i_beqz     : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 0#5, .Regidx 5#5, .BEQ))
private abbrev i_cli_m1   : instruction := .Make_instruction_C (.C_LI (63#6, .Regidx 6#5))
private abbrev i_ld_dur   : instruction := .Make_instruction_L (.LOAD (120#12, .Regidx 12#5, .Regidx 7#5, false, 8))
private abbrev i_mulhu2   : instruction := .Make_instruction_M (.MUL (.Regidx 7#5, .Regidx 15#5, .Regidx 5#5,
  { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
private abbrev i_bnez     : instruction := .Make_instruction_B (.BTYPE (26#13, .Regidx 0#5, .Regidx 5#5, .BNE))
private abbrev i_mul2     : instruction := .Make_instruction_M (.MUL (.Regidx 7#5, .Regidx 15#5, .Regidx 5#5,
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i_c_add    : instruction := .Make_instruction_C (.C_ADD (.Regidx 6#5, .Regidx 5#5))
private abbrev i_bltu     : instruction := .Make_instruction_B (.BTYPE (16#13, .Regidx 5#5, .Regidx 6#5, .BLTU))
private abbrev i_divu     : instruction := .Make_instruction_D (.DIV (.Regidx 16#5, .Regidx 6#5, .Regidx 6#5, true))
private abbrev i_sd       : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 13#5, 8))
private abbrev i_li0      : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i_li4      : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))
private abbrev i_jr       : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

private theorem dec_cld_g (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6118#16).run m = .ok i_cld_g m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cld_g
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cld_s (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x619c#16).run m = .ok i_cld_s m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cld_s
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi1000 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x3e800813#32).run m = .ok i_addi1000 m := by
  unfold ext_decode encdec_backwards i_addi1000
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mulhu1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x030732b3#32).run m = .ok i_mulhu1 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x030732b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards i_mulhu1
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mul1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03070333#32).run m = .ok i_mul1 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x03070333#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i_mul1
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_beqz (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00028363#32).run m = .ok i_beqz m := by
  unfold ext_decode encdec_backwards i_beqz
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli_m1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x537d#16).run m = .ok i_cli_m1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cli_m1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_dur (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x07863383#32).run m = .ok i_ld_dur m := by
  unfold ext_decode encdec_backwards i_ld_dur
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mulhu2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0277b2b3#32).run m = .ok i_mulhu2 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x0277b2b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards i_mulhu2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bnez (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00029d63#32).run m = .ok i_bnez m := by
  unfold ext_decode encdec_backwards i_bnez
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mul2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x027782b3#32).run m = .ok i_mul2 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x027782b3#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i_mul2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

private theorem dec_c_add (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x9316#16).run m = .ok i_c_add m := by
  unfold ext_decode_compressed i_c_add
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00536863#32).run m = .ok i_bltu m := by
  unfold ext_decode encdec_backwards i_bltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_divu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03035333#32).run m = .ok i_divu m := by
  unfold ext_decode encdec_backwards i_divu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_extM_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0066b023#32).run m = .ok i_sd m := by
  unfold ext_decode encdec_backwards i_sd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_li0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i_li0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_li0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_li4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok i_li4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_li4
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_jr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i_jr m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_jr
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ## Pure CPU Step Semantics & `SailWalk` -/

private def instRet (i : instruction) : Bool :=
  match i with
  | .Make_instruction_C (.C_JR (.Regidx r)) => r == 1#5
  | _ => false

private def dataAccessesAt (s : CPU) (i : instruction) : List DataAccess :=
  match i with
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 6#3)) =>
      [⟨false, s.reg 10#5, 8⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 7#3)) =>
      [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_L (.LOAD (120#12, .Regidx 12#5, .Regidx 7#5, false, 8)) =>
      [⟨false, s.reg 12#5 + 120#64, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 13#5, 8)) =>
      [⟨true, s.reg 13#5, 8⟩]
  | _ => []

private def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 10#5))
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_I (.ITYPE (1000#12, .Regidx 0#5, .Regidx 16#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 16#5 1000#64
  | .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 14#5, .Regidx 5#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) =>
      cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 (((s.reg 14#5).toNat * (s.reg 16#5).toNat) / 2 ^ 64))
  | .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 14#5, .Regidx 6#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) 6#5 (BitVec.ofNat 64 (((s.reg 14#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64))
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 0#5, .Regidx 5#5, .BEQ)) =>
      if s.reg 5#5 = 0#64 then { s with pc := s.pc + 6#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_LI (63#6, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 6#5 (BitVec.ofNat 64 (2 ^ 64 - 1))
  | .Make_instruction_L (.LOAD (120#12, .Regidx 12#5, .Regidx 7#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 7#5 (read64Mem s.mem (s.reg 12#5 + 120#64))
  | .Make_instruction_M (.MUL (.Regidx 7#5, .Regidx 15#5, .Regidx 5#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) =>
      cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 (((s.reg 15#5).toNat * (s.reg 7#5).toNat) / 2 ^ 64))
  | .Make_instruction_B (.BTYPE (26#13, .Regidx 0#5, .Regidx 5#5, .BNE)) =>
      if s.reg 5#5 ≠ 0#64 then { s with pc := s.pc + 26#64 } else cpuAdvance s 4
  | .Make_instruction_M (.MUL (.Regidx 7#5, .Regidx 15#5, .Regidx 5#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 (((s.reg 15#5).toNat * (s.reg 7#5).toNat) % 2 ^ 64))
  | .Make_instruction_C (.C_ADD (.Regidx 6#5, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 + s.reg 5#5)
  | .Make_instruction_B (.BTYPE (16#13, .Regidx 5#5, .Regidx 6#5, .BLTU)) =>
      if (s.reg 6#5).toNat < (s.reg 5#5).toNat then { s with pc := s.pc + 16#64 } else cpuAdvance s 4
  | .Make_instruction_D (.DIV (.Regidx 16#5, .Regidx 6#5, .Regidx 6#5, true)) =>
      cpuPut (cpuAdvance s 4) 6#5 (BitVec.ofNat 64 ((s.reg 6#5).toNat / (s.reg 16#5).toNat))
  | .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 13#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13#5) (s.reg 6#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_LI (4#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 4#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_cld_g (s : CPU) :
    cpuStep s i_cld_g = cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 10#5)) := rfl
private theorem cpuStep_cld_s (s : CPU) :
    cpuStep s i_cld_s = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_addi1000 (s : CPU) :
    cpuStep s i_addi1000 = cpuPut (cpuAdvance s 4) 16#5 1000#64 := rfl
private theorem cpuStep_mulhu1 (s : CPU) :
    cpuStep s i_mulhu1 =
      cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 (((s.reg 14#5).toNat * (s.reg 16#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_mul1 (s : CPU) :
    cpuStep s i_mul1 =
      cpuPut (cpuAdvance s 4) 6#5 (BitVec.ofNat 64 (((s.reg 14#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_beqz (s : CPU) :
    cpuStep s i_beqz = if s.reg 5#5 = 0#64 then { s with pc := s.pc + 6#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_cli_m1 (s : CPU) :
    cpuStep s i_cli_m1 = cpuPut (cpuAdvance s 2) 6#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := rfl
private theorem cpuStep_ld_dur (s : CPU) :
    cpuStep s i_ld_dur = cpuPut (cpuAdvance s 4) 7#5 (read64Mem s.mem (s.reg 12#5 + 120#64)) := rfl
private theorem cpuStep_mulhu2 (s : CPU) :
    cpuStep s i_mulhu2 =
      cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 (((s.reg 15#5).toNat * (s.reg 7#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_bnez (s : CPU) :
    cpuStep s i_bnez = if s.reg 5#5 ≠ 0#64 then { s with pc := s.pc + 26#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_mul2 (s : CPU) :
    cpuStep s i_mul2 =
      cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 (((s.reg 15#5).toNat * (s.reg 7#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_c_add (s : CPU) :
    cpuStep s i_c_add = cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 + s.reg 5#5) := rfl
private theorem cpuStep_bltu (s : CPU) :
    cpuStep s i_bltu =
      if (s.reg 6#5).toNat < (s.reg 5#5).toNat then { s with pc := s.pc + 16#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_divu (s : CPU) :
    cpuStep s i_divu =
      cpuPut (cpuAdvance s 4) 6#5 (BitVec.ofNat 64 ((s.reg 6#5).toNat / (s.reg 16#5).toNat)) := rfl
private theorem cpuStep_sd (s : CPU) :
    cpuStep s i_sd = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13#5) (s.reg 6#5) } := rfl
private theorem cpuStep_li0 (s : CPU) :
    cpuStep s i_li0 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_li4 (s : CPU) :
    cpuStep s i_li4 = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_jr (s : CPU) :
    cpuStep s i_jr = { s with pc := s.reg 1#5 } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def fixEnv (e : Env) : Prop :=
  e.textBytes = 60 ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base 60 ∧ e.base.toNat % 4 = 0 ∧
    ∀ i < 60, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) ∧
  e.imageRead = (∀ p, Within e.base.toNat 60 p → e.canRead p 1 = true) ∧
  (∀ p, e.canRead p 1 = true → RAMWindow p 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Arithmetic & Fetch Helpers -/

private theorem mult_unsigned_high (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned x y .High =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only [Sail.BitVec.toNatInt]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    have : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp129 : x.toNat * y.toNat < 2 ^ 129 := by omega
  apply BitVec.eq_of_toNat_eq
  have hcast : Int.ofNat x.toNat * Int.ofNat y.toNat = ((x.toNat * y.toNat : Nat) : Int) := by
    simp [Int.ofNat_eq_natCast, Int.natCast_mul]
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((2 * ((64 : Nat) : Int) - 1).toNat - 64 + 1) = 64 := rfl
  rw [hcast, hn1, hn2, hn3, BitVec.ofInt_natCast]
  have h129 : (BitVec.ofNat 129 (x.toNat * y.toNat)).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp129]
  have h128 : (BitVec.extractLsb' 0 128 (BitVec.ofNat 129 (x.toNat * y.toNat))).toNat = x.toNat * y.toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, h129, Nat.mod_eq_of_lt hp]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, h128, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  have hq : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq]

private theorem toInt_emod_64 (x : BitVec 64) :
    x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · simp

private theorem mult_signed_low (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low =
      BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((((64 : Nat) : Int) - 1).toNat - 0 + 1) = 64 := rfl
  rw [hn1, hn2, hn3]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hnonneg : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) := Int.emod_nonneg _ (by decide)
  have hz : (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.emod_emod_of_dvd _ (by decide : (2 ^ 64 : Int) ∣ 2 ^ 129),
      Int.mul_emod, toInt_emod_64 x, toInt_emod_64 y, ← Int.mul_emod, ← Int.natCast_mul]
  have hlhs : (((x.toInt * y.toInt % (2 ^ 129 : Int)).toNat % 2 ^ 64 : Nat) : Int) =
      (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]; rfl
  have hrhs : (((x.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))

private theorem high_zero_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 ((x * y) / 2 ^ 64) = 0#64 ↔ x * y < 2 ^ 64 := by
  have hp : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hq : (x * y) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  constructor
  · intro h
    have h0 : (x * y) / 2 ^ 64 = 0 := by
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] using congrArg BitVec.toNat h
    exact (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 64)).mp h0
  · intro hlt
    rw [Nat.div_eq_of_lt hlt]

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hrs2 : s.reg rs2 ≠ 0#64) :
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat))) := by
  have hnz : (s.reg rs2).toNat ≠ 0 := by
    intro hz; apply hrs2; exact BitVec.eq_of_toNat_eq (by simpa using hz)
  have hne0 : (Sail.BitVec.toNatInt (s.reg rs2) == (0 : Int)) = false := by
    simp [Sail.BitVec.toNatInt, BEq.beq, hnz]
  have htb : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    simp only [Sail.BitVec.toNatInt]
    have ht : (Int.ofNat (s.reg rs1).toNat).tdiv (Int.ofNat (s.reg rs2).toNat) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) := rfl
    rw [ht]
    apply BitVec.eq_of_toNat_eq
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb'_toNat,
      BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hq : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ (0 + 64 + 1) := by
      have := Nat.div_le_self (s.reg rs1).toNat (s.reg rs2).toNat
      have := (s.reg rs1).isLt
      omega
    have hcast : (Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) : Int) % ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hq)
    rw [hcast]
    rfl
  simp only [executeSupported, executeScalar, Option.getD_some, execute_DIV,
    run_bind, run_readGpr m s hagree, ↓reduceIte, hne0, Bool.false_eq_true,
    Functions.not, Bool.not_true, Bool.false_and, htb, run_writeGpr, RETIRE_SUCCESS, run_pure]

private theorem cpuPut_reg_self (s : CPU) (d : Reg) (v : Addr) (hd : d ≠ 0#5) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]; simp [hd]

private theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (v : Addr) (hrd : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; rfl
  · simp [hr0, hrd]

private theorem img_read2 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < 60, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 2 ≤ 60) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf off := by
  simp only [readValue, readValue.eq_1, lHalf]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h1, himg (off + 1) (by omega), himg off (by omega)]

private theorem img_read4 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < 60, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 4 ≤ 60) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord off := by
  simp only [readValue, lWord]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h2 : base + BitVec.ofNat 64 off + 1#64 + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [h1, BitVec.add_assoc, show BitVec.ofNat 64 (off + 1) + 1#64 = BitVec.ofNat 64 (off + 2) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h3 : base + BitVec.ofNat 64 off + 1#64 + 1#64 + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [h2, BitVec.add_assoc, show BitVec.ofNat 64 (off + 2) + 1#64 = BitVec.ofNat 64 (off + 3) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h3, h2, h1, himg (off + 3) (by omega), himg (off + 2) (by omega),
    himg (off + 1) (by omega), himg off (by omega)]

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ k : Nat, (∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a k = true := by
  intro k h
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa [BitVec.add_zero] using h 0 (by omega), ih (a := a + 1#64) fun j hj => ?_⟩
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact h (j + 1) (by omega)

private theorem fetch_map_60 {canRead : Addr → Nat → Bool}
    (base : Addr) (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hwin : RAMWindow base 60) (off k : Nat) (hk : off + k ≤ 60) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply himgRead
  unfold Within
  have hno := hwin.noWrap
  have hnat : (base + BitVec.ofNat 64 (off + j)).toNat = base.toNat + (off + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
  rw [hnat]; omega

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 60)
    (off : Nat) (hoff : off < 60) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

private theorem pc_add_off {base : Addr} (_hwin : RAMWindow base 60)
    {off k : Nat} (_hk : off + k ≤ 60) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem pc_aligned4_imp {base : Addr} (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 60)
    {off : Nat} (hoff : off < 60) (hal : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true) :
    off % 4 = 0 := by
  have hm4 : (base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    have hmod : ((base + BitVec.ofNat 64 off).toNat : Int).tmod 4 = 0 := by
      simpa [is_aligned_vaddr, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast] using hal
    rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _),
      show (4 : Int) = ((4 : Nat) : Int) from rfl, ← Int.natCast_emod] at hmod
    exact Int.ofNat.inj hmod
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
  omega

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
    (hfit : a.toNat + 8 ≤ 2 ^ 64)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hc : ∀ j < 8, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow a 8 := by
  have w0 := hrw (a + 0#64) (hc 0 (by omega))
  have w7 := hrw (a + 7#64) (hc 7 (by omega))
  rw [BitVec.add_zero] at w0
  have h7 : (a + 7#64).toNat = a.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at w0 w7 ⊢
  rw [h7] at w7
  omega

private theorem within_of_add {base j : Nat} (hfit : Fits base 8) (hj : j < 8) :
    Within base 8 (addr base + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [addr_add_nat base j (by omega)]
  unfold Within Lantern.Reference.addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem lp64dPreserved_ne_5 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 5#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_6 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 6#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_7 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 7#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_10 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 10#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_14 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 14#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_15 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 15#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_16 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 16#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-! ## Opaque Per-Instruction Step Lemmas -/

private theorem step_cld {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 60) (heven : off % 2 = 0)
    (hw : BitVec 16) (hh : lHalf off = hw) (hrvc : isRVC hw = true)
    (rs1c rdc : BitVec 3) (rs1 rd : Reg)
    (hrs1 : creg2reg_idx (.Cregidx rs1c) = .Regidx rs1) (hrd : creg2reg_idx (.Cregidx rdc) = .Regidx rd)
    (inst : instruction) (hinst : inst = .Make_instruction_C (.C_LD (0#5, .Cregidx rs1c, .Cregidx rdc)))
    (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (fld : Nat) (hfld_fit : Fits fld 8) (hfld_al : fld % 8 = 0) (hfld_eq : s.reg rs1 = addr fld)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hperm : ∀ j < 8, canRead (addr fld + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (addr fld))) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff4
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin off 4 hoff4
  have hread2 : readValue s.mem s.pc 2 = hw := by rw [hpc, img_read2 himg off (by omega), hh]
  have hfld_lt : fld < 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have hfld_add8 : fld + 8 ≤ 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have had_lt : (addr fld).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_add8
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hwin_fld : RAMWindow (s.reg rs1 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hfld_eq, h0, BitVec.add_zero]; exact ramWindow8_of had_lt hrw hperm
  have hal_fld : (s.reg rs1 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hfld_eq, h0, BitVec.add_zero, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_al
  have hspan_fld : canReadSpan canRead (s.reg rs1 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hfld_eq, h0, BitVec.add_zero]; exact canReadSpan_of 8 hperm
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx rs1, .Regidx rd, false, 8))
  have hret := retire_gpr_expanded m s hagree hboard 2 inst exp rd (read64Mem s.mem (addr fld))
    (by
      rw [hinst]
      simp [executeSupported, executeScalar, exp, hrs1, hrd, zero_extend, Sail.BitVec.zeroExtend])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
      have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 2).pc) s rs1 rd 0#12
        hbd hrg hrm hwin_fld hal_fld hspan_fld
      simpa [exp, hfld_eq, h0, BitVec.add_zero] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc inst hdec hm', hb', hag'⟩

private theorem step_addi1000 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some i_addi1000) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_addi1000) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 4 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 4) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 4 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 4 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_60 base himgRead hwin 6 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x3e800813#32 := by rw [hpc, img_read4 himg 4 (by decide), lw_04]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 4 (by decide), not_rvc_04]
  have hdec := dec_addi1000 m hboard
  have hret := retire_gpr m s hagree hboard 4 i_addi1000 16#5 1000#64 (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s hrg 1000#12 0#5 16#5 .ADDI
    have h0 : s.reg 0#5 = 0#64 := rfl
    have h1000 : (1000#12 : BitVec 12).signExtend 64 = 1000#64 := by decide
    simpa [i_addi1000, h0, h1000] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x3e800813#32 hread4 hnotrvc i_addi1000 hdec hm', hb', ?_⟩
  rw [cpuStep_addi1000]; exact hag'

private theorem step_mulhu1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m', stepScalar.run m = .ok (some i_mulhu1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_mulhu1) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 8 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 8) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 8 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 8 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_60 base himgRead hwin 10 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x030732b3#32 := by rw [hpc, img_read4 himg 8 (by decide), lw_08]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 8 (by decide), not_rvc_08]
  have hdec := dec_mulhu1 m hboard
  have hret := retire_gpr m s hagree hboard 4 i_mulhu1 5#5
    (BitVec.ofNat 64 (((s.reg 14#5).toNat * (s.reg 16#5).toNat) / 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 16#5 14#5 5#5
        { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
      simpa [i_mulhu1, mult_unsigned_high] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x030732b3#32 hread4 hnotrvc i_mulhu1 hdec hm', hb', ?_⟩
  rw [cpuStep_mulhu1]; exact hag'

private theorem step_mul1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 12) :
    ∃ m', stepScalar.run m = .ok (some i_mul1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_mul1) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 12 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 12) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 12 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 12 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_60 base himgRead hwin 14 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x03070333#32 := by rw [hpc, img_read4 himg 12 (by decide), lw_0c]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 12 (by decide), not_rvc_0c]
  have hdec := dec_mul1 m hboard
  have hret := retire_gpr m s hagree hboard 4 i_mul1 6#5
    (BitVec.ofNat 64 (((s.reg 14#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 16#5 14#5 6#5
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
      simpa [i_mul1, mult_signed_low] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x03070333#32 hread4 hnotrvc i_mul1 hdec hm', hb', ?_⟩
  rw [cpuStep_mul1]; exact hag'

private theorem step_beqz {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 16) :
    ∃ m', stepScalar.run m = .ok (some i_beqz) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_beqz) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 16 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 16) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 16 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 16 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_60 base himgRead hwin 18 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00028363#32 := by rw [hpc, img_read4 himg 16 (by decide), lw_10]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 16 (by decide), not_rvc_10]
  have hdec := dec_beqz m hboard
  have himm : ((6#13 : BitVec 13).signExtend 64) = 6#64 := by decide
  have himm2 : ((6#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m s hagree hboard 4 i_beqz (decide (s.reg 5#5 = s.reg 0#5)) (s.pc + 6#64) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 5#5 0#5 6#13 himm2 hpc_m2
    simpa [i_beqz, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00028363#32 hread4 hnotrvc i_beqz hdec hm', hb', ?_⟩
  rw [cpuStep_beqz]
  have h0 : s.reg 0#5 = 0#64 := rfl
  rw [h0] at hag'
  by_cases hc : s.reg 5#5 = 0#64
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [eq_true hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [eq_false hc, ↓reduceIte]; exact hag'

private theorem step_cli_m1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 20) :
    ∃ m', stepScalar.run m = .ok (some i_cli_m1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_cli_m1) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 20 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 20) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 20) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 20 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 20 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x537d#16 := by rw [hpc, img_read2 himg 20 (by decide), lh_14]
  have hdec := dec_cli_m1 m hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((63#6 : BitVec 6).signExtend 12, zreg, .Regidx 6#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i_cli_m1 exp 6#5 (BitVec.ofNat 64 (2 ^ 64 - 1))
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        ((63#6 : BitVec 6).signExtend 12) 0#5 6#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, show ((63#6 : BitVec 6).signExtend 12).signExtend 64 = BitVec.ofNat 64 (2 ^ 64 - 1) from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x537d#16 hread2 rvc_14 i_cli_m1 hdec hm', hb', ?_⟩
  rw [cpuStep_cli_m1]; exact hag'

private theorem step_ld_dur {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (fld : Nat) (hfld_fit : Fits fld 8) (hfld_al : fld % 8 = 0)
    (hstore_eq : s.reg 12#5 + (120#12 : BitVec 12).signExtend 64 = addr fld)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 22)
    (hperm : ∀ j < 8, canRead (addr fld + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some i_ld_dur) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_ld_dur) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 22 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 22) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 22 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 22 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_60 base himgRead hwin 24 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x07863383#32 := by rw [hpc, img_read4 himg 22 (by decide), lw_16]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 22 (by decide), not_rvc_16]
  have hdec := dec_ld_dur m hboard
  have hfld_lt : fld < 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have hfld_add8 : fld + 8 ≤ 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have had_lt : (addr fld).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_add8
  have hwin_fld : RAMWindow (s.reg 12#5 + (120#12 : BitVec 12).signExtend 64) 8 := by
    rw [hstore_eq]; exact ramWindow8_of had_lt hrw hperm
  have hal_fld : (s.reg 12#5 + (120#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hstore_eq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_al
  have hspan_fld : canReadSpan canRead (s.reg 12#5 + (120#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hstore_eq]; exact canReadSpan_of 8 hperm
  have hret := retire_gpr m s hagree hboard 4 i_ld_dur 7#5 (read64Mem s.mem (addr fld)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s 12#5 7#5 120#12
      hbd hrg hrm hwin_fld hal_fld hspan_fld
    rw [hstore_eq] at hexec
    simpa [i_ld_dur] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x07863383#32 hread4 hnotrvc i_ld_dur hdec hm', hb', ?_⟩
  rw [cpuStep_ld_dur]
  have h120 : (120#12 : BitVec 12).signExtend 64 = 120#64 := by decide
  rw [← h120, hstore_eq]; exact hag'

private theorem step_mulhu2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 26) :
    ∃ m', stepScalar.run m = .ok (some i_mulhu2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_mulhu2) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 26 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 26) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 26 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 26 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_60 base himgRead hwin 28 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x0277b2b3#32 := by rw [hpc, img_read4 himg 26 (by decide), lw_1a]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 26 (by decide), not_rvc_1a]
  have hdec := dec_mulhu2 m hboard
  have hret := retire_gpr m s hagree hboard 4 i_mulhu2 5#5
    (BitVec.ofNat 64 (((s.reg 15#5).toNat * (s.reg 7#5).toNat) / 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 7#5 15#5 5#5
        { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
      simpa [i_mulhu2, mult_unsigned_high] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x0277b2b3#32 hread4 hnotrvc i_mulhu2 hdec hm', hb', ?_⟩
  rw [cpuStep_mulhu2]; exact hag'

private theorem step_bnez {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 30) :
    ∃ m', stepScalar.run m = .ok (some i_bnez) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_bnez) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 30 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 30) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 30 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 30 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_60 base himgRead hwin 32 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00029d63#32 := by rw [hpc, img_read4 himg 30 (by decide), lw_1e]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 30 (by decide), not_rvc_1e]
  have hdec := dec_bnez m hboard
  have himm : ((26#13 : BitVec 13).signExtend 64) = 26#64 := by decide
  have himm2 : ((26#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m s hagree hboard 4 i_bnez (decide (s.reg 5#5 ≠ s.reg 0#5)) (s.pc + 26#64) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 5#5 0#5 26#13 himm2 hpc_m2
    simpa [i_bnez, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00029d63#32 hread4 hnotrvc i_bnez hdec hm', hb', ?_⟩
  rw [cpuStep_bnez]
  have h0 : s.reg 0#5 = 0#64 := rfl
  rw [h0] at hag'
  by_cases hc : s.reg 5#5 ≠ 0#64
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [eq_true hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [eq_false hc, ↓reduceIte]; exact hag'

private theorem step_mul2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 34) :
    ∃ m', stepScalar.run m = .ok (some i_mul2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_mul2) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 34 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 34) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 34 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 34 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_60 base himgRead hwin 36 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x027782b3#32 := by rw [hpc, img_read4 himg 34 (by decide), lw_22]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 34 (by decide), not_rvc_22]
  have hdec := dec_mul2 m hboard
  have hret := retire_gpr m s hagree hboard 4 i_mul2 5#5
    (BitVec.ofNat 64 (((s.reg 15#5).toNat * (s.reg 7#5).toNat) % 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 7#5 15#5 5#5
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
      simpa [i_mul2, mult_signed_low] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x027782b3#32 hread4 hnotrvc i_mul2 hdec hm', hb', ?_⟩
  rw [cpuStep_mul2]; exact hag'

private theorem step_c_add {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 38) :
    ∃ m', stepScalar.run m = .ok (some i_c_add) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_c_add) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 38 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 38) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 38) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 38 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 38 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x9316#16 := by rw [hpc, img_read2 himg 38 (by decide), lh_26]
  have hdec := dec_c_add m hboard
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 6#5, .Regidx 6#5, .ADD))
  have hret := retire_gpr_expanded m s hagree hboard 2 i_c_add exp 6#5 (s.reg 6#5 + s.reg 5#5) rfl (by
    have hrg := hagree.regs.next (cpuAdvance s 2).pc
    have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 5#5 6#5 6#5 .ADD
    simpa [exp] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x9316#16 hread2 rvc_26 i_c_add hdec hm', hb', ?_⟩
  rw [cpuStep_c_add]; exact hag'

private theorem step_bltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 40) :
    ∃ m', stepScalar.run m = .ok (some i_bltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_bltu) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 40 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 40) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 40 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 40 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_60 base himgRead hwin 42 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00536863#32 := by rw [hpc, img_read4 himg 40 (by decide), lw_28]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 40 (by decide), not_rvc_28]
  have hdec := dec_bltu m hboard
  have h16 : (16#13 : BitVec 13).signExtend 64 = 16#64 := by decide
  have hret := retire_branch m s hagree hboard 4 i_bltu (decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat))
    (s.pc + 16#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd.bare 16#13 5#5 6#5 (by
        rw [hpc, h16, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact pc_access_even base 60 56 hba hwin.noWrap (by decide) (by decide))
      simpa [i_bltu, h16] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00536863#32 hread4 hnotrvc i_bltu hdec hm', hb', ?_⟩
  rw [cpuStep_bltu]
  by_cases hc : (s.reg 6#5).toNat < (s.reg 5#5).toNat
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [eq_true hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [eq_false hc, ↓reduceIte]; exact hag'

private theorem step_divu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hrs2 : s.reg 16#5 ≠ 0#64)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 44) :
    ∃ m', stepScalar.run m = .ok (some i_divu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_divu) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 44 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 44) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 44 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 44 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_60 base himgRead hwin 46 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x03035333#32 := by rw [hpc, img_read4 himg 44 (by decide), lw_2c]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 44 (by decide), not_rvc_2c]
  have hdec := dec_divu m hboard
  have hret := retire_gpr m s hagree hboard 4 i_divu 6#5
    (BitVec.ofNat 64 ((s.reg 6#5).toNat / (s.reg 16#5).toNat)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      exact exec_DIVU (setNextPC m (cpuAdvance s 4).pc) s hrg 16#5 6#5 6#5 hrs2)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x03035333#32 hread4 hnotrvc i_divu hdec hm', hb', ?_⟩
  rw [cpuStep_divu]; exact hag'

private theorem step_sd {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (outAddr : Nat) (hout_fit : Fits outAddr 8) (hout_al : outAddr % 8 = 0)
    (hout_eq : s.reg 13#5 = addr outAddr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 48)
    (hperm : ∀ j < 8, canRead (addr outAddr + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some i_sd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_sd) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 48 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 48) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 48 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 48 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_60 base himgRead hwin 50 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x0066b023#32 := by rw [hpc, img_read4 himg 48 (by decide), lw_30]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 48 (by decide), not_rvc_30]
  have hdec := dec_sd m hboard
  have hout_lt : outAddr < 2 ^ 64 := by unfold Fits at hout_fit; omega
  have hout_add8 : outAddr + 8 ≤ 2 ^ 64 := by unfold Fits at hout_fit; omega
  have had_lt : (addr outAddr).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout_lt]; exact hout_add8
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hwin_o : RAMWindow (s.reg 13#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hout_eq, h0, BitVec.add_zero]; exact ramWindow8_of had_lt hrw hperm
  have hal_o : (s.reg 13#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hout_eq, h0, BitVec.add_zero, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout_lt]; exact hout_al
  obtain ⟨m', hm', hb', hag'⟩ := retire_store_8 m s hagree hboard 6#5 13#5 0#12 hwin_o hal_o
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x0066b023#32 hread4 hnotrvc i_sd hdec hm', hb', ?_⟩
  rw [cpuStep_sd]
  unfold cpuAdvance store64Mem
  simpa [h0, BitVec.add_zero] using hag'

private theorem step_li0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 52) :
    ∃ m', stepScalar.run m = .ok (some i_li0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_li0) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 52 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 52) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 52) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 52 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 52 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by rw [hpc, img_read2 himg 52 (by decide), lh_34]
  have hdec := dec_li0 m hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i_li0 exp 10#5 0#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        ((0#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, show ((0#6 : BitVec 6).signExtend 12).signExtend 64 = 0#64 from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 rvc_34 i_li0 hdec hm', hb', ?_⟩
  rw [cpuStep_li0]; exact hag'

private theorem step_li4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 56) :
    ∃ m', stepScalar.run m = .ok (some i_li4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_li4) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 56 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 56) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 56) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 56 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin 56 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4511#16 := by rw [hpc, img_read2 himg 56 (by decide), lh_38]
  have hdec := dec_li4 m hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((4#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i_li4 exp 10#5 4#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        ((4#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, show ((4#6 : BitVec 6).signExtend 12).signExtend 64 = 4#64 from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x4511#16 hread2 rvc_38 i_li4 hdec hm', hb', ?_⟩
  rw [cpuStep_li4]; exact hag'

private theorem step_jr_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off < 60) (hoff2 : off + 2 ≤ 60) (hm4 : off % 4 = 2)
    (hh : lHalf off = 0x8082#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 60) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 60 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i_jr) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_jr) := by
  have heven : off % 2 = 0 := by omega
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off hoff heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := off) (size := 2) hoff2
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    by_cases hal : is_aligned_vaddr (.Virtaddr s.pc) 4 = true
    · rw [hpc] at hal
      have := pc_aligned4_imp hba hwin (off := off) hoff hal
      omega
    · exact Bool.eq_false_iff.mpr hal
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    rw [hnot4] at h; cases h
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_60 base himgRead hwin off 2 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    rw [hnot4] at h; cases h
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by rw [hpc, img_read2 himg off hoff2, hh]
  have hdec := dec_jr m hboard
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hz : zreg = .Regidx 0#5 := rfl
  have hret := retire_jump_expanded m s hagree hboard 2 i_jr exp (s.reg 1#5)
    (by simp [executeSupported, executeScalar, exp, zeros])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5
        (cpuAdvance s 2).pc (lookup_setNextPC m _) hra
      simpa [exp, hz] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 rvc_3a i_jr hdec hm', hb', ?_⟩
  rw [cpuStep_jr]; exact hag'

/-! ## Execution & Guarantees Proof -/

private inductive Path where
  | ok
  | ovMul
  | ovAdd
  deriving DecidableEq

private def pathOf (m : Lantern.Reference.Memory) (a : Args) : Path :=
  if slotVal m a * slotDurationMs m a < 2 ^ 64 then
    if genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64 then
      .ok
    else
      .ovAdd
  else
    .ovMul

private def expectedAccesses (a : Args) (path : Path) : List DataAccess :=
  [⟨false, addr a.genesisTime, 8⟩, ⟨false, addr a.slot, 8⟩,
   ⟨false, addr (a.config + CONFIG_SLOT_DURATION_MS), 8⟩] ++
  (if path = .ok then [⟨true, addr a.out, 8⟩] else [])

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  (if 2 ^ 64 ≤ genesisTimeVal m a * 1000 then 7 else 6) +
  match pathOf m a with
  | .ok => 10
  | .ovAdd => 8
  | .ovMul => 5

private theorem prefix_exec
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hwin : RAMWindow e.base 60) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < 60, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within e.base.toNat 60 q → e.canRead q 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1) (heoff : e.entryOffset = 0)
    (hboard : ScalarBoard e.sail) (hview : StateAgrees e.canRead e.sail e.cpu) :
    ∃ (m6 : SailMachine) (s6 : CPU) (evs : List Event),
      s6.pc = e.base + BitVec.ofNat 64 22 ∧
      s6.mem = e.cpu.mem ∧
      s6.reg 15#5 = BitVec.ofNat 64 (slotVal m a) ∧
      s6.reg 16#5 = 1000#64 ∧
      s6.reg 6#5 = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) ∧
      s6.reg 12#5 = addr a.config ∧
      s6.reg 13#5 = addr a.out ∧
      s6.reg 1#5 = e.cpu.reg 1#5 ∧
      s6.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) ∧
      evs.flatMap Event.accesses = [⟨false, addr a.genesisTime, 8⟩, ⟨false, addr a.slot, 8⟩] ∧
      evs.length = (if 2 ^ 64 ≤ genesisTimeVal m a * 1000 then 7 else 6) ∧
      ScalarBoard m6 ∧ StateAgrees e.canRead m6 s6 ∧
      (∀ mf sf tail, SailWalk e.canRead m6 s6 mf sf tail →
        SailWalk e.canRead e.sail e.cpu mf sf (evs ++ tail)) := by
  have hg_fit := hent.2.1
  have hg_al := hent.1
  have hs_fit := hent.2.2.2.1
  have hs_al := hent.2.2.1
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, heoff]
  have hx10 : e.cpu.reg 10#5 = addr a.genesisTime := hadm.argRegs 0 (by simp [argsList])
  have hx11 : e.cpu.reg 11#5 = addr a.slot := hadm.argRegs 1 (by simp [argsList])
  have hx12 : e.cpu.reg 12#5 = addr a.config := hadm.argRegs 2 (by simp [argsList])
  have hx13 : e.cpu.reg 13#5 = addr a.out := hadm.argRegs 3 (by simp [argsList])
  have hperm_g : ∀ j < 8, e.canRead (addr a.genesisTime + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inl (within_of_add hg_fit hj))
  have hperm_s : ∀ j < 8, e.canRead (addr a.slot + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inr (Or.inl (within_of_add hs_fit hj)))
  -- 0x00: c.ld a4, 0(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_cld e.sail e.cpu e.base 0 (by decide) (by decide)
    0x6118#16 lh_00 rvc_00 2#3 6#3 10#5 14#5 rfl rfl i_cld_g rfl (dec_cld_g e.sail hboard)
    a.genesisTime hg_fit hg_al hx10 hview hboard hwin hba himg himgRead hrw hpc0 hperm_g
  obtain ⟨s1, hs1_def⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i_cld_g := ⟨_, rfl⟩
  have hs1_eq : s1 = cpuPut (cpuAdvance e.cpu 2) 14#5 (read64Mem e.cpu.mem (addr a.genesisTime)) := by
    rw [hs1_def, cpuStep_cld_g, hx10]
  have hag1' : StateAgrees e.canRead m1 s1 := hs1_eq ▸ hag1
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_eq, cpuPut_pc, cpuAdvance_pc, hpc0]; exact pc_add_off hwin (by decide)
  have hm1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq]; rfl
  have hs1_x14 : s1.reg 14#5 = BitVec.ofNat 64 (genesisTimeVal m a) := by
    rw [hs1_eq, cpuPut_reg_self _ _ _ (by decide), show e.cpu.mem = m from funext hadm.memory]
    exact read64Mem_eq_ofNat_u64At m a.genesisTime hg_fit
  have hs1_x11 : s1.reg 11#5 = addr a.slot := by
    rw [hs1_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hx11]
  have hs1_x12 : s1.reg 12#5 = addr a.config := by
    rw [hs1_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hx12]
  have hs1_x13 : s1.reg 13#5 = addr a.out := by
    rw [hs1_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hx13]
  have hs1_x1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]
  have hs1_x2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun r hr => by rw [hs1_eq, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_14 hr), cpuAdvance_reg]
  have hs1_img : ∀ i < 60, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi; rw [hm1_mem]; exact himg i hi
  -- 0x02: c.ld a5, 0(a1)
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_cld m1 s1 e.base 2 (by decide) (by decide)
    0x619c#16 lh_02 rvc_02 3#3 7#3 11#5 15#5 rfl rfl i_cld_s rfl (dec_cld_s m1 hb1)
    a.slot hs_fit hs_al hs1_x11 hag1' hb1 hwin hba hs1_img himgRead hrw hpc1 hperm_s
  obtain ⟨s2, hs2_def⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i_cld_s := ⟨_, rfl⟩
  have hs2_eq : s2 = cpuPut (cpuAdvance s1 2) 15#5 (read64Mem s1.mem (addr a.slot)) := by
    rw [hs2_def, cpuStep_cld_s, hs1_x11]
  have hag2' : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hag2
  have hpc2 : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_eq, cpuPut_pc, cpuAdvance_pc, hpc1]; exact pc_add_off hwin (by decide)
  have hm2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuPut_mem, cpuAdvance_mem, hm1_mem]
  have hs2_x15 : s2.reg 15#5 = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs2_eq, cpuPut_reg_self _ _ _ (by decide), hm1_mem, show e.cpu.mem = m from funext hadm.memory]
    exact read64Mem_eq_ofNat_u64At m a.slot hs_fit
  have hs2_x14 : s2.reg 14#5 = BitVec.ofNat 64 (genesisTimeVal m a) := by
    rw [hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs1_x14]
  have hs2_x12 : s2.reg 12#5 = addr a.config := by
    rw [hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs1_x12]
  have hs2_x13 : s2.reg 13#5 = addr a.out := by
    rw [hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs1_x13]
  have hs2_x1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs1_x1]
  have hs2_x2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs1_x2]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun r hr => by rw [hs2_eq, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_15 hr), cpuAdvance_reg]; exact hs1_pres r hr
  have hs2_img : ∀ i < 60, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi; rw [hm2_mem]; exact himg i hi
  -- 0x04: addi a6, zero, 1000
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_addi1000 m2 s2 e.base hag2' hb2 hwin hba hs2_img himgRead hpc2
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i_addi1000 := ⟨_, rfl⟩
  have hag3' : StateAgrees e.canRead m3 s3 := hs3_eq ▸ hag3
  have hpc3 : s3.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs3_eq, cpuStep_addi1000, cpuPut_pc, cpuAdvance_pc, hpc2]; exact pc_add_off hwin (by decide)
  have hm3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_addi1000, cpuPut_mem, cpuAdvance_mem, hm2_mem]
  have hs3_x16 : s3.reg 16#5 = 1000#64 := by
    rw [hs3_eq, cpuStep_addi1000, cpuPut_reg_self _ _ _ (by decide)]
  have hs3_x14 : s3.reg 14#5 = BitVec.ofNat 64 (genesisTimeVal m a) := by
    rw [hs3_eq, cpuStep_addi1000, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_x14]
  have hs3_x15 : s3.reg 15#5 = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs3_eq, cpuStep_addi1000, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_x15]
  have hs3_x12 : s3.reg 12#5 = addr a.config := by
    rw [hs3_eq, cpuStep_addi1000, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_x12]
  have hs3_x13 : s3.reg 13#5 = addr a.out := by
    rw [hs3_eq, cpuStep_addi1000, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_x13]
  have hs3_x1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_eq, cpuStep_addi1000, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_x1]
  have hs3_x2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3_eq, cpuStep_addi1000, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_x2]
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun r hr => by rw [hs3_eq, cpuStep_addi1000, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_16 hr), cpuAdvance_reg]; exact hs2_pres r hr
  have hs3_img : ∀ i < 60, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi; rw [hm3_mem]; exact himg i hi
  -- 0x08: mulhu t0, a4, a6
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_mulhu1 m3 s3 e.base hag3' hb3 hwin hba hs3_img himgRead hpc3
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i_mulhu1 := ⟨_, rfl⟩
  have hag4' : StateAgrees e.canRead m4 s4 := hs4_eq ▸ hag4
  have hpc4 : s4.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs4_eq, cpuStep_mulhu1, cpuPut_pc, cpuAdvance_pc, hpc3]; exact pc_add_off hwin (by decide)
  have hm4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_mulhu1, cpuPut_mem, cpuAdvance_mem, hm3_mem]
  have hg_nat : (BitVec.ofNat 64 (genesisTimeVal m a)).toNat = genesisTimeVal m a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold genesisTimeVal; exact ComputeTimeAtSlot.u64At_lt m a.genesisTime)]
  have h1000 : (1000#64 : Addr).toNat = 1000 := rfl
  have hs4_x5 : s4.reg 5#5 = BitVec.ofNat 64 ((genesisTimeVal m a * 1000) / 2 ^ 64) := by
    rw [hs4_eq, cpuStep_mulhu1, cpuPut_reg_self _ _ _ (by decide), hs3_x14, hs3_x16, hg_nat, h1000]
  have hs4_x14 : s4.reg 14#5 = BitVec.ofNat 64 (genesisTimeVal m a) := by
    rw [hs4_eq, cpuStep_mulhu1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs3_x14]
  have hs4_x15 : s4.reg 15#5 = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs4_eq, cpuStep_mulhu1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs3_x15]
  have hs4_x16 : s4.reg 16#5 = 1000#64 := by
    rw [hs4_eq, cpuStep_mulhu1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs3_x16]
  have hs4_x12 : s4.reg 12#5 = addr a.config := by
    rw [hs4_eq, cpuStep_mulhu1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs3_x12]
  have hs4_x13 : s4.reg 13#5 = addr a.out := by
    rw [hs4_eq, cpuStep_mulhu1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs3_x13]
  have hs4_x1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_eq, cpuStep_mulhu1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs3_x1]
  have hs4_x2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs4_eq, cpuStep_mulhu1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs3_x2]
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun r hr => by rw [hs4_eq, cpuStep_mulhu1, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_5 hr), cpuAdvance_reg]; exact hs3_pres r hr
  have hs4_img : ∀ i < 60, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi; rw [hm4_mem]; exact himg i hi
  -- 0x0c: mul t1, a4, a6
  obtain ⟨m5, hm5, hb5, hag5⟩ := step_mul1 m4 s4 e.base hag4' hb4 hwin hba hs4_img himgRead hpc4
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i_mul1 := ⟨_, rfl⟩
  have hag5' : StateAgrees e.canRead m5 s5 := hs5_eq ▸ hag5
  have hpc5 : s5.pc = e.base + BitVec.ofNat 64 16 := by
    rw [hs5_eq, cpuStep_mul1, cpuPut_pc, cpuAdvance_pc, hpc4]; exact pc_add_off hwin (by decide)
  have hm5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_mul1, cpuPut_mem, cpuAdvance_mem, hm4_mem]
  have hs5_x6 : s5.reg 6#5 = BitVec.ofNat 64 ((genesisTimeVal m a * 1000) % 2 ^ 64) := by
    rw [hs5_eq, cpuStep_mul1, cpuPut_reg_self _ _ _ (by decide), hs4_x14, hs4_x16, hg_nat, h1000]
  have hs5_x5 : s5.reg 5#5 = BitVec.ofNat 64 ((genesisTimeVal m a * 1000) / 2 ^ 64) := by
    rw [hs5_eq, cpuStep_mul1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs4_x5]
  have hs5_x15 : s5.reg 15#5 = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs5_eq, cpuStep_mul1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs4_x15]
  have hs5_x16 : s5.reg 16#5 = 1000#64 := by
    rw [hs5_eq, cpuStep_mul1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs4_x16]
  have hs5_x12 : s5.reg 12#5 = addr a.config := by
    rw [hs5_eq, cpuStep_mul1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs4_x12]
  have hs5_x13 : s5.reg 13#5 = addr a.out := by
    rw [hs5_eq, cpuStep_mul1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs4_x13]
  have hs5_x1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_eq, cpuStep_mul1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs4_x1]
  have hs5_x2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs5_eq, cpuStep_mul1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs4_x2]
  have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun r hr => by rw [hs5_eq, cpuStep_mul1, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_6 hr), cpuAdvance_reg]; exact hs4_pres r hr
  have hs5_img : ∀ i < 60, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi; rw [hm5_mem]; exact himg i hi
  -- 0x10: beqz t0, +6
  obtain ⟨m6, hm6, hb6, hag6⟩ := step_beqz m5 s5 e.base hag5' hb5 hwin hba hs5_img himgRead hpc5
  obtain ⟨s6, hs6_def⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i_beqz := ⟨_, rfl⟩
  have hag6' : StateAgrees e.canRead m6 s6 := hs6_def ▸ hag6
  have hev0 : (⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_cld_g, none⟩ : Event) =
      ⟨e.cpu.pc, e.cpu.reg 2#5, [⟨false, addr a.genesisTime, 8⟩], none⟩ := by
    simp [dataAccessesAt, hx10]
  have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_cld_s, none⟩ : Event) =
      ⟨s1.pc, e.cpu.reg 2#5, [⟨false, addr a.slot, 8⟩], none⟩ := by
    simp [dataAccessesAt, hs1_x11, hs1_x2]
  have hev2 : (⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_addi1000, none⟩ : Event) =
      ⟨s2.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs2_x2]
  have hev3 : (⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_mulhu1, none⟩ : Event) =
      ⟨s3.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs3_x2]
  have hev4 : (⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_mul1, none⟩ : Event) =
      ⟨s4.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs4_x2]
  have hev5 : (⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_beqz, none⟩ : Event) =
      ⟨s5.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs5_x2]
  have hiff := high_zero_iff (genesisTimeVal m a) 1000 (ComputeTimeAtSlot.u64At_lt m a.genesisTime) (by decide)
  by_cases hg : genesisTimeVal m a * 1000 < 2 ^ 64
  · have hsat : ¬(2 ^ 64 ≤ genesisTimeVal m a * 1000) := by omega
    have hx5_0 : s5.reg 5#5 = 0#64 := by rw [hs5_x5]; exact hiff.mpr hg
    have hs6_eq : s6 = { s5 with pc := s5.pc + 6#64 } := by rw [hs6_def, cpuStep_beqz]; simp [hx5_0]
    have hpc6 : s6.pc = e.base + BitVec.ofNat 64 22 := by
      rw [hs6_eq, hpc5]; exact pc_add_off hwin (by decide)
    have hm6_mem : s6.mem = e.cpu.mem := by rw [hs6_eq]; exact hm5_mem
    have hs6_x6 : s6.reg 6#5 = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
      unfold genesisTimeMsVal; rw [ite_eq_left hg, hs6_eq]
      change s5.reg 6#5 = _; rw [hs5_x6, Nat.mod_eq_of_lt hg]
    have hs6_x15 : s6.reg 15#5 = BitVec.ofNat 64 (slotVal m a) := by rw [hs6_eq]; exact hs5_x15
    have hs6_x16 : s6.reg 16#5 = 1000#64 := by rw [hs6_eq]; exact hs5_x16
    have hs6_x12 : s6.reg 12#5 = addr a.config := by rw [hs6_eq]; exact hs5_x12
    have hs6_x13 : s6.reg 13#5 = addr a.out := by rw [hs6_eq]; exact hs5_x13
    have hs6_x1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq]; exact hs5_x1
    have hs6_x2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq]; exact hs5_x2
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      fun r hr => by rw [hs6_eq]; exact hs5_pres r hr
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_cld_g, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_cld_s, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_addi1000, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_mulhu1, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_mul1, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_beqz, none⟩]
    refine ⟨m6, s6, evs, hpc6, hm6_mem, hs6_x15, hs6_x16, hs6_x6, hs6_x12, hs6_x13, hs6_x1, hs6_x2,
      hs6_pres, ?_, ?_, ?_, hb6, hag6', ?_⟩
    · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hs1_x2, hs2_x2, hs3_x2, hs4_x2, hs5_x2]
    · simp [evs, hev0, hev1, hev2, hev3, hev4, hev5]
    · simp [evs, hsat]
    · intro mf sf tail htail
      exact GenericSailWalk.step rfl hm1 hs1_def hag1'
        (GenericSailWalk.step rfl hm2 hs2_def hag2'
          (GenericSailWalk.step rfl hm3 hs3_eq hag3'
            (GenericSailWalk.step rfl hm4 hs4_eq hag4'
              (GenericSailWalk.step rfl hm5 hs5_eq hag5'
                (GenericSailWalk.step rfl hm6 hs6_def hag6' htail)))))
  · have hsat : 2 ^ 64 ≤ genesisTimeVal m a * 1000 := by omega
    have hx5_nz : s5.reg 5#5 ≠ 0#64 := fun h => hg (hiff.mp (by rwa [← hs5_x5]))
    have hs6_eq : s6 = cpuAdvance s5 4 := by rw [hs6_def, cpuStep_beqz]; simp [hx5_nz]
    have hpc6 : s6.pc = e.base + BitVec.ofNat 64 20 := by
      rw [hs6_eq, cpuAdvance_pc, hpc5]; exact pc_add_off hwin (by decide)
    have hm6_mem : s6.mem = e.cpu.mem := by rw [hs6_eq, cpuAdvance_mem, hm5_mem]
    have hs6_img : ∀ i < 60, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      intro i hi; rw [hm6_mem]; exact himg i hi
    have hs6_x2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq, cpuAdvance_reg]; exact hs5_x2
    -- 0x14: c.li t1, -1
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_cli_m1 m6 s6 e.base hag6' hb6 hwin hba hs6_img himgRead hpc6
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i_cli_m1 := ⟨_, rfl⟩
    have hag7' : StateAgrees e.canRead m7 s7 := hs7_eq ▸ hag7
    have hpc7 : s7.pc = e.base + BitVec.ofNat 64 22 := by
      rw [hs7_eq, cpuStep_cli_m1, cpuPut_pc, cpuAdvance_pc, hpc6]; exact pc_add_off hwin (by decide)
    have hm7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, cpuStep_cli_m1, cpuPut_mem, cpuAdvance_mem, hm6_mem]
    have hs7_x6 : s7.reg 6#5 = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
      unfold genesisTimeMsVal; rw [ite_eq_right hg, hs7_eq, cpuStep_cli_m1, cpuPut_reg_self _ _ _ (by decide)]
    have hs7_x15 : s7.reg 15#5 = BitVec.ofNat 64 (slotVal m a) := by
      rw [hs7_eq, cpuStep_cli_m1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs6_eq, cpuAdvance_reg]; exact hs5_x15
    have hs7_x16 : s7.reg 16#5 = 1000#64 := by
      rw [hs7_eq, cpuStep_cli_m1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs6_eq, cpuAdvance_reg]; exact hs5_x16
    have hs7_x12 : s7.reg 12#5 = addr a.config := by
      rw [hs7_eq, cpuStep_cli_m1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs6_eq, cpuAdvance_reg]; exact hs5_x12
    have hs7_x13 : s7.reg 13#5 = addr a.out := by
      rw [hs7_eq, cpuStep_cli_m1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs6_eq, cpuAdvance_reg]; exact hs5_x13
    have hs7_x1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs7_eq, cpuStep_cli_m1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs6_eq, cpuAdvance_reg]; exact hs5_x1
    have hs7_x2 : s7.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs7_eq, cpuStep_cli_m1, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs6_x2]
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      fun r hr => by
        rw [hs7_eq, cpuStep_cli_m1, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_6 hr), cpuAdvance_reg, hs6_eq, cpuAdvance_reg]
        exact hs5_pres r hr
    have hev6 : (⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_cli_m1, none⟩ : Event) =
        ⟨s6.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs6_x2]
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_cld_g, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_cld_s, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_addi1000, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_mulhu1, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_mul1, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_beqz, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_cli_m1, none⟩]
    refine ⟨m7, s7, evs, hpc7, hm7_mem, hs7_x15, hs7_x16, hs7_x6, hs7_x12, hs7_x13, hs7_x1, hs7_x2,
      hs7_pres, ?_, ?_, ?_, hb7, hag7', ?_⟩
    · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hs1_x2, hs2_x2, hs3_x2, hs4_x2, hs5_x2, hs6_x2]
    · simp [evs, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
    · simp [evs, hsat]
    · intro mf sf tail htail
      exact GenericSailWalk.step rfl hm1 hs1_def hag1'
        (GenericSailWalk.step rfl hm2 hs2_def hag2'
          (GenericSailWalk.step rfl hm3 hs3_eq hag3'
            (GenericSailWalk.step rfl hm4 hs4_eq hag4'
              (GenericSailWalk.step rfl hm5 hs5_eq hag5'
                (GenericSailWalk.step rfl hm6 hs6_def hag6'
                  (GenericSailWalk.step rfl hm7 hs7_eq hag7' htail))))))

private theorem tail_exec
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (htext : e.textBytes = 60) (hwin : RAMWindow e.base 60) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < 60, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within e.base.toNat 60 q → e.canRead q 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (m6 : SailMachine) (s6 : CPU) (hb6 : ScalarBoard m6) (hag6 : StateAgrees e.canRead m6 s6)
    (hpc6 : s6.pc = e.base + BitVec.ofNat 64 22) (hmem6 : s6.mem = e.cpu.mem)
    (hx15_6 : s6.reg 15#5 = BitVec.ofNat 64 (slotVal m a))
    (hx16_6 : s6.reg 16#5 = 1000#64)
    (hx6_6 : s6.reg 6#5 = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)))
    (hx12_6 : s6.reg 12#5 = addr a.config)
    (hx13_6 : s6.reg 13#5 = addr a.out)
    (hra6 : s6.reg 1#5 = e.cpu.reg 1#5)
    (hsp6 : s6.reg 2#5 = e.cpu.reg 2#5)
    (hpres6 : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
      SailWalk e.canRead m6 s6 mf sf evs ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = BitVec.ofNat 64 (if pathOf m a = .ok then Status.OK else Status.INVALID_OVERFLOW) ∧
      (pathOf m a = .ok →
        sf.mem = store64Mem e.cpu.mem (addr a.out)
          (BitVec.ofNat 64 ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000))) ∧
      (pathOf m a ≠ .ok → sf.mem = e.cpu.mem) ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) ∧
      evs.flatMap Event.accesses =
        [⟨false, addr (a.config + CONFIG_SLOT_DURATION_MS), 8⟩] ++
        (if pathOf m a = .ok then [⟨true, addr a.out, 8⟩] else []) ∧
      evs.length = (match pathOf m a with | .ok => 10 | .ovAdd => 8 | .ovMul => 5) := by
  have hcfg_fit := hent.2.2.2.2.2.1
  have hcfg_al := hent.2.2.2.2.1
  have hout_fit := hent.2.2.2.2.2.2.2.1
  have hout_al := hent.2.2.2.2.2.2.1
  have hdur_fit : Fits (a.config + CONFIG_SLOT_DURATION_MS) 8 := by
    dsimp only [Fits, CONFIG_SIZE] at hcfg_fit; dsimp only [Fits, CONFIG_SLOT_DURATION_MS]; omega
  have hdur_al : (a.config + CONFIG_SLOT_DURATION_MS) % 8 = 0 := by
    dsimp only [CONFIG_SLOT_DURATION_MS]; omega
  have hdur_eq : s6.reg 12#5 + (120#12 : BitVec 12).signExtend 64 = addr (a.config + CONFIG_SLOT_DURATION_MS) := by
    rw [hx12_6, show (120#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 120 from by decide]
    dsimp only [CONFIG_SLOT_DURATION_MS]
    exact addr_add_nat a.config 120 (by dsimp only [Fits, CONFIG_SLOT_DURATION_MS] at hdur_fit; omega)
  have hperm_dur : ∀ j < 8, e.canRead (addr (a.config + CONFIG_SLOT_DURATION_MS) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    right; right
    dsimp only [Fits, CONFIG_SLOT_DURATION_MS] at hdur_fit
    rw [addr_add_nat (a.config + CONFIG_SLOT_DURATION_MS) j (by dsimp only [CONFIG_SLOT_DURATION_MS]; omega)]
    dsimp only [Within, Lantern.Reference.addr, CONFIG_SIZE, CONFIG_SLOT_DURATION_MS] at hcfg_fit ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have himg6 : ∀ i < 60, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi; rw [hmem6]; exact himg i hi
  -- 0x16: ld t2, 120(a2)
  obtain ⟨m7, hm7, hb7, hag7⟩ := step_ld_dur m6 s6 e.base (a.config + CONFIG_SLOT_DURATION_MS)
    hdur_fit hdur_al hdur_eq hag6 hb6 hwin hba himg6 himgRead hrw hpc6 hperm_dur
  obtain ⟨s7, hs7_def⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i_ld_dur := ⟨_, rfl⟩
  have hs7_eq : s7 = cpuPut (cpuAdvance s6 4) 7#5 (read64Mem s6.mem (addr (a.config + CONFIG_SLOT_DURATION_MS))) := by
    rw [hs7_def, cpuStep_ld_dur, ← show (120#12 : BitVec 12).signExtend 64 = 120#64 from by decide, hdur_eq]
  have hag7' : StateAgrees e.canRead m7 s7 := hs7_def ▸ hag7
  have hpc7 : s7.pc = e.base + BitVec.ofNat 64 26 := by
    rw [hs7_eq, cpuPut_pc, cpuAdvance_pc, hpc6]; exact pc_add_off hwin (by decide)
  have hm7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, cpuPut_mem, cpuAdvance_mem, hmem6]
  have hs7_x7 : s7.reg 7#5 = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs7_eq, cpuPut_reg_self _ _ _ (by decide), hmem6, show e.cpu.mem = m from funext hadm.memory]
    exact read64Mem_eq_ofNat_u64At m (a.config + CONFIG_SLOT_DURATION_MS) hdur_fit
  have hs7_x15 : s7.reg 15#5 = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs7_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hx15_6]
  have hs7_x16 : s7.reg 16#5 = 1000#64 := by
    rw [hs7_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hx16_6]
  have hs7_x6 : s7.reg 6#5 = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
    rw [hs7_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hx6_6]
  have hs7_x13 : s7.reg 13#5 = addr a.out := by
    rw [hs7_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hx13_6]
  have hs7_x1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs7_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hra6]
  have hs7_x2 : s7.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs7_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hsp6]
  have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun r hr => by rw [hs7_eq, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_7 hr), cpuAdvance_reg]; exact hpres6 r hr
  have hs7_img : ∀ i < 60, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi; rw [hm7_mem]; exact himg i hi
  -- 0x1a: mulhu t0, a5, t2
  obtain ⟨m8, hm8, hb8, hag8⟩ := step_mulhu2 m7 s7 e.base hag7' hb7 hwin hba hs7_img himgRead hpc7
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i_mulhu2 := ⟨_, rfl⟩
  have hag8' : StateAgrees e.canRead m8 s8 := hs8_eq ▸ hag8
  have hpc8 : s8.pc = e.base + BitVec.ofNat 64 30 := by
    rw [hs8_eq, cpuStep_mulhu2, cpuPut_pc, cpuAdvance_pc, hpc7]; exact pc_add_off hwin (by decide)
  have hm8_mem : s8.mem = e.cpu.mem := by rw [hs8_eq, cpuStep_mulhu2, cpuPut_mem, cpuAdvance_mem, hm7_mem]
  have hs_nat : (BitVec.ofNat 64 (slotVal m a)).toNat = slotVal m a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold slotVal; exact ComputeTimeAtSlot.u64At_lt m a.slot)]
  have hdur_nat : (BitVec.ofNat 64 (slotDurationMs m a)).toNat = slotDurationMs m a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold slotDurationMs; exact ComputeTimeAtSlot.u64At_lt m (a.config + CONFIG_SLOT_DURATION_MS))]
  have hs8_x5 : s8.reg 5#5 = BitVec.ofNat 64 ((slotVal m a * slotDurationMs m a) / 2 ^ 64) := by
    rw [hs8_eq, cpuStep_mulhu2, cpuPut_reg_self _ _ _ (by decide), hs7_x15, hs7_x7, hs_nat, hdur_nat]
  have hs8_x15 : s8.reg 15#5 = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs8_eq, cpuStep_mulhu2, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs7_x15]
  have hs8_x7 : s8.reg 7#5 = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs8_eq, cpuStep_mulhu2, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs7_x7]
  have hs8_x16 : s8.reg 16#5 = 1000#64 := by
    rw [hs8_eq, cpuStep_mulhu2, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs7_x16]
  have hs8_x6 : s8.reg 6#5 = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
    rw [hs8_eq, cpuStep_mulhu2, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs7_x6]
  have hs8_x13 : s8.reg 13#5 = addr a.out := by
    rw [hs8_eq, cpuStep_mulhu2, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs7_x13]
  have hs8_x1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs8_eq, cpuStep_mulhu2, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs7_x1]
  have hs8_x2 : s8.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs8_eq, cpuStep_mulhu2, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs7_x2]
  have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun r hr => by rw [hs8_eq, cpuStep_mulhu2, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_5 hr), cpuAdvance_reg]; exact hs7_pres r hr
  have hs8_img : ∀ i < 60, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi; rw [hm8_mem]; exact himg i hi
  -- 0x1e: bnez t0, +26
  obtain ⟨m9, hm9, hb9, hag9⟩ := step_bnez m8 s8 e.base hag8' hb8 hwin hba hs8_img himgRead hpc8
  obtain ⟨s9, hs9_def⟩ : ∃ s9 : CPU, s9 = cpuStep s8 i_bnez := ⟨_, rfl⟩
  have hag9' : StateAgrees e.canRead m9 s9 := hs9_def ▸ hag9
  have hev6 : (⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_ld_dur, none⟩ : Event) =
      ⟨s6.pc, e.cpu.reg 2#5, [⟨false, addr (a.config + CONFIG_SLOT_DURATION_MS), 8⟩], none⟩ := by
    simp only [dataAccessesAt, hsp6]
    rw [← show (120#12 : BitVec 12).signExtend 64 = 120#64 from by decide, hdur_eq]
  have hev7 : (⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_mulhu2, none⟩ : Event) =
      ⟨s7.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs7_x2]
  have hev8 : (⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_bnez, none⟩ : Event) =
      ⟨s8.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs8_x2]
  have hiff := high_zero_iff (slotVal m a) (slotDurationMs m a)
    (ComputeTimeAtSlot.u64At_lt m a.slot) (ComputeTimeAtSlot.u64At_lt m (a.config + CONFIG_SLOT_DURATION_MS))
  by_cases hmul : slotVal m a * slotDurationMs m a < 2 ^ 64
  · have hx5_0 : s8.reg 5#5 = 0#64 := by rw [hs8_x5]; exact hiff.mpr hmul
    have hs9_eq : s9 = cpuAdvance s8 4 := by rw [hs9_def, cpuStep_bnez]; simp [hx5_0]
    have hpc9 : s9.pc = e.base + BitVec.ofNat 64 34 := by
      rw [hs9_eq, cpuAdvance_pc, hpc8]; exact pc_add_off hwin (by decide)
    have hm9_mem : s9.mem = e.cpu.mem := by rw [hs9_eq, cpuAdvance_mem, hm8_mem]
    have hs9_img : ∀ i < 60, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      intro i hi; rw [hm9_mem]; exact himg i hi
    -- 0x22: mul t0, a5, t2
    obtain ⟨m10, hm10, hb10, hag10⟩ := step_mul2 m9 s9 e.base hag9' hb9 hwin hba hs9_img himgRead hpc9
    obtain ⟨s10, hs10_eq⟩ : ∃ s10 : CPU, s10 = cpuStep s9 i_mul2 := ⟨_, rfl⟩
    have hag10' : StateAgrees e.canRead m10 s10 := hs10_eq ▸ hag10
    have hpc10 : s10.pc = e.base + BitVec.ofNat 64 38 := by
      rw [hs10_eq, cpuStep_mul2, cpuPut_pc, cpuAdvance_pc, hpc9]; exact pc_add_off hwin (by decide)
    have hm10_mem : s10.mem = e.cpu.mem := by rw [hs10_eq, cpuStep_mul2, cpuPut_mem, cpuAdvance_mem, hm9_mem]
    have hs10_x5 : s10.reg 5#5 = BitVec.ofNat 64 (slotVal m a * slotDurationMs m a) := by
      rw [hs10_eq, cpuStep_mul2, cpuPut_reg_self _ _ _ (by decide), hs9_eq]
      simp only [cpuAdvance_reg]
      rw [hs8_x15, hs8_x7, hs_nat, hdur_nat, Nat.mod_eq_of_lt hmul]
    have hs10_x6 : s10.reg 6#5 = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
      rw [hs10_eq, cpuStep_mul2, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs9_eq, cpuAdvance_reg, hs8_x6]
    have hs10_x16 : s10.reg 16#5 = 1000#64 := by
      rw [hs10_eq, cpuStep_mul2, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs9_eq, cpuAdvance_reg, hs8_x16]
    have hs10_x13 : s10.reg 13#5 = addr a.out := by
      rw [hs10_eq, cpuStep_mul2, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs9_eq, cpuAdvance_reg, hs8_x13]
    have hs10_x1 : s10.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs10_eq, cpuStep_mul2, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs9_eq, cpuAdvance_reg, hs8_x1]
    have hs10_x2 : s10.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs10_eq, cpuStep_mul2, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs9_eq, cpuAdvance_reg, hs8_x2]
    have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      fun r hr => by
        rw [hs10_eq, cpuStep_mul2, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_5 hr), cpuAdvance_reg, hs9_eq, cpuAdvance_reg]
        exact hs8_pres r hr
    have hs10_img : ∀ i < 60, s10.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      intro i hi; rw [hm10_mem]; exact himg i hi
    -- 0x26: c.add t1, t0
    obtain ⟨m11, hm11, hb11, hag11⟩ := step_c_add m10 s10 e.base hag10' hb10 hwin hba hs10_img himgRead hpc10
    obtain ⟨s11, hs11_eq⟩ : ∃ s11 : CPU, s11 = cpuStep s10 i_c_add := ⟨_, rfl⟩
    have hag11' : StateAgrees e.canRead m11 s11 := hs11_eq ▸ hag11
    have hpc11 : s11.pc = e.base + BitVec.ofNat 64 40 := by
      rw [hs11_eq, cpuStep_c_add, cpuPut_pc, cpuAdvance_pc, hpc10]; exact pc_add_off hwin (by decide)
    have hm11_mem : s11.mem = e.cpu.mem := by rw [hs11_eq, cpuStep_c_add, cpuPut_mem, cpuAdvance_mem, hm10_mem]
    have hs11_x6 : s11.reg 6#5 =
        BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) +
        BitVec.ofNat 64 (slotVal m a * slotDurationMs m a) := by
      rw [hs11_eq, cpuStep_c_add, cpuPut_reg_self _ _ _ (by decide), hs10_x6, hs10_x5]
    have hs11_x5 : s11.reg 5#5 = BitVec.ofNat 64 (slotVal m a * slotDurationMs m a) := by
      rw [hs11_eq, cpuStep_c_add, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs10_x5]
    have hs11_x16 : s11.reg 16#5 = 1000#64 := by
      rw [hs11_eq, cpuStep_c_add, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs10_x16]
    have hs11_x13 : s11.reg 13#5 = addr a.out := by
      rw [hs11_eq, cpuStep_c_add, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs10_x13]
    have hs11_x1 : s11.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs11_eq, cpuStep_c_add, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs10_x1]
    have hs11_x2 : s11.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs11_eq, cpuStep_c_add, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs10_x2]
    have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      fun r hr => by rw [hs11_eq, cpuStep_c_add, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_6 hr), cpuAdvance_reg]; exact hs10_pres r hr
    have hs11_img : ∀ i < 60, s11.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      intro i hi; rw [hm11_mem]; exact himg i hi
    -- 0x28: bltu t1, t0, +16
    obtain ⟨m12, hm12, hb12, hag12⟩ := step_bltu m11 s11 e.base hag11' hb11 hwin hba hs11_img himgRead hpc11
    obtain ⟨s12, hs12_def⟩ : ∃ s12 : CPU, s12 = cpuStep s11 i_bltu := ⟨_, rfl⟩
    have hag12' : StateAgrees e.canRead m12 s12 := hs12_def ▸ hag12
    have hev9 : (⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_mul2, none⟩ : Event) =
        ⟨s9.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs9_eq, hs8_x2]
    have hev10 : (⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i_c_add, none⟩ : Event) =
        ⟨s10.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs10_x2]
    have hev11 : (⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 i_bltu, none⟩ : Event) =
        ⟨s11.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs11_x2]
    have hgms_lt := genesisTimeMsVal_lt (genesisTimeVal m a)
    have hgms_nat : (BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a))).toNat =
        genesisTimeMsVal (genesisTimeVal m a) := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgms_lt]
    have hprod_nat : (BitVec.ofNat 64 (slotVal m a * slotDurationMs m a)).toNat =
        slotVal m a * slotDurationMs m a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul]
    by_cases hadd : genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64
    · have hpath : pathOf m a = .ok := by unfold pathOf; rw [ite_eq_left hmul, ite_eq_left hadd]
      have hnlt : ¬((s11.reg 6#5).toNat < (s11.reg 5#5).toNat) := by
        rw [hs11_x6, hs11_x5, BitVec.toNat_add, hgms_nat, hprod_nat, Nat.mod_eq_of_lt hadd]; omega
      have hs12_eq : s12 = cpuAdvance s11 4 := by rw [hs12_def, cpuStep_bltu]; simp [hnlt]
      have hpc12 : s12.pc = e.base + BitVec.ofNat 64 44 := by
        rw [hs12_eq, cpuAdvance_pc, hpc11]; exact pc_add_off hwin (by decide)
      have hm12_mem : s12.mem = e.cpu.mem := by rw [hs12_eq, cpuAdvance_mem, hm11_mem]
      have hs12_img : ∀ i < 60, s12.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
        intro i hi; rw [hm12_mem]; exact himg i hi
      have hs12_x6 : s12.reg 6#5 = BitVec.ofNat 64
          (genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) := by
        rw [hs12_eq, cpuAdvance_reg, hs11_x6]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hgms_nat, hprod_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hadd]
      have hs12_x16_nz : s12.reg 16#5 ≠ 0#64 := by rw [hs12_eq, cpuAdvance_reg, hs11_x16]; decide
      -- 0x2c: divu t1, t1, a6
      obtain ⟨m13, hm13, hb13, hag13⟩ := step_divu m12 s12 e.base hs12_x16_nz hag12' hb12 hwin hba hs12_img himgRead hpc12
      obtain ⟨s13, hs13_eq⟩ : ∃ s13 : CPU, s13 = cpuStep s12 i_divu := ⟨_, rfl⟩
      have hag13' : StateAgrees e.canRead m13 s13 := hs13_eq ▸ hag13
      have hpc13 : s13.pc = e.base + BitVec.ofNat 64 48 := by
        rw [hs13_eq, cpuStep_divu, cpuPut_pc, cpuAdvance_pc, hpc12]; exact pc_add_off hwin (by decide)
      have hm13_mem : s13.mem = e.cpu.mem := by rw [hs13_eq, cpuStep_divu, cpuPut_mem, cpuAdvance_mem, hm12_mem]
      have hs13_x6 : s13.reg 6#5 = BitVec.ofNat 64
          ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000) := by
        rw [hs13_eq, cpuStep_divu, cpuPut_reg_self _ _ _ (by decide), hs12_x6,
          show s12.reg 16#5 = 1000#64 from by rw [hs12_eq, cpuAdvance_reg, hs11_x16],
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hadd, show (1000#64 : Addr).toNat = 1000 from rfl]
      have hs13_x13 : s13.reg 13#5 = addr a.out := by
        rw [hs13_eq, cpuStep_divu, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs12_eq, cpuAdvance_reg, hs11_x13]
      have hs13_x1 : s13.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs13_eq, cpuStep_divu, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs12_eq, cpuAdvance_reg, hs11_x1]
      have hs13_x2 : s13.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs13_eq, cpuStep_divu, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs12_eq, cpuAdvance_reg, hs11_x2]
      have hs13_pres : ∀ r ∈ lp64dPreservedRegs, s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
        fun r hr => by
          rw [hs13_eq, cpuStep_divu, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_6 hr), cpuAdvance_reg, hs12_eq, cpuAdvance_reg]
          exact hs11_pres r hr
      have hs13_img : ∀ i < 60, s13.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
        intro i hi; rw [hm13_mem]; exact himg i hi
      -- 0x30: sd t1, 0(a3)
      have hperm_out : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true :=
        fun j hj => (hadm.writePerm _ (within_of_add hout_fit hj)).1
      obtain ⟨m14, hm14, hb14, hag14⟩ := step_sd m13 s13 e.base a.out hout_fit hout_al hs13_x13
        hag13' hb13 hwin hba hs13_img himgRead hrw hpc13 hperm_out
      obtain ⟨s14, hs14_eq⟩ : ∃ s14 : CPU, s14 = cpuStep s13 i_sd := ⟨_, rfl⟩
      have hag14' : StateAgrees e.canRead m14 s14 := hs14_eq ▸ hag14
      have hpc14 : s14.pc = e.base + BitVec.ofNat 64 52 := by
        rw [hs14_eq, cpuStep_sd, cpuAdvance_pc, hpc13]; exact pc_add_off hwin (by decide)
      have hs14_mem : s14.mem = store64Mem e.cpu.mem (addr a.out)
          (BitVec.ofNat 64 ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000)) := by
        rw [hs14_eq, cpuStep_sd, hs13_x13, hs13_x6, hm13_mem]
      have hs14_x1 : s14.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs14_eq, cpuStep_sd]; change (cpuAdvance s13 4).reg 1#5 = _; rw [cpuAdvance_reg, hs13_x1]
      have hs14_x2 : s14.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs14_eq, cpuStep_sd]; change (cpuAdvance s13 4).reg 2#5 = _; rw [cpuAdvance_reg, hs13_x2]
      have hs14_pres : ∀ r ∈ lp64dPreservedRegs, s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
        fun r hr => by rw [hs14_eq, cpuStep_sd]; change (cpuAdvance s13 4).reg _ = _; rw [cpuAdvance_reg]; exact hs13_pres r hr
      have hs14_img : ∀ i < 60, s14.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
        intro i hi
        rw [hs14_mem]
        have hnot_w : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := fun hw =>
          hadm.dataApart (e.base + BitVec.ofNat 64 i) hw (by
            unfold image Within
            rw [htext]
            have hno := hwin.noWrap
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
            omega)
        rw [store64Mem_outside _ a.out _ hout_fit _ hnot_w]
        exact himg i hi
      -- 0x34: c.li a0, 0
      obtain ⟨m15, hm15, hb15, hag15⟩ := step_li0 m14 s14 e.base hag14' hb14 hwin hba hs14_img himgRead hpc14
      obtain ⟨s15, hs15_eq⟩ : ∃ s15 : CPU, s15 = cpuStep s14 i_li0 := ⟨_, rfl⟩
      have hag15' : StateAgrees e.canRead m15 s15 := hs15_eq ▸ hag15
      have hpc15 : s15.pc = e.base + BitVec.ofNat 64 54 := by
        rw [hs15_eq, cpuStep_li0, cpuPut_pc, cpuAdvance_pc, hpc14]; exact pc_add_off hwin (by decide)
      have hs15_mem : s15.mem = s14.mem := by rw [hs15_eq, cpuStep_li0, cpuPut_mem, cpuAdvance_mem]
      have hs15_img : ∀ i < 60, s15.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
        intro i hi; rw [hs15_mem]; exact hs14_img i hi
      have hs15_x10 : s15.reg 10#5 = 0#64 := by
        rw [hs15_eq, cpuStep_li0, cpuPut_reg_self _ _ _ (by decide)]
      have hs15_x1 : s15.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs15_eq, cpuStep_li0, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs14_x1]
      have hs15_x2 : s15.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs15_eq, cpuStep_li0, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs14_x2]
      have hs15_pres : ∀ r ∈ lp64dPreservedRegs, s15.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
        fun r hr => by rw [hs15_eq, cpuStep_li0, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_10 hr), cpuAdvance_reg]; exact hs14_pres r hr
      have hs15_hra : (s15.reg 1#5).toNat % 2 = 0 := by rw [hs15_x1]; exact hadm.raEven
      -- 0x36: c.jr ra
      obtain ⟨mf, hmf, _, hagf⟩ := step_jr_at m15 s15 e.base 54 (by decide) (by decide) (by decide) lh_36
        hag15' hb15 hwin hba hs15_img himgRead hpc15 hs15_hra
      obtain ⟨sf, hsf_eq⟩ : ∃ sf : CPU, sf = cpuStep s15 i_jr := ⟨_, rfl⟩
      have hagf' : StateAgrees e.canRead mf sf := hsf_eq ▸ hagf
      have hev12 : (⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 i_divu, none⟩ : Event) =
          ⟨s12.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs12_eq, hs11_x2]
      have hev13 : (⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 i_sd, none⟩ : Event) =
          ⟨s13.pc, e.cpu.reg 2#5, [⟨true, addr a.out, 8⟩], none⟩ := by
        simp [dataAccessesAt, hs13_x13, hs13_x2]
      have hev14 : (⟨s14.pc, s14.reg 2#5, dataAccessesAt s14 i_li0, none⟩ : Event) =
          ⟨s14.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs14_x2]
      have hev15 : (⟨s15.pc, s15.reg 2#5, dataAccessesAt s15 i_jr, none⟩ : Event) =
          ⟨s15.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs15_x2]
      let evs : List Event :=
        [⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_ld_dur, none⟩,
         ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_mulhu2, none⟩,
         ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_bnez, none⟩,
         ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_mul2, none⟩,
         ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i_c_add, none⟩,
         ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 i_bltu, none⟩,
         ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 i_divu, none⟩,
         ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 i_sd, none⟩,
         ⟨s14.pc, s14.reg 2#5, dataAccessesAt s14 i_li0, none⟩,
         ⟨s15.pc, s15.reg 2#5, dataAccessesAt s15 i_jr, none⟩]
      have hwalk : SailWalk e.canRead m6 s6 mf sf evs :=
        GenericSailWalk.step rfl hm7 hs7_def hag7'
          (GenericSailWalk.step rfl hm8 hs8_eq hag8'
            (GenericSailWalk.step rfl hm9 hs9_def hag9'
              (GenericSailWalk.step rfl hm10 hs10_eq hag10'
                (GenericSailWalk.step rfl hm11 hs11_eq hag11'
                  (GenericSailWalk.step rfl hm12 hs12_def hag12'
                    (GenericSailWalk.step rfl hm13 hs13_eq hag13'
                      (GenericSailWalk.step rfl hm14 hs14_eq hag14'
                        (GenericSailWalk.step rfl hm15 hs15_eq hag15'
                          (GenericSailWalk.last rfl hmf hsf_eq hagf')))))))))
      refine ⟨mf, sf, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsf_eq, cpuStep_jr, hs15_x1]
      · intro r hr; rw [hsf_eq, cpuStep_jr]; exact hs15_pres r hr
      · rw [hpath, ite_eq_left rfl, hsf_eq, cpuStep_jr]; change s15.reg 10#5 = _; rw [hs15_x10]; rfl
      · intro _; rw [hsf_eq, cpuStep_jr]; dsimp only; rw [hs15_mem, hs14_mem]
      · intro h; exact absurd hpath h
      · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [hsp6, hs7_x2, hs8_x2, hs9_eq, hs10_x2, hs11_x2, hs12_eq, hs13_x2, hs14_x2, hs15_x2]
      · rw [hpath]; simp [evs, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15]
      · rw [hpath]; simp [evs]
    · have hpath : pathOf m a = .ovAdd := by unfold pathOf; rw [ite_eq_left hmul, ite_eq_right hadd]
      have hlt_w : (s11.reg 6#5).toNat < (s11.reg 5#5).toNat := by
        rw [hs11_x6, hs11_x5, BitVec.toNat_add, hgms_nat, hprod_nat]
        have hsum_lt : genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 * 2 ^ 64 := by
          omega
        have hmod : (genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) % 2 ^ 64 =
            genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a - 2 ^ 64 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      have hs12_eq : s12 = { s11 with pc := s11.pc + 16#64 } := by rw [hs12_def, cpuStep_bltu]; simp [hlt_w]
      have hpc12 : s12.pc = e.base + BitVec.ofNat 64 56 := by
        rw [hs12_eq, hpc11]; exact pc_add_off hwin (by decide)
      have hm12_mem : s12.mem = e.cpu.mem := by rw [hs12_eq]; exact hm11_mem
      have hs12_img : ∀ i < 60, s12.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
        intro i hi; rw [hm12_mem]; exact himg i hi
      have hs12_x1 : s12.reg 1#5 = e.cpu.reg 1#5 := by rw [hs12_eq]; exact hs11_x1
      have hs12_x2 : s12.reg 2#5 = e.cpu.reg 2#5 := by rw [hs12_eq]; exact hs11_x2
      have hs12_pres : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
        fun r hr => by rw [hs12_eq]; exact hs11_pres r hr
      -- 0x38: c.li a0, 4
      obtain ⟨m13, hm13, hb13, hag13⟩ := step_li4 m12 s12 e.base hag12' hb12 hwin hba hs12_img himgRead hpc12
      obtain ⟨s13, hs13_eq⟩ : ∃ s13 : CPU, s13 = cpuStep s12 i_li4 := ⟨_, rfl⟩
      have hag13' : StateAgrees e.canRead m13 s13 := hs13_eq ▸ hag13
      have hpc13 : s13.pc = e.base + BitVec.ofNat 64 58 := by
        rw [hs13_eq, cpuStep_li4, cpuPut_pc, cpuAdvance_pc, hpc12]; exact pc_add_off hwin (by decide)
      have hm13_mem : s13.mem = e.cpu.mem := by rw [hs13_eq, cpuStep_li4, cpuPut_mem, cpuAdvance_mem, hm12_mem]
      have hs13_img : ∀ i < 60, s13.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
        intro i hi; rw [hm13_mem]; exact himg i hi
      have hs13_x10 : s13.reg 10#5 = 4#64 := by rw [hs13_eq, cpuStep_li4, cpuPut_reg_self _ _ _ (by decide)]
      have hs13_x1 : s13.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs13_eq, cpuStep_li4, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs12_x1]
      have hs13_x2 : s13.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs13_eq, cpuStep_li4, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs12_x2]
      have hs13_pres : ∀ r ∈ lp64dPreservedRegs, s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
        fun r hr => by rw [hs13_eq, cpuStep_li4, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_10 hr), cpuAdvance_reg]; exact hs12_pres r hr
      have hs13_hra : (s13.reg 1#5).toNat % 2 = 0 := by rw [hs13_x1]; exact hadm.raEven
      -- 0x3a: c.jr ra
      obtain ⟨mf, hmf, _, hagf⟩ := step_jr_at m13 s13 e.base 58 (by decide) (by decide) (by decide) lh_3a
        hag13' hb13 hwin hba hs13_img himgRead hpc13 hs13_hra
      obtain ⟨sf, hsf_eq⟩ : ∃ sf : CPU, sf = cpuStep s13 i_jr := ⟨_, rfl⟩
      have hagf' : StateAgrees e.canRead mf sf := hsf_eq ▸ hagf
      have hev12 : (⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 i_li4, none⟩ : Event) =
          ⟨s12.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs12_x2]
      have hev13 : (⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 i_jr, none⟩ : Event) =
          ⟨s13.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs13_x2]
      let evs : List Event :=
        [⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_ld_dur, none⟩,
         ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_mulhu2, none⟩,
         ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_bnez, none⟩,
         ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_mul2, none⟩,
         ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i_c_add, none⟩,
         ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 i_bltu, none⟩,
         ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 i_li4, none⟩,
         ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 i_jr, none⟩]
      have hwalk : SailWalk e.canRead m6 s6 mf sf evs :=
        GenericSailWalk.step rfl hm7 hs7_def hag7'
          (GenericSailWalk.step rfl hm8 hs8_eq hag8'
            (GenericSailWalk.step rfl hm9 hs9_def hag9'
              (GenericSailWalk.step rfl hm10 hs10_eq hag10'
                (GenericSailWalk.step rfl hm11 hs11_eq hag11'
                  (GenericSailWalk.step rfl hm12 hs12_def hag12'
                    (GenericSailWalk.step rfl hm13 hs13_eq hag13'
                      (GenericSailWalk.last rfl hmf hsf_eq hagf')))))))
      refine ⟨mf, sf, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsf_eq, cpuStep_jr, hs13_x1]
      · intro r hr; rw [hsf_eq, cpuStep_jr]; exact hs13_pres r hr
      · rw [hpath, ite_eq_right (by decide), hsf_eq, cpuStep_jr]; change s13.reg 10#5 = _; rw [hs13_x10]; rfl
      · intro h; rw [hpath] at h; cases h
      · intro _; rw [hsf_eq, cpuStep_jr]; exact hm13_mem
      · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [hsp6, hs7_x2, hs8_x2, hs9_eq, hs10_x2, hs11_x2, hs12_x2, hs13_x2]
      · rw [hpath]; simp [evs, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13]
      · rw [hpath]; simp [evs]
  · have hpath : pathOf m a = .ovMul := by unfold pathOf; rw [ite_eq_right hmul]
    have hx5_nz : s8.reg 5#5 ≠ 0#64 := fun h => hmul (hiff.mp (by rwa [← hs8_x5]))
    have hs9_eq : s9 = { s8 with pc := s8.pc + 26#64 } := by rw [hs9_def, cpuStep_bnez]; simp [hx5_nz]
    have hpc9 : s9.pc = e.base + BitVec.ofNat 64 56 := by
      rw [hs9_eq, hpc8]; exact pc_add_off hwin (by decide)
    have hm9_mem : s9.mem = e.cpu.mem := by rw [hs9_eq]; exact hm8_mem
    have hs9_img : ∀ i < 60, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      intro i hi; rw [hm9_mem]; exact himg i hi
    have hs9_x1 : s9.reg 1#5 = e.cpu.reg 1#5 := by rw [hs9_eq]; exact hs8_x1
    have hs9_x2 : s9.reg 2#5 = e.cpu.reg 2#5 := by rw [hs9_eq]; exact hs8_x2
    have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      fun r hr => by rw [hs9_eq]; exact hs8_pres r hr
    -- 0x38: c.li a0, 4
    obtain ⟨m10, hm10, hb10, hag10⟩ := step_li4 m9 s9 e.base hag9' hb9 hwin hba hs9_img himgRead hpc9
    obtain ⟨s10, hs10_eq⟩ : ∃ s10 : CPU, s10 = cpuStep s9 i_li4 := ⟨_, rfl⟩
    have hag10' : StateAgrees e.canRead m10 s10 := hs10_eq ▸ hag10
    have hpc10 : s10.pc = e.base + BitVec.ofNat 64 58 := by
      rw [hs10_eq, cpuStep_li4, cpuPut_pc, cpuAdvance_pc, hpc9]; exact pc_add_off hwin (by decide)
    have hm10_mem : s10.mem = e.cpu.mem := by rw [hs10_eq, cpuStep_li4, cpuPut_mem, cpuAdvance_mem, hm9_mem]
    have hs10_img : ∀ i < 60, s10.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      intro i hi; rw [hm10_mem]; exact himg i hi
    have hs10_x10 : s10.reg 10#5 = 4#64 := by rw [hs10_eq, cpuStep_li4, cpuPut_reg_self _ _ _ (by decide)]
    have hs10_x1 : s10.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs10_eq, cpuStep_li4, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs9_x1]
    have hs10_x2 : s10.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs10_eq, cpuStep_li4, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs9_x2]
    have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      fun r hr => by rw [hs10_eq, cpuStep_li4, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne_10 hr), cpuAdvance_reg]; exact hs9_pres r hr
    have hs10_hra : (s10.reg 1#5).toNat % 2 = 0 := by rw [hs10_x1]; exact hadm.raEven
    -- 0x3a: c.jr ra
    obtain ⟨mf, hmf, _, hagf⟩ := step_jr_at m10 s10 e.base 58 (by decide) (by decide) (by decide) lh_3a
      hag10' hb10 hwin hba hs10_img himgRead hpc10 hs10_hra
    obtain ⟨sf, hsf_eq⟩ : ∃ sf : CPU, sf = cpuStep s10 i_jr := ⟨_, rfl⟩
    have hagf' : StateAgrees e.canRead mf sf := hsf_eq ▸ hagf
    have hev9 : (⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_li4, none⟩ : Event) =
        ⟨s9.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs9_x2]
    have hev10 : (⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i_jr, none⟩ : Event) =
        ⟨s10.pc, e.cpu.reg 2#5, [], none⟩ := by simp [dataAccessesAt, hs10_x2]
    let evs : List Event :=
      [⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_ld_dur, none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_mulhu2, none⟩,
       ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_bnez, none⟩,
       ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_li4, none⟩,
       ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i_jr, none⟩]
    have hwalk : SailWalk e.canRead m6 s6 mf sf evs :=
      GenericSailWalk.step rfl hm7 hs7_def hag7'
        (GenericSailWalk.step rfl hm8 hs8_eq hag8'
          (GenericSailWalk.step rfl hm9 hs9_def hag9'
            (GenericSailWalk.step rfl hm10 hs10_eq hag10'
              (GenericSailWalk.last rfl hmf hsf_eq hagf'))))
    refine ⟨mf, sf, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsf_eq, cpuStep_jr, hs10_x1]
    · intro r hr; rw [hsf_eq, cpuStep_jr]; exact hs10_pres r hr
    · rw [hpath, ite_eq_right (by decide), hsf_eq, cpuStep_jr]; change s10.reg 10#5 = _; rw [hs10_x10]; rfl
    · intro h; rw [hpath] at h; cases h
    · intro _; rw [hsf_eq, cpuStep_jr]; exact hm10_mem
    · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl|rfl|rfl|rfl|rfl <;>
        simp [hsp6, hs7_x2, hs8_x2, hs9_x2, hs10_x2]
    · rw [hpath]; simp [evs, hev6, hev7, hev8, hev9, hev10]
    · rw [hpath]; simp [evs]

private theorem u64At_eq_of_public {m₁ m₂ : Lantern.Reference.Memory} (a : Args)
    {base : Nat} (hread : ∀ j < 8, spec.readable m₁ a (addr (base + j)))
    (hpub : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    u64At m₁ base = u64At m₂ base := by
  have hbyte : ∀ j < 8, byteAt m₁ (base + j) = byteAt m₂ (base + j) := by
    intro j hj; unfold byteAt; congr 1
    exact hpub (addr (base + j)) (hread j hj) (by intro hs; cases hs)
  have h0 := hbyte 0 (by omega)
  have h1 := hbyte 1 (by omega)
  have h2 := hbyte 2 (by omega)
  have h3 := hbyte 3 (by omega)
  have h4 := hbyte 4 (by omega)
  have h5 := hbyte 5 (by omega)
  have h6 := hbyte 6 (by omega)
  have h7 := hbyte 7 (by omega)
  simp only [u64At, readLE, Nat.add_zero] at *
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem eval_fn
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ (f : Final) (evs : List Event),
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      (project e f.cpu evs).status = (if pathOf m a = .ok then Status.OK else Status.INVALID_OVERFLOW) ∧
      (pathOf m a = .ok →
        HoldsU64 f.cpu.mem a.out
          ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000)) ∧
      (∀ p, ¬spec.writable m a p → f.cpu.mem p = m p) ∧
      Returned e f ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) ∧
      evs.flatMap Event.accesses = expectedAccesses a (pathOf m a) ∧
      evs.length = expectedSteps m a := by
  rcases hfix with ⟨htext, heoff, hboard_eq, hview_eq, hplaced_eq, himgRead_eq, hrw, hexec_eq⟩
  have hboard : ScalarBoard e.sail := hboard_eq ▸ hadm.board
  have hview : StateAgrees e.canRead e.sail e.cpu := hview_eq ▸ hadm.view
  obtain ⟨hwin, hba, himg⟩ := hplaced_eq ▸ hadm.placed
  have himgRead : ∀ q, Within e.base.toNat 60 q → e.canRead q 1 = true := himgRead_eq ▸ hadm.imageRead
  obtain ⟨m6, s6, evs1, hpc6, hmem6, hx15_6, hx16_6, hx6_6, hx12_6, hx13_6, hra6, hsp6, hpres6,
    hev1, hacc1, hlen1, hb6, hag6, hlift⟩ :=
    prefix_exec e m a hent hadm hwin hba himg himgRead hrw heoff hboard hview
  obtain ⟨mf, sf, evs2, hwalk2, hpcf, hpresf, hstatf, hokmem, hnovmem, hev2, hacc2, hlen2⟩ :=
    tail_exec e m a hent hadm htext hwin hba himg himgRead hrw m6 s6 hb6 hag6 hpc6 hmem6
      hx15_6 hx16_6 hx6_6 hx12_6 hx13_6 hra6 hsp6 hpres6
  have hwalk : SailWalk e.canRead e.sail e.cpu mf sf (evs1 ++ evs2) := hlift mf sf evs2 hwalk2
  have hout_fit := hent.2.2.2.2.2.2.2.1
  refine ⟨⟨mf, sf⟩, evs1 ++ evs2, ?_, ?_, ?_, ?_, ⟨hpcf, hpresf⟩, ?_, ?_, ?_⟩
  · rw [hexec_eq]; exact hwalk
  · dsimp only [project]
    change (sf.reg 10#5).toNat = _
    rw [hstatf]
    by_cases hp : pathOf m a = .ok <;> simp [hp, Status.OK, Status.INVALID_OVERFLOW]
  · intro hp
    have hsum_lt : genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64 := by
      unfold pathOf at hp
      by_cases hmul : slotVal m a * slotDurationMs m a < 2 ^ 64
      · rw [ite_eq_left hmul] at hp
        by_cases hadd : genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64
        · exact hadd
        · rw [ite_eq_right hadd] at hp; cases hp
      · rw [ite_eq_right hmul] at hp; cases hp
    have hdiv_ok : (genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000 < 2 ^ 64 := by
      omega
    refine ⟨hdiv_ok, ?_⟩
    change u64At sf.mem a.out = _
    rw [hokmem hp]
    rw [u64At_store64Mem e.cpu.mem a.out _ hout_fit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_ok]
  · intro p hnw
    by_cases hp : pathOf m a = .ok
    · rw [hokmem hp]
      dsimp only [spec, ComputeTimeAtSlot.spec, writable] at hnw
      rw [store64Mem_outside e.cpu.mem a.out _ hout_fit p hnw, hadm.memory p]
    · rw [hnovmem hp, hadm.memory p]
  · intro ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact hev1 ev h1
    · exact hev2 ev h2
  · rw [List.flatMap_append, hacc1, hacc2]
    rfl
  · rw [List.length_append, hlen1, hlen2]; rfl

set_option maxHeartbeats 1600000 in
private theorem result_of_status (m : Lantern.Reference.Memory) (a : Args)
    (st : Nat) (aft : Lantern.Reference.Memory)
    (hstat : st = (if pathOf m a = .ok then Status.OK else Status.INVALID_OVERFLOW))
    (hok : pathOf m a = .ok →
      HoldsU64 aft a.out ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000)) :
    spec.result m a st aft := by
  dsimp only [spec, ComputeTimeAtSlot.spec]
  by_cases hmul : slotVal m a * slotDurationMs m a < 2 ^ 64
  · by_cases hadd : genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64
    · have hp : pathOf m a = .ok := by unfold pathOf; rw [ite_eq_left hmul, ite_eq_left hadd]
      rw [result_ok hmul hadd]
      rw [hp, ite_eq_left rfl] at hstat
      exact ⟨hstat, hok hp⟩
    · have hp : pathOf m a = .ovAdd := by unfold pathOf; rw [ite_eq_left hmul, ite_eq_right hadd]
      rw [result_overflow (Or.inr (by omega))]
      rw [hp, ite_eq_right (by decide)] at hstat
      exact hstat
  · have hp : pathOf m a = .ovMul := by unfold pathOf; rw [ite_eq_right hmul]
    rw [result_overflow (Or.inl (by omega))]
    rw [hp, ite_eq_right (by decide)] at hstat
    exact hstat

set_option maxHeartbeats 1600000 in
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hex, hstat, hok, hmem, hret, hev, hacc, hlen⟩ :=
    eval_fn e m a hent hfix hadm
  have hg_fit := hent.2.1
  have hs_fit := hent.2.2.2.1
  have hcfg_fit := hent.2.2.2.2.2.1
  have hout_fit := hent.2.2.2.2.2.2.2.1
  have hdur_fit : Fits (a.config + CONFIG_SLOT_DURATION_MS) 8 := by
    dsimp only [Fits, CONFIG_SIZE] at hcfg_fit; dsimp only [Fits, CONFIG_SLOT_DURATION_MS]; omega
  have hcalls : calls e evs = [] := by
    dsimp only [calls]
    exact List.filterMap_eq_nil_iff.mpr fun ev hev_mem => by simp [(hev ev hev_mem).2]
  have hstk : stackUse e evs = 0 := by
    have haux : ∀ (e0 : Env) (l : List Event), (∀ y ∈ l, y.sp = e0.cpu.reg 2#5) →
        List.foldl max 0 (l.map fun ev => (e0.cpu.reg 2 - ev.sp).toNat) = 0 := by
      intro e0 l hl
      induction l with
      | nil => rfl
      | cons y ys ih =>
        have hsp : y.sp = e0.cpu.reg 2#5 := hl y List.mem_cons_self
        have hsub : (e0.cpu.reg 2 - y.sp : BitVec 64) = 0#64 := by
          change e0.cpu.reg 2#5 - y.sp = 0#64; rw [hsp]; exact BitVec.sub_self _
        have hmax0 : max (0 : Nat) (e0.cpu.reg 2 - y.sp).toNat = 0 := by
          rw [hsub]; decide
        simp only [List.map_cons, List.foldl_cons, hmax0]
        exact ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    dsimp only [stackUse]
    exact haux e evs fun y hy => (hev y hy).1
  have hrd : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
    intro p hp
    dsimp only [dataBytes] at hp
    rw [hacc] at hp
    unfold expectedAccesses at hp
    have hp1 := (List.mem_filter.mp hp).1
    have hp1' : p ∈ DataAccess.addresses ⟨false, addr a.genesisTime, 8⟩ ∨
        p ∈ DataAccess.addresses ⟨false, addr a.slot, 8⟩ ∨
        p ∈ DataAccess.addresses ⟨false, addr (a.config + CONFIG_SLOT_DURATION_MS), 8⟩ := by
      by_cases hpok : pathOf m a = .ok
      · simp only [hpok, ↓reduceIte] at hp1; simpa using hp1
      · simp only [hpok, ↓reduceIte] at hp1; simpa using hp1
    rcases hp1' with hp_g | hp_s | hp_d
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_g
      rcases hp_g with ⟨j, hj, rfl⟩; exact Or.inl (within_of_add hg_fit hj)
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_s
      rcases hp_s with ⟨j, hj, rfl⟩; exact Or.inr (Or.inl (within_of_add hs_fit hj))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_d
      rcases hp_d with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by dsimp only [CONFIG_SLOT_DURATION_MS] at *; unfold Fits at hdur_fit; omega)]
      dsimp only [spec, ComputeTimeAtSlot.spec, readable, Within, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [CONFIG_SLOT_DURATION_MS] at *; unfold Fits at hdur_fit; omega)]
      dsimp only [Fits, CONFIG_SIZE] at hcfg_fit
      dsimp only [CONFIG_SLOT_DURATION_MS, CONFIG_SIZE]; right; right; omega
  have hwr : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
    intro p hp
    dsimp only [dataBytes] at hp
    rw [hacc] at hp
    unfold expectedAccesses at hp
    by_cases hpok : pathOf m a = .ok
    · simp only [hpok, ↓reduceIte] at hp
      have hp1 : p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩ := (by simpa using hp : _ ∧ _).1
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩
      exact within_of_add hout_fit hj
    · simp [hpok] at hp
  have hsteps : evs.length ≤ stepBound m a := by
    rw [hlen]; unfold expectedSteps stepBound
    split <;> cases pathOf m a <;> decide
  refine ⟨⟨f, project e f.cpu evs, evs, hex, rfl⟩, ?_⟩
  intro f' r' ⟨evs', hex', hr'⟩
  rcases f with ⟨fs, fc⟩
  rcases f' with ⟨fs', fc'⟩
  rw [hfix.2.2.2.2.2.2.2] at hex hex'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hex hex'
  subst hr'
  refine ⟨?_, hret⟩
  refine
    { result := result_of_status m a (project e fc evs).status (project e fc evs).after hstat
        (by dsimp only [project]; exact hok)
      writes := fun p hp => Or.inl (hwr p hp)
      reads := fun p hp => Or.inl (hrd p hp)
      unchanged := fun p hnw _ _ => by dsimp only [project]; exact hmem p hnw
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
      stack := by dsimp only [project]; rw [hstk]; simp [spec, ComputeTimeAtSlot.spec]
      steps := by dsimp only [project]; exact hsteps
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩
    hsame hpub hrun₁ hrun₂
  rcases hrun₁ with ⟨evs₁, hex₁, rfl⟩
  rcases hrun₂ with ⟨evs₂, hex₂, rfl⟩
  change Env at e₁ e₂
  obtain ⟨f₁', evs₁', hex₁', _, _, _, _, hev₁, hacc₁, hlen₁⟩ := eval_fn e₁ m₁ a hent₁ hfix₁ hadm₁
  obtain ⟨f₂', evs₂', hex₂', _, _, _, _, hev₂, hacc₂, hlen₂⟩ := eval_fn e₂ m₂ a hent₂ hfix₂ hadm₂
  rw [hfix₁.2.2.2.2.2.2.2] at hex₁ hex₁'
  rw [hfix₂.2.2.2.2.2.2.2] at hex₂ hex₂'
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hex₁ hex₁'
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hex₂ hex₂'
  have hg_fit := hent₁.2.1
  have hs_fit := hent₁.2.2.2.1
  have hcfg_fit := hent₁.2.2.2.2.2.1
  have hg_eq : genesisTimeVal m₁ a = genesisTimeVal m₂ a :=
    u64At_eq_of_public a (fun j hj => Or.inl (by
      rw [← addr_add_nat a.genesisTime j (by dsimp only [Fits] at hg_fit; omega)]
      exact within_of_add hg_fit hj)) hpub
  have hs_eq : slotVal m₁ a = slotVal m₂ a :=
    u64At_eq_of_public a (fun j hj => Or.inr (Or.inl (by
      rw [← addr_add_nat a.slot j (by dsimp only [Fits] at hs_fit; omega)]
      exact within_of_add hs_fit hj))) hpub
  have hdur_eq : slotDurationMs m₁ a = slotDurationMs m₂ a := by
    apply u64At_eq_of_public a
    · intro j hj
      dsimp only [spec, ComputeTimeAtSlot.spec, readable, Within, addr, Lantern.Reference.addr]
      have hlt : a.config + CONFIG_SLOT_DURATION_MS + j < 2 ^ 64 := by
        dsimp only [Fits, CONFIG_SIZE] at hcfg_fit; dsimp only [CONFIG_SLOT_DURATION_MS]; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      dsimp only [Fits, CONFIG_SIZE] at hcfg_fit; dsimp only [CONFIG_SLOT_DURATION_MS, CONFIG_SIZE]
      right; right; omega
    · exact hpub
  have hpath_eq : pathOf m₁ a = pathOf m₂ a := by unfold pathOf; rw [hg_eq, hs_eq, hdur_eq]
  rcases hsame with ⟨hbase_eq, htext_eq, _, hbound_eq, _, _, hsp_eq, _⟩
  have hfilt_eq : (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    funext p
    have hsp_eq' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hsp_eq
    have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
      decide_eq_decide.mpr (by simp [stack, hsp_eq', hbound_eq])
    have himg : decide (image e₁ p) = decide (image e₂ p) :=
      decide_eq_decide.mpr (by simp [image, hbase_eq, htext_eq])
    rw [hstk, himg]
  have hcalls : ∀ (e : Env) (evs : List Event), (∀ ev ∈ evs, ev.sp = e.cpu.reg 2 ∧ ev.target = none) →
      calls e evs = [] := by
    intro e evs h; induction evs with
    | nil => rfl
    | cons y ys ih => simp only [calls, List.filterMap_cons, (h y List.mem_cons_self).2, Option.map_none]; exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project, dataBytes]; rw [hacc₁, hacc₂, hpath_eq, hfilt_eq]
  · dsimp only [project, dataBytes]; rw [hacc₁, hacc₂, hpath_eq, hfilt_eq]
  · dsimp only [project]; rw [hcalls e₁ evs₁ hev₁, hcalls e₂ evs₂ hev₂]
  · dsimp only [project]; rw [hlen₁, hlen₂]; unfold expectedSteps; rw [hg_eq, hpath_eq]

/-! ## Non-Vacuity Witness -/

private def nvBase : Addr := 0x80001000#64
private def nvSp : Addr := 0x80008000#64
private def nvRa : Addr := 0x80000800#64
private def nvA : Args := ⟨0x80002000, 0x80003000, 0x80004000, 0x80005000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if (p - nvBase).toNat < 60 then linkedByte (p - nvBase).toNat else 0#8

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    (0x80001000 ≤ q && q < 0x8000103c) ||
    (0x80002000 ≤ q && q < 0x80002008) ||
    (0x80003000 ≤ q && q < 0x80003008) ||
    (0x80004000 ≤ q && q < 0x80004000 + CONFIG_SIZE) ||
    (0x80005000 ≤ q && q < 0x80005008)

private def nvCanWrite (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    0x80005000 ≤ q && q < 0x80005008

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvA.genesisTime
      else if r = 11#5 then addr nvA.slot
      else if r = 12#5 then addr nvA.config
      else if r = 13#5 then addr nvA.out
      else 0#64
    mem := nvMem }

private theorem pairwise_range_map (base len : Nat) :
    ((List.range len).map (base + ·)).Pairwise (fun x y => (x == y) = false) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} hab => by simp; omega) List.pairwise_lt_range

private def nvAddrs : List Nat :=
  (List.range 60).map (0x80001000 + ·) ++
  (List.range 8).map (0x80002000 + ·) ++
  (List.range 8).map (0x80003000 + ·) ++
  (List.range CONFIG_SIZE).map (0x80004000 + ·) ++
  (List.range 8).map (0x80005000 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hdisj : ∀ (b1 l1 b2 l2 : Nat), b1 + l1 ≤ b2 →
      ∀ x ∈ (List.range l1).map (b1 + ·), ∀ y ∈ (List.range l2).map (b2 + ·), (x == y) = false := by
    intro b1 l1 b2 l2 hle x hx y hy
    simp only [List.mem_map, List.mem_range] at hx hy
    rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
    simp; omega
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by
    dsimp only [nvAddrs]
    repeat (rw [List.pairwise_append]; refine ⟨?_, ?_, ?_⟩)
    · exact pairwise_range_map _ _
    · exact pairwise_range_map _ _
    · intro x hx y hy; exact hdisj _ _ _ _ (by decide) x hx y hy
    · exact pairwise_range_map _ _
    · intro x hx y hy
      simp only [List.mem_append] at hx
      rcases hx with hx | hx <;> exact hdisj _ _ _ _ (by decide) x hx y hy
    · exact pairwise_range_map _ _
    · intro x hx y hy
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx <;> exact hdisj _ _ _ _ (by decide) x hx y hy
    · exact pairwise_range_map _ _
    · intro x hx y hy
      simp only [List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact hdisj _ _ _ _ (by decide) x hx y hy
      · exact hdisj _ _ _ _ (by decide) x hx y hy
      · exact hdisj _ _ _ _ (by decide) x hx y hy
      · exact hdisj _ _ _ _ (by unfold CONFIG_SIZE; decide) x hx y hy
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103c) ∨
               (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002008) ∨
               (0x80003000 ≤ p.toNat ∧ p.toNat < 0x80003008) ∨
               (0x80004000 ≤ p.toNat ∧ p.toNat < 0x80004000 + CONFIG_SIZE) ∨
               (0x80005000 ≤ p.toNat ∧ p.toNat < 0x80005008) := by
      simpa [nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt, or_assoc] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with h | h | h | h | h
      · left; left; left; left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · left; left; left; right; exact ⟨p.toNat - 0x80002000, by omega, by omega⟩
      · left; left; right; exact ⟨p.toNat - 0x80003000, by omega, by omega⟩
      · left; right; exact ⟨p.toNat - 0x80004000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80005000, by omega, by omega⟩
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  let e : Contract.Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := 60
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase 60 ∧ nvBase.toNat % 4 = 0 ∧
        (∀ i < 60, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte i)
      imageRead := ∀ p, Within nvBase.toNat 60 p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : RAMWindow nvBase 60 ∧ nvBase.toNat % 4 = 0 ∧
      (∀ i < 60, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte i) := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hsub : (nvBase + BitVec.ofNat 64 i - nvBase).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [nvCpu, nvMem, hsub, hi]
  have hfix : fixEnv e :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103c) ∨
                 (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002008) ∨
                 (0x80003000 ≤ p.toNat ∧ p.toNat < 0x80003008) ∨
                 (0x80004000 ≤ p.toNat ∧ p.toNat < 0x80004000 + CONFIG_SIZE) ∨
                 (0x80005000 ≤ p.toNat ∧ p.toNat < 0x80005008) := by
        simpa [e, nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt, or_assoc] using hp
      rcases hp' with h | h | h | h | h
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · unfold CONFIG_SIZE at h; exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩, rfl⟩
  refine ⟨e, nvMem, nvA, ⟨by decide, by unfold Fits nvA; decide, by decide, by unfold Fits nvA; decide,
    by decide, by unfold Fits CONFIG_SIZE nvA; decide, by decide, by unfold Fits nvA; decide,
    by unfold Apart nvA; decide, by unfold Apart nvA; decide,
    by unfold Apart CONFIG_SIZE nvA; decide⟩, ⟨hfix, ?_⟩⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase] at hp
        have : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103c := by
          rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
        simp [nvCanRead, Nat.mod_eq_of_lt p.isLt, this]
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => simp [e, nvCpu, CPU.reg, argsList, nvA, addr]
        | 1 => simp [e, nvCpu, CPU.reg, argsList, nvA, addr]
        | 2 => simp [e, nvCpu, CPU.reg, argsList, nvA, addr]
        | 3 => simp [e, nvCpu, CPU.reg, argsList, nvA, addr]
        | n + 4 => simp [argsList] at hi; omega
      argFit := fun x hx => by simp [argsList, nvA] at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
      spAligned := by simp [e, nvCpu, CPU.reg, nvSp]
      stackBound := rfl
      stackRAM := by dsimp only [spec, ComputeTimeAtSlot.spec, Spec.stackBound, stackBytes]; simp [e, nvCpu, CPU.reg, nvSp]
      raEven := by simp [e, nvCpu, CPU.reg, nvRa]
      stackApart := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      dataApart := fun p hw hc => by
        change 0x80005000 ≤ p.toNat ∧ p.toNat < 0x80005008 at hw
        unfold Contract.image Within at hc
        dsimp only [e] at hc
        change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000103c at hc
        omega
      stackPerm := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      readPerm := fun p hp => by
        rcases hp with h | h | h
        · change 0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002008 at h
          simp [e, nvCanRead, Nat.mod_eq_of_lt p.isLt, h.1, h.2]
        · change 0x80003000 ≤ p.toNat ∧ p.toNat < 0x80003008 at h
          simp [e, nvCanRead, Nat.mod_eq_of_lt p.isLt, h.1, h.2]
        · change 0x80004000 ≤ p.toNat ∧ p.toNat < 0x80004000 + CONFIG_SIZE at h
          simp [e, nvCanRead, Nat.mod_eq_of_lt p.isLt, h.1, h.2]
      writePerm := fun p hw => by
        change 0x80005000 ≤ p.toNat ∧ p.toNat < 0x80005008 at hw
        exact ⟨by simp [e, nvCanRead, Nat.mod_eq_of_lt p.isLt, hw.1, hw.2],
               by simp [e, nvCanWrite, Nat.mod_eq_of_lt p.isLt, hw.1, hw.2]⟩ }

end Lantern.RISCV64.lantern_compute_time_at_slot
