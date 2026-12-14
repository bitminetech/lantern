import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_past_slotImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.IsPastSlot

/-!
Formal verification of `lantern_is_past_slot` on RISC-V (`RV64GC`, LP64D) against
`Lantern.Reference.IsPastSlot.spec` and the built-code image
`Lantern.Models.RISCV64.lantern_is_past_slot.{bytes0, relocations0}`, executing on the
pinned Sail model (`Lantern.Models.RISCV64.stepScalar`).
-/

noncomputable section

namespace Lantern.RISCV64.lantern_is_past_slot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_past_slot (bytes0 relocations0 variants Variant)
open Lantern.Reference
open Lantern.Reference.IsPastSlot
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 14

/-! ## Linked built-code image (`bytes0` + `relocations0`) -/

private def linkedBytes : ByteArray :=
  if relocations0 == [
    ⟨0xc, ".local+0x1a", "R_RISCV_BRANCH"⟩,
    ⟨0x16, ".local+0x1c", "R_RISCV_BRANCH"⟩,
    ⟨0x24, ".local+0x2a", "R_RISCV_BRANCH"⟩
  ] then
    let b1 := bytes0.data.set! 13 (bytes0.data[13]! ||| (0x07 : UInt8))
    let b2 := b1.set! 23 (b1[23]! ||| (0x03 : UInt8))
    let b3 := b2.set! 37 (b2[37]! ||| (0x03 : UInt8))
    ByteArray.mk b3
  else
    bytes0

private theorem linkedBytes_size : linkedBytes.size = 48 := by decide

private def linkedByte (i : Nat) : BitVec 8 :=
  (linkedBytes.data[i]!).toBitVec

private def lHalf (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private def lWord (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
    (linkedByte (off + 1))).append (linkedByte off)

private theorem lw_00 : lWord 0x00 = 0x1a053803#32 := by decide
private theorem lw_04 : lWord 0x04 = 0x0305b8b3#32 := by decide
private theorem lw_08 : lWord 0x08 = 0x030586b3#32 := by decide
private theorem lw_0c : lWord 0x0c = 0x00089763#32 := by decide
private theorem lw_10 : lWord 0x10 = 0x01053803#32 := by decide
private theorem lh_14 : lHalf 0x14 = 0x96c2#16 := by decide
private theorem lw_16 : lWord 0x16 = 0x0106f363#32 := by decide
private theorem lh_1a : lHalf 0x1a = 0x56fd#16 := by decide
private theorem lw_1c : lWord 0x1c = 0x28053803#32 := by decide
private theorem lw_20 : lWord 0x20 = 0x01068733#32 := by decide
private theorem lw_24 : lWord 0x24 = 0x01077363#32 := by decide
private theorem lh_28 : lHalf 0x28 = 0x577d#16 := by decide
private theorem lw_2a : lWord 0x2a = 0x00c73533#32 := by decide
private theorem lh_2e : lHalf 0x2e = 0x8082#16 := by decide

private theorem rvc_14 : isRVC 0x96c2#16 = true := by decide
private theorem rvc_1a : isRVC 0x56fd#16 = true := by decide
private theorem rvc_28 : isRVC 0x577d#16 = true := by decide
private theorem rvc_2e : isRVC 0x8082#16 = true := by decide

private theorem not_rvc_00 : isRVC (lHalf 0x00) = false := by decide
private theorem not_rvc_04 : isRVC (lHalf 0x04) = false := by decide
private theorem not_rvc_08 : isRVC (lHalf 0x08) = false := by decide
private theorem not_rvc_0c : isRVC (lHalf 0x0c) = false := by decide
private theorem not_rvc_10 : isRVC (lHalf 0x10) = false := by decide
private theorem not_rvc_16 : isRVC (lHalf 0x16) = false := by decide
private theorem not_rvc_1c : isRVC (lHalf 0x1c) = false := by decide
private theorem not_rvc_20 : isRVC (lHalf 0x20) = false := by decide
private theorem not_rvc_24 : isRVC (lHalf 0x24) = false := by decide
private theorem not_rvc_2a : isRVC (lHalf 0x2a) = false := by decide

/-! ## Decoded Instructions -/

private abbrev i_ld_dur  : instruction := .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i_mulhu   : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 11#5, .Regidx 17#5,
  { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
private abbrev i_mul     : instruction := .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 11#5, .Regidx 13#5,
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i_bne     : instruction := .Make_instruction_B (.BTYPE (14#13, .Regidx 0#5, .Regidx 17#5, .BNE))
private abbrev i_ld_gen  : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i_c_add   : instruction := .Make_instruction_C (.C_ADD (.Regidx 13#5, .Regidx 16#5))
private abbrev i_bgeu1   : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 13#5, .BGEU))
private abbrev i_cli13   : instruction := .Make_instruction_C (.C_LI (63#6, .Regidx 13#5))
private abbrev i_ld_disp : instruction := .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i_add     : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 13#5, .Regidx 14#5, .ADD))
private abbrev i_bgeu2   : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 14#5, .BGEU))
private abbrev i_cli14   : instruction := .Make_instruction_C (.C_LI (63#6, .Regidx 14#5))
private abbrev i_sltu    : instruction := .Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 14#5, .Regidx 10#5, .SLTU))
private abbrev i_jr      : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_dur (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1a053803#32).run m = .ok i_ld_dur m := by
  unfold ext_decode encdec_backwards i_ld_dur
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mulhu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0305b8b3#32).run m = .ok i_mulhu m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x0305b8b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards i_mulhu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mul (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x030586b3#32).run m = .ok i_mul m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x030586b3#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i_mul
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bne (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00089763#32).run m = .ok i_bne m := by
  unfold ext_decode encdec_backwards i_bne
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_gen (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01053803#32).run m = .ok i_ld_gen m := by
  unfold ext_decode encdec_backwards i_ld_gen
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_c_add (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x96c2#16).run m = .ok i_c_add m := by
  unfold ext_decode_compressed i_c_add
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0106f363#32).run m = .ok i_bgeu1 m := by
  unfold ext_decode encdec_backwards i_bgeu1
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x56fd#16).run m = .ok i_cli13 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cli13
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_disp (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x28053803#32).run m = .ok i_ld_disp m := by
  unfold ext_decode encdec_backwards i_ld_disp
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_add (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01068733#32).run m = .ok i_add m := by
  unfold ext_decode encdec_backwards i_add
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01077363#32).run m = .ok i_bgeu2 m := by
  unfold ext_decode encdec_backwards i_bgeu2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x577d#16).run m = .ok i_cli14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cli14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sltu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00c73533#32).run m = .ok i_sltu m := by
  unfold ext_decode encdec_backwards i_sltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_jr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i_jr m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_jr
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ## Pure CPU Step Semantics & `SailWalk` -/

private def instRet (i : instruction) : Bool :=
  match i with
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

private def dataAccessesAt (s : CPU) (i : instruction) : List DataAccess :=
  match i with
  | .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 416#64, 8⟩]
  | .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 16#64, 8⟩]
  | .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 640#64, 8⟩]
  | _ => []

private def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64))
  | .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 11#5, .Regidx 17#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) =>
      cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 16#5).toNat) / 2 ^ 64))
  | .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 11#5, .Regidx 13#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) 13#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64))
  | .Make_instruction_B (.BTYPE (14#13, .Regidx 0#5, .Regidx 17#5, .BNE)) =>
      if s.reg 17#5 ≠ s.reg 0#5 then { s with pc := s.pc + 14#64 } else cpuAdvance s 4
  | .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64))
  | .Make_instruction_C (.C_ADD (.Regidx 13#5, .Regidx 16#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + s.reg 16#5)
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 13#5, .BGEU)) =>
      if (s.reg 16#5).toNat ≤ (s.reg 13#5).toNat then { s with pc := s.pc + 6#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_LI (63#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (BitVec.ofNat 64 (2 ^ 64 - 1))
  | .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 640#64))
  | .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 13#5, .Regidx 14#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 14#5 (s.reg 13#5 + s.reg 16#5)
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 14#5, .BGEU)) =>
      if (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat then { s with pc := s.pc + 6#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_LI (63#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (BitVec.ofNat 64 (2 ^ 64 - 1))
  | .Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 14#5, .Regidx 10#5, .SLTU)) =>
      cpuPut (cpuAdvance s 4) 10#5 (if (s.reg 14#5).toNat < (s.reg 12#5).toNat then 1#64 else 0#64)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_ld_dur (s : CPU) :
    cpuStep s i_ld_dur = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64)) := rfl
private theorem cpuStep_mulhu (s : CPU) :
    cpuStep s i_mulhu = cpuPut (cpuAdvance s 4) 17#5
      (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 16#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_mul (s : CPU) :
    cpuStep s i_mul = cpuPut (cpuAdvance s 4) 13#5
      (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_bne (s : CPU) :
    cpuStep s i_bne =
      if s.reg 17#5 ≠ s.reg 0#5 then { s with pc := s.pc + 14#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_ld_gen (s : CPU) :
    cpuStep s i_ld_gen = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64)) := rfl
private theorem cpuStep_c_add (s : CPU) :
    cpuStep s i_c_add = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + s.reg 16#5) := rfl
private theorem cpuStep_bgeu1 (s : CPU) :
    cpuStep s i_bgeu1 =
      if (s.reg 16#5).toNat ≤ (s.reg 13#5).toNat then { s with pc := s.pc + 6#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_cli13 (s : CPU) :
    cpuStep s i_cli13 = cpuPut (cpuAdvance s 2) 13#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := rfl
private theorem cpuStep_ld_disp (s : CPU) :
    cpuStep s i_ld_disp = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 640#64)) := rfl
private theorem cpuStep_add (s : CPU) :
    cpuStep s i_add = cpuPut (cpuAdvance s 4) 14#5 (s.reg 13#5 + s.reg 16#5) := rfl
private theorem cpuStep_bgeu2 (s : CPU) :
    cpuStep s i_bgeu2 =
      if (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat then { s with pc := s.pc + 6#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_cli14 (s : CPU) :
    cpuStep s i_cli14 = cpuPut (cpuAdvance s 2) 14#5 (BitVec.ofNat 64 (2 ^ 64 - 1)) := rfl
private theorem cpuStep_sltu (s : CPU) :
    cpuStep s i_sltu =
      cpuPut (cpuAdvance s 4) 10#5 (if (s.reg 14#5).toNat < (s.reg 12#5).toNat then 1#64 else 0#64) := rfl
private theorem cpuStep_jr (s : CPU) :
    cpuStep s i_jr = { s with pc := s.reg 1#5 } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) (_v : Variant) : Prop :=
  e.textBytes = 48 ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base 48 ∧ e.base.toNat % 4 = 0 ∧
    (∀ i < 48, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)) ∧
  e.imageRead = (∀ p, Within e.base.toNat 48 p → e.canRead p 1 = true) ∧
  (∀ p, e.canRead p 1 = true → RAMWindow p 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ### Arithmetic & Fetch Helpers -/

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
  have hnonneg : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) :=
    Int.emod_nonneg _ (by decide)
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
  have hle : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hprod : x * y < 2 ^ 64 * 2 ^ 64 := by omega
  have hq : (x * y) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  constructor
  · intro h
    have hnat : (BitVec.ofNat 64 ((x * y) / 2 ^ 64)).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] at hnat
    rcases Nat.lt_or_ge (x * y) (2 ^ 64) with hlt | hge
    · exact hlt
    · have : 1 ≤ (x * y) / 2 ^ 64 := Nat.div_pos hge (by decide)
      omega
  · intro hlt
    rw [Nat.div_eq_of_lt hlt]

private theorem img_read2 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < 48, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 2 ≤ 48) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf off := by
  simp only [readValue, readValue.eq_1, lHalf]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h1, himg (off + 1) (by omega), himg off (by omega)]

private theorem img_read4 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < 48, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 4 ≤ 48) :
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

private theorem fetch_map_48 {canRead : Addr → Nat → Bool}
    (base : Addr) (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hwin : RAMWindow base 48) (off k : Nat) (hk : off + k ≤ 48) :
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

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 48)
    (off : Nat) (hoff : off < 48) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

private theorem pc_add_off {base : Addr} (_hwin : RAMWindow base 48)
    {off k : Nat} (_hk : off + k ≤ 48) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem pc_aligned4_imp {base : Addr} (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 48)
    {off : Nat} (hoff : off < 48) (hal : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true) :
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

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

private theorem lp64dPreserved_ne_10 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 10#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_13 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 13#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_14 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 14#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_16 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 16#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_17 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 17#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_0 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 0#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-! ### Store Readability Helpers -/

private theorem field_perm {canReadFn : Addr → Bool} {m : Lantern.Reference.Memory} {x : Args}
    (ent : spec.entry m x)
    (hread : ∀ p, spec.readable m x p → canReadFn p = true)
    (off : Nat) (hoff : off + 8 ≤ STORE_FIXED) :
    ∀ j < 8, canReadFn (addr (x.store + off) + BitVec.ofNat 64 j) = true := by
  intro j hj
  have hfit : Fits x.store STORE_FIXED := ent.2.1
  have hso : x.store + off < 2 ^ 64 := by unfold Fits at hfit; omega
  have hj64 : j < 2 ^ 64 := by omega
  have hsum : x.store + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  have haddr : addr (x.store + off) + BitVec.ofNat 64 j = addr (x.store + off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hso, Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt hsum]
  rw [haddr]
  apply hread
  change Within x.store STORE_FIXED (addr (x.store + off + j))
  unfold Within
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  omega

/-! ### Opaque Per-Instruction Step Lemmas -/

private theorem step_ld_field {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 48) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : lWord off = w) (hrvc : isRVC (lHalf off) = false)
    (imm : BitVec 12) (inst : instruction)
    (hinst : inst = .Make_instruction_L (.LOAD (imm, .Regidx 10#5, .Regidx 16#5, false, 8)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (fld : Nat) (hfld_fit : Fits fld 8) (hfld_al : fld % 8 = 0)
    (hstore_eq : s.reg 10#5 + imm.signExtend 64 = addr fld)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hperm : ∀ j < 8, canRead (addr fld + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (addr fld))) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff4
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin off 4 hoff4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fetch_map_48 base himgRead hwin (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = w := by
    rw [hpc, img_read4 himg off hoff4, hw]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega), hrvc]
  have hfld_lt : fld < 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have hfld_add8 : fld + 8 ≤ 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have had_lt : (addr fld).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_add8
  have hwin_fld : RAMWindow (s.reg 10#5 + imm.signExtend 64) 8 := by
    rw [hstore_eq]; exact ramWindow8_of had_lt hrw hperm
  have hal_fld : (s.reg 10#5 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [hstore_eq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_al
  have hspan_fld : canReadSpan canRead (s.reg 10#5 + imm.signExtend 64) 8 = true := by
    rw [hstore_eq]; exact canReadSpan_of 8 hperm
  have hret := retire_gpr m s hagree hboard 4 inst 16#5 (read64Mem s.mem (addr fld)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s 10#5 16#5 imm
      hbd hrg hrm hwin_fld hal_fld hspan_fld
    rw [hinst]
    simpa [hstore_eq] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b w hread4 hnotrvc inst hdec hm', hb', hag'⟩

private theorem step_mulhu {canRead : Addr → Nat → Bool}
    (m1 : SailMachine) (s1 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m1 s1) (hboard : ScalarBoard m1)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s1.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s1.pc = base + BitVec.ofNat 64 4) :
    ∃ m2, stepScalar.run m1 = .ok (some i_mulhu) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 i_mulhu) := by
  have hpc_m2 : s1.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 4 (by decide) (by decide)
  have hwin4 : RAMWindow s1.pc 4 := by rw [hpc]; exact hwin.offset (k := 4) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan canRead s1.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 4 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead s1.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 4 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead (s1.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin 6 2 (by decide)
  have hread4 : readValue s1.mem s1.pc 4 = 0x0305b8b3#32 := by rw [hpc, img_read4 himg 4 (by decide), lw_04]
  have hnotrvc : isRVC (readValue s1.mem s1.pc 2) = false := by rw [hpc, img_read2 himg 4 (by decide), not_rvc_04]
  have hdec := dec_mulhu m1 hboard
  have hret := retire_gpr m1 s1 hagree hboard 4 i_mulhu 17#5
    (BitVec.ofNat 64 (((s1.reg 11#5).toNat * (s1.reg 16#5).toNat) / 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s1 4).pc
      have hexec := exec_MUL_run (setNextPC m1 (cpuAdvance s1 4).pc) s1 hrg 16#5 11#5 17#5
        { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
      simpa [i_mulhu, mult_unsigned_high] using hexec)
  obtain ⟨m2, hm2, hb2, hag2⟩ := hret
  refine ⟨m2, stepScalar_base m1 m2 s1 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x0305b8b3#32 hread4 hnotrvc i_mulhu hdec hm2, hb2, ?_⟩
  rw [cpuStep_mulhu]; exact hag2

private theorem step_mul {canRead : Addr → Nat → Bool}
    (m2 : SailMachine) (s2 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m2 s2) (hboard : ScalarBoard m2)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s2.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s2.pc = base + BitVec.ofNat 64 8) :
    ∃ m3, stepScalar.run m2 = .ok (some i_mul) m3 ∧
      ScalarBoard m3 ∧ StateAgrees canRead m3 (cpuStep s2 i_mul) := by
  have hpc_m2 : s2.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 8 (by decide) (by decide)
  have hwin4 : RAMWindow s2.pc 4 := by rw [hpc]; exact hwin.offset (k := 8) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan canRead s2.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 8 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead s2.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 8 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead (s2.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin 10 2 (by decide)
  have hread4 : readValue s2.mem s2.pc 4 = 0x030586b3#32 := by rw [hpc, img_read4 himg 8 (by decide), lw_08]
  have hnotrvc : isRVC (readValue s2.mem s2.pc 2) = false := by rw [hpc, img_read2 himg 8 (by decide), not_rvc_08]
  have hdec := dec_mul m2 hboard
  have hret := retire_gpr m2 s2 hagree hboard 4 i_mul 13#5
    (BitVec.ofNat 64 (((s2.reg 11#5).toNat * (s2.reg 16#5).toNat) % 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s2 4).pc
      have hexec := exec_MUL_run (setNextPC m2 (cpuAdvance s2 4).pc) s2 hrg 16#5 11#5 13#5
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
      simpa [i_mul, mult_signed_low] using hexec)
  obtain ⟨m3, hm3, hb3, hag3⟩ := hret
  refine ⟨m3, stepScalar_base m2 m3 s2 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x030586b3#32 hread4 hnotrvc i_mul hdec hm3, hb3, ?_⟩
  rw [cpuStep_mul]; exact hag3

private theorem step_bne {canRead : Addr → Nat → Bool}
    (m3 : SailMachine) (s3 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m3 s3) (hboard : ScalarBoard m3)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s3.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s3.pc = base + BitVec.ofNat 64 12) :
    ∃ m4, stepScalar.run m3 = .ok (some i_bne) m4 ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 (cpuStep s3 i_bne) := by
  have hpc_m2 : s3.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 12 (by decide) (by decide)
  have hwin4 : RAMWindow s3.pc 4 := by rw [hpc]; exact hwin.offset (k := 12) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 12 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 12 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead (s3.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin 14 2 (by decide)
  have hread4 : readValue s3.mem s3.pc 4 = 0x00089763#32 := by rw [hpc, img_read4 himg 12 (by decide), lw_0c]
  have hnotrvc : isRVC (readValue s3.mem s3.pc 2) = false := by rw [hpc, img_read2 himg 12 (by decide), not_rvc_0c]
  have hdec := dec_bne m3 hboard
  have himm : ((14#13 : BitVec 13).signExtend 64) = 14#64 := by decide
  have himm2 : ((14#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m3 s3 hagree hboard 4 i_bne (decide (s3.reg 17#5 ≠ s3.reg 0#5)) (s3.pc + 14#64) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m3 (cpuAdvance s3 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s3 4).pc
    have hexec := run_BTYPE_BNE (setNextPC m3 (cpuAdvance s3 4).pc) s3 hrg hbd 17#5 0#5 14#13 himm2 hpc_m2
    simpa [i_bne, himm] using hexec)
  obtain ⟨m4, hm4, hb4, hag4⟩ := hret
  refine ⟨m4, stepScalar_base m3 m4 s3 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00089763#32 hread4 hnotrvc i_bne hdec hm4, hb4, ?_⟩
  rw [cpuStep_bne]
  by_cases hc : s3.reg 17#5 ≠ s3.reg 0#5
  · simp only [decide_eq_true hc, ↓reduceIte] at hag4
    simp only [eq_true hc, ↓reduceIte]
    exact hag4
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag4
    simp only [eq_false hc, ↓reduceIte]
    exact hag4

private theorem step_c_add {canRead : Addr → Nat → Bool}
    (m5 : SailMachine) (s5 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m5 s5) (hboard : ScalarBoard m5)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s5.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s5.pc = base + BitVec.ofNat 64 20) :
    ∃ m6, stepScalar.run m5 = .ok (some i_c_add) m6 ∧
      ScalarBoard m6 ∧ StateAgrees canRead m6 (cpuStep s5 i_c_add) := by
  have hpc_m2 : s5.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 20 (by decide) (by decide)
  have hwin2 : RAMWindow s5.pc 2 := by rw [hpc]; exact hwin.offset (k := 20) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → RAMWindow s5.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 20) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = false → canReadSpan canRead s5.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 20 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → canReadSpan canRead s5.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 20 4 (by decide)
  have hread2 : readValue s5.mem s5.pc 2 = 0x96c2#16 := by rw [hpc, img_read2 himg 20 (by decide), lh_14]
  have hdec := dec_c_add m5 hboard
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 13#5, .Regidx 13#5, .ADD))
  have hret := retire_gpr_expanded m5 s5 hagree hboard 2 i_c_add exp 13#5 (s5.reg 13#5 + s5.reg 16#5) rfl (by
    have hrg := hagree.regs.next (cpuAdvance s5 2).pc
    have hexec := exec_RTYPE (setNextPC m5 (cpuAdvance s5 2).pc) s5 hrg 16#5 13#5 13#5 .ADD
    simpa [exp] using hexec)
  obtain ⟨m6, hm6, hb6, hag6⟩ := hret
  refine ⟨m6, stepScalar_rvc m5 m6 s5 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x96c2#16 hread2 rvc_14 i_c_add hdec hm6, hb6, ?_⟩
  rw [cpuStep_c_add]; exact hag6

private theorem step_bgeu1 {canRead : Addr → Nat → Bool}
    (m6 : SailMachine) (s6 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m6 s6) (hboard : ScalarBoard m6)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s6.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s6.pc = base + BitVec.ofNat 64 22) :
    ∃ m7, stepScalar.run m6 = .ok (some i_bgeu1) m7 ∧
      ScalarBoard m7 ∧ StateAgrees canRead m7 (cpuStep s6 i_bgeu1) := by
  have hpc_m2 : s6.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 22 (by decide) (by decide)
  have hwin4 : RAMWindow s6.pc 4 := by rw [hpc]; exact hwin.offset (k := 22) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = true → canReadSpan canRead s6.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 22 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s6.pc) 4 = false → canReadSpan canRead s6.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 22 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s6.pc) 4 = false → canReadSpan canRead (s6.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin 24 2 (by decide)
  have hread4 : readValue s6.mem s6.pc 4 = 0x0106f363#32 := by rw [hpc, img_read4 himg 22 (by decide), lw_16]
  have hnotrvc : isRVC (readValue s6.mem s6.pc 2) = false := by rw [hpc, img_read2 himg 22 (by decide), not_rvc_16]
  have hdec := dec_bgeu1 m6 hboard
  have himm : ((6#13 : BitVec 13).signExtend 64) = 6#64 := by decide
  have himm2 : ((6#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m6 s6 hagree hboard 4 i_bgeu1
    (decide ((s6.reg 16#5).toNat ≤ (s6.reg 13#5).toNat)) (s6.pc + 6#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m6 (cpuAdvance s6 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s6 4).pc
      have hexec := run_BTYPE_BGEU (setNextPC m6 (cpuAdvance s6 4).pc) s6 hrg hbd 13#5 16#5 6#13 himm2 hpc_m2
      simpa [i_bgeu1, himm] using hexec)
  obtain ⟨m7, hm7, hb7, hag7⟩ := hret
  refine ⟨m7, stepScalar_base m6 m7 s6 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x0106f363#32 hread4 hnotrvc i_bgeu1 hdec hm7, hb7, ?_⟩
  rw [cpuStep_bgeu1]
  by_cases hc : (s6.reg 16#5).toNat ≤ (s6.reg 13#5).toNat
  · simp only [decide_eq_true hc, ↓reduceIte] at hag7
    simp only [hc, ↓reduceIte]
    exact hag7
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag7
    simp only [hc, ↓reduceIte]
    exact hag7

private theorem step_cli13 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 26) :
    ∃ m', stepScalar.run m = .ok (some i_cli13) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_cli13) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 26 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 26) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 26) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 26 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 26 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x56fd#16 := by rw [hpc, img_read2 himg 26 (by decide), lh_1a]
  have hdec := dec_cli13 m hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((63#6 : BitVec 6).signExtend 12, zreg, .Regidx 13#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i_cli13 exp 13#5 (BitVec.ofNat 64 (2 ^ 64 - 1))
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        ((63#6 : BitVec 6).signExtend 12) 0#5 13#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, show ((63#6 : BitVec 6).signExtend 12).signExtend 64 = BitVec.ofNat 64 (2 ^ 64 - 1) from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x56fd#16 hread2 rvc_1a i_cli13 hdec hm', hb', ?_⟩
  rw [cpuStep_cli13]; exact hag'

private theorem step_add {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 32) :
    ∃ m', stepScalar.run m = .ok (some i_add) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_add) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 32 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 32) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 32 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 32 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin 34 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x01068733#32 := by rw [hpc, img_read4 himg 32 (by decide), lw_20]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 32 (by decide), not_rvc_20]
  have hdec := dec_add m hboard
  have hret := retire_gpr m s hagree hboard 4 i_add 14#5 (s.reg 13#5 + s.reg 16#5) (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s hrg 16#5 13#5 14#5 .ADD
    simpa [i_add] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x01068733#32 hread4 hnotrvc i_add hdec hm', hb', ?_⟩
  rw [cpuStep_add]; exact hag'

private theorem step_bgeu2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 36) :
    ∃ m', stepScalar.run m = .ok (some i_bgeu2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_bgeu2) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 36 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 36) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 36 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 36 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin 38 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x01077363#32 := by rw [hpc, img_read4 himg 36 (by decide), lw_24]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 36 (by decide), not_rvc_24]
  have hdec := dec_bgeu2 m hboard
  have himm : ((6#13 : BitVec 13).signExtend 64) = 6#64 := by decide
  have himm2 : ((6#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch m s hagree hboard 4 i_bgeu2
    (decide ((s.reg 16#5).toNat ≤ (s.reg 14#5).toNat)) (s.pc + 6#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 14#5 16#5 6#13 himm2 hpc_m2
      simpa [i_bgeu2, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x01077363#32 hread4 hnotrvc i_bgeu2 hdec hm', hb', ?_⟩
  rw [cpuStep_bgeu2]
  by_cases hc : (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]
    exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]
    exact hag'

private theorem step_cli14 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 40) :
    ∃ m', stepScalar.run m = .ok (some i_cli14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_cli14) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 40 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 40) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 40) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 40 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 40 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x577d#16 := by rw [hpc, img_read2 himg 40 (by decide), lh_28]
  have hdec := dec_cli14 m hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((63#6 : BitVec 6).signExtend 12, zreg, .Regidx 14#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i_cli14 exp 14#5 (BitVec.ofNat 64 (2 ^ 64 - 1))
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        ((63#6 : BitVec 6).signExtend 12) 0#5 14#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, show ((63#6 : BitVec 6).signExtend 12).signExtend 64 = BitVec.ofNat 64 (2 ^ 64 - 1) from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x577d#16 hread2 rvc_28 i_cli14 hdec hm', hb', ?_⟩
  rw [cpuStep_cli14]; exact hag'

private theorem step_sltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 42) :
    ∃ m', stepScalar.run m = .ok (some i_sltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_sltu) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 42 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 42) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 42 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 42 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin 44 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00c73533#32 := by rw [hpc, img_read4 himg 42 (by decide), lw_2a]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 42 (by decide), not_rvc_2a]
  have hdec := dec_sltu m hboard
  have hret := retire_gpr m s hagree hboard 4 i_sltu 10#5
    (if (s.reg 14#5).toNat < (s.reg 12#5).toNat then 1#64 else 0#64) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s hrg 12#5 14#5 10#5 .SLTU
      simpa [i_sltu, BitVec.ult_eq_decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00c73533#32 hread4 hnotrvc i_sltu hdec hm', hb', ?_⟩
  rw [cpuStep_sltu]; exact hag'

private theorem step_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 46)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i_jr) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_jr) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 46 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 46) (size := 2) (by decide)
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    by_cases hal : is_aligned_vaddr (.Virtaddr s.pc) 4 = true
    · rw [hpc] at hal
      have := pc_aligned4_imp hba hwin (off := 46) (by decide) hal
      omega
    · exact Bool.eq_false_iff.mpr hal
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    rw [hnot4] at h; cases h
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_48 base himgRead hwin 46 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    rw [hnot4] at h; cases h
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by rw [hpc, img_read2 himg 46 (by decide), lh_2e]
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
    0x8082#16 hread2 rvc_2e i_jr hdec hm', hb', ?_⟩
  rw [cpuStep_jr]; exact hag'

/-! ### Phase Lemmas (`slotTime` phase and `disparity + tail` phase) -/

private theorem slotTime_exec
    (e : Env) (m : Lantern.Reference.Memory) (x : Args)
    (ent : spec.entry m x)
    (adm : Admissible (argsList x) (spec.stackBound .riscv64 m x)
      (spec.readable m x) (spec.writable m x) e m)
    (hwin : RAMWindow e.base 48) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < 48, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within e.base.toNat 48 q → e.canRead q 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (heoff : e.entryOffset = 0)
    (hboard : ScalarBoard e.sail)
    (hagree : StateAgrees e.canRead e.sail e.cpu) :
    let dur := u64At m (x.store + STORE_SLOT_DURATION_MS)
    let gen := u64At m (x.store + STORE_GENESIS_TIME_MS)
    let slotTime := min (x.slot * dur + gen) (2 ^ 64 - 1)
    ∃ m4 s4 seg1,
      s4.pc = e.base + BitVec.ofNat 64 28 ∧
      s4.mem = e.cpu.mem ∧
      s4.reg 10#5 = addr x.store ∧
      s4.reg 12#5 = addr x.current_time_ms ∧
      s4.reg 13#5 = BitVec.ofNat 64 slotTime ∧
      s4.reg 1#5 = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ ev ∈ seg1, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) ∧
      seg1.flatMap Event.accesses =
        (if x.slot * dur < 2 ^ 64 then
           [⟨false, addr (x.store + STORE_SLOT_DURATION_MS), 8⟩,
            ⟨false, addr (x.store + STORE_GENESIS_TIME_MS), 8⟩]
         else
           [⟨false, addr (x.store + STORE_SLOT_DURATION_MS), 8⟩]) ∧
      seg1.length = (if x.slot * dur < 2 ^ 64 then if x.slot * dur + gen < 2 ^ 64 then 7 else 8 else 5) ∧
      ScalarBoard m4 ∧
      StateAgrees e.canRead m4 s4 ∧
      (∀ ms ss evs, SailWalk e.canRead m4 s4 ms ss evs →
        SailWalk e.canRead e.sail e.cpu ms ss (seg1 ++ evs)) := by
  intro dur gen slotTime
  have hfit : Fits x.store STORE_FIXED := ent.2.1
  have hfit_nat : x.store + STORE_FIXED ≤ 2 ^ 64 := hfit
  have hstore_bound : STORE_FIXED = 2224 := rfl
  have hdur_off : STORE_SLOT_DURATION_MS = 416 := rfl
  have hgen_off : STORE_GENESIS_TIME_MS = 16 := rfl
  have hal_store : x.store % 8 = 0 := ent.1
  have hslot_lt : x.slot < 2 ^ 64 := ent.2.2.1
  have hdur_lt : dur < 2 ^ 64 := SailData.Mem.u64At_lt m _
  have hgen_lt : gen < 2 ^ 64 := SailData.Mem.u64At_lt m _
  have hdur_fit : Fits (x.store + STORE_SLOT_DURATION_MS) 8 := by unfold Fits; omega
  have hgen_fit : Fits (x.store + STORE_GENESIS_TIME_MS) 8 := by unfold Fits; omega
  have hdur_al : (x.store + STORE_SLOT_DURATION_MS) % 8 = 0 := by omega
  have hgen_al : (x.store + STORE_GENESIS_TIME_MS) % 8 = 0 := by omega
  have harg0 := adm.argRegs 0 (by simp [argsList])
  have harg1 := adm.argRegs 1 (by simp [argsList])
  have harg2 := adm.argRegs 2 (by simp [argsList])
  have ha0 : e.cpu.reg 10#5 = addr x.store := by simpa [argsList, addr] using harg0
  have ha1 : e.cpu.reg 11#5 = addr x.slot := by simpa [argsList, addr] using harg1
  have ha2 : e.cpu.reg 12#5 = addr x.current_time_ms := by simpa [argsList, addr] using harg2
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [adm.pc, heoff]
  have hdur_perm : ∀ j < 8, e.canRead (addr (x.store + STORE_SLOT_DURATION_MS) + BitVec.ofNat 64 j) 1 = true :=
    field_perm (canReadFn := (e.canRead · 1)) ent adm.readPerm STORE_SLOT_DURATION_MS (by omega)
  have hgen_perm : ∀ j < 8, e.canRead (addr (x.store + STORE_GENESIS_TIME_MS) + BitVec.ofNat 64 j) 1 = true :=
    field_perm (canReadFn := (e.canRead · 1)) ent adm.readPerm STORE_GENESIS_TIME_MS (by omega)
  have hadd_dur : e.cpu.reg 10#5 + (416#12 : BitVec 12).signExtend 64 = addr (x.store + STORE_SLOT_DURATION_MS) := by
    rw [ha0, show (416#12 : BitVec 12).signExtend 64 = 416#64 from by decide, hdur_off]
    exact addr_add_nat x.store 416 (by omega)
  have hadd_dur' : e.cpu.reg 10#5 + 416#64 = addr (x.store + STORE_SLOT_DURATION_MS) := by
    simpa [show (416#12 : BitVec 12).signExtend 64 = 416#64 from by decide] using hadd_dur
  have hread_dur : read64Mem e.cpu.mem (addr (x.store + STORE_SLOT_DURATION_MS)) = BitVec.ofNat 64 dur := by
    have hmem : ∀ p, e.cpu.mem p = m p := adm.memory
    rw [show read64Mem e.cpu.mem (addr (x.store + STORE_SLOT_DURATION_MS)) =
        read64Mem m (addr (x.store + STORE_SLOT_DURATION_MS)) from by
      congr 1; funext p; exact hmem p]
    exact read64Mem_eq_ofNat_u64At m _ hdur_fit
  -- Step 0: ld a6, 416(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_ld_field e.sail e.cpu e.base 0 (by decide) (by decide)
    0x1a053803#32 lw_00 not_rvc_00 416#12 i_ld_dur rfl (dec_ld_dur e.sail hboard)
    (x.store + STORE_SLOT_DURATION_MS) hdur_fit hdur_al hadd_dur
    hagree hboard hwin hba himg himgRead hrw hpc0 hdur_perm
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cpuPut (cpuAdvance e.cpu 4) 16#5 (read64Mem e.cpu.mem (addr (x.store + STORE_SLOT_DURATION_MS))) := ⟨_, rfl⟩
  have hs1_step : s1 = cpuStep e.cpu i_ld_dur := by rw [hs1, cpuStep_ld_dur, hadd_dur']
  have hs1' : s1 = cpuPut (cpuAdvance e.cpu 4) 16#5 (BitVec.ofNat 64 dur) := by rw [hs1, hread_dur]
  have hag1' : StateAgrees e.canRead m1 s1 := hs1 ▸ hag1
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 4 := by rw [hs1, cpuPut_pc, cpuAdvance_pc, hpc0]; exact pc_add_off hwin (by decide)
  have himg1 : ∀ i < 48, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by
    rw [hs1, cpuPut_mem, cpuAdvance_mem]; exact himg i hi
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuPut_mem, cpuAdvance_mem]
  have hs1_a0 : s1.reg 10#5 = addr x.store := by rw [hs1', cpuPut_reg]; simp [ha0]
  have hs1_a1 : s1.reg 11#5 = addr x.slot := by rw [hs1', cpuPut_reg]; simp [ha1]
  have hs1_a2 : s1.reg 12#5 = addr x.current_time_ms := by rw [hs1', cpuPut_reg]; simp [ha2]
  have hs1_a6 : s1.reg 16#5 = BitVec.ofNat 64 dur := by rw [hs1', cpuPut_reg]; simp
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1', cpuPut_reg]; simp
  -- Step 1: mulhu a7, a1, a6
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_mulhu m1 s1 e.base hag1' hb1 hwin hba himg1 himgRead hpc1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cpuStep s1 i_mulhu := ⟨_, rfl⟩
  have hag2' : StateAgrees e.canRead m2 s2 := hs2 ▸ hag2
  have hpc2 : s2.pc = e.base + BitVec.ofNat 64 8 := by rw [hs2, cpuStep_mulhu, cpuPut_pc, cpuAdvance_pc, hpc1]; exact pc_add_off hwin (by decide)
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_mulhu, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have himg2 : ∀ i < 48, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs2_mem]; exact himg i hi
  have hs2_a0 : s2.reg 10#5 = addr x.store := by rw [hs2, cpuStep_mulhu, cpuPut_reg]; simp [hs1_a0]
  have hs2_a1 : s2.reg 11#5 = addr x.slot := by rw [hs2, cpuStep_mulhu, cpuPut_reg]; simp [hs1_a1]
  have hs2_a2 : s2.reg 12#5 = addr x.current_time_ms := by rw [hs2, cpuStep_mulhu, cpuPut_reg]; simp [hs1_a2]
  have hs2_a6 : s2.reg 16#5 = BitVec.ofNat 64 dur := by rw [hs2, cpuStep_mulhu, cpuPut_reg]; simp [hs1_a6]
  have hs2_a7 : s2.reg 17#5 = BitVec.ofNat 64 ((x.slot * dur) / 2 ^ 64) := by
    rw [hs2, cpuStep_mulhu, cpuPut_reg]; simp [hs1_a1, hs1_a6, addr,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt, Nat.mod_eq_of_lt hdur_lt]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2, cpuStep_mulhu, cpuPut_reg]; simp [hs1_sp]
  -- Step 2: mul a3, a1, a6
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_mul m2 s2 e.base hag2' hb2 hwin hba himg2 himgRead hpc2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cpuStep s2 i_mul := ⟨_, rfl⟩
  have hag3' : StateAgrees e.canRead m3 s3 := hs3 ▸ hag3
  have hpc3 : s3.pc = e.base + BitVec.ofNat 64 12 := by rw [hs3, cpuStep_mul, cpuPut_pc, cpuAdvance_pc, hpc2]; exact pc_add_off hwin (by decide)
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_mul, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have himg3 : ∀ i < 48, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs3_mem]; exact himg i hi
  have hs3_a0 : s3.reg 10#5 = addr x.store := by rw [hs3, cpuStep_mul, cpuPut_reg]; simp [hs2_a0]
  have hs3_a2 : s3.reg 12#5 = addr x.current_time_ms := by rw [hs3, cpuStep_mul, cpuPut_reg]; simp [hs2_a2]
  have hs3_a7 : s3.reg 17#5 = BitVec.ofNat 64 ((x.slot * dur) / 2 ^ 64) := by rw [hs3, cpuStep_mul, cpuPut_reg]; simp [hs2_a7]
  have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 ((x.slot * dur) % 2 ^ 64) := by
    rw [hs3, cpuStep_mul, cpuPut_reg]; simp [hs2_a1, hs2_a6, addr,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt, Nat.mod_eq_of_lt hdur_lt]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3, cpuStep_mul, cpuPut_reg]; simp [hs2_sp]
  -- Step 3: bne a7, zero, +14
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_bne m3 s3 e.base hag3' hb3 hwin hba himg3 himgRead hpc3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cpuStep s3 i_bne := ⟨_, rfl⟩
  have hag4' : StateAgrees e.canRead m4 s4 := hs4 ▸ hag4
  have hs3_r0 : s3.reg 0#5 = 0#64 := rfl
  have hpres3 : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have h0 := lp64dPreserved_ne_0 hr
    rw [hs3, cpuStep_mul, cpuPut_reg]; simp [h0, lp64dPreserved_ne_13 hr]
    rw [hs2, cpuStep_mulhu, cpuPut_reg]; simp [h0, lp64dPreserved_ne_17 hr]
    rw [hs1, cpuPut_reg]; simp [h0, lp64dPreserved_ne_16 hr]
  have hr1_3 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3, cpuStep_mul, cpuPut_reg]; simp
    rw [hs2, cpuStep_mulhu, cpuPut_reg]; simp
    rw [hs1, cpuPut_reg]; simp
  have hev0_acc : dataAccessesAt e.cpu i_ld_dur = [⟨false, addr (x.store + STORE_SLOT_DURATION_MS), 8⟩] := by
    simp [dataAccessesAt, hadd_dur']
  have hev1_acc : dataAccessesAt s1 i_mulhu = [] := rfl
  have hev2_acc : dataAccessesAt s2 i_mul = [] := rfl
  have hev3_acc : dataAccessesAt s3 i_bne = [] := rfl
  by_cases hmul : x.slot * dur < 2 ^ 64
  · -- No mul overflow: fall through to 16
    have ha7_0 : s3.reg 17#5 = 0#64 := by
      rw [hs3_a7]; exact (high_zero_iff x.slot dur hslot_lt hdur_lt).mpr hmul
    have hnot_ne : ¬(s3.reg 17#5 ≠ s3.reg 0#5) := by rw [ha7_0, hs3_r0]; exact fun h => h rfl
    have hs4_eq : s4 = cpuAdvance s3 4 := by rw [hs4, cpuStep_bne]; simp only [hnot_ne, ↓reduceIte]
    have hpc4 : s4.pc = e.base + BitVec.ofNat 64 16 := by rw [hs4_eq, cpuAdvance_pc, hpc3]; exact pc_add_off hwin (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuAdvance_mem, hs3_mem]
    have himg4 : ∀ i < 48, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs4_mem]; exact himg i hi
    have hs4_a0 : s4.reg 10#5 = addr x.store := by rw [hs4_eq, cpuAdvance_reg, hs3_a0]
    have hs4_a2 : s4.reg 12#5 = addr x.current_time_ms := by rw [hs4_eq, cpuAdvance_reg, hs3_a2]
    have hs4_a3 : s4.reg 13#5 = BitVec.ofNat 64 (x.slot * dur) := by
      rw [hs4_eq, cpuAdvance_reg, hs3_a3, Nat.mod_eq_of_lt hmul]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuAdvance_reg, hs3_sp]
    -- Step 4: ld a6, 16(a0)
    have hadd_gen : s4.reg 10#5 + (16#12 : BitVec 12).signExtend 64 = addr (x.store + STORE_GENESIS_TIME_MS) := by
      rw [hs4_a0, show (16#12 : BitVec 12).signExtend 64 = 16#64 from by decide, hgen_off]
      exact addr_add_nat x.store 16 (by omega)
    have hadd_gen' : s4.reg 10#5 + 16#64 = addr (x.store + STORE_GENESIS_TIME_MS) := by
      simpa [show (16#12 : BitVec 12).signExtend 64 = 16#64 from by decide] using hadd_gen
    have hread_gen : read64Mem s4.mem (addr (x.store + STORE_GENESIS_TIME_MS)) = BitVec.ofNat 64 gen := by
      have hmem : ∀ p, s4.mem p = m p := fun p => by rw [hs4_mem]; exact adm.memory p
      rw [show read64Mem s4.mem (addr (x.store + STORE_GENESIS_TIME_MS)) =
          read64Mem m (addr (x.store + STORE_GENESIS_TIME_MS)) from by congr 1; funext p; exact hmem p]
      exact read64Mem_eq_ofNat_u64At m _ hgen_fit
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_ld_field m4 s4 e.base 16 (by decide) (by decide)
      0x01053803#32 lw_10 not_rvc_10 16#12 i_ld_gen rfl (dec_ld_gen m4 hb4)
      (x.store + STORE_GENESIS_TIME_MS) hgen_fit hgen_al hadd_gen
      hag4' hb4 hwin hba himg4 himgRead hrw hpc4 hgen_perm
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuPut (cpuAdvance s4 4) 16#5 (read64Mem s4.mem (addr (x.store + STORE_GENESIS_TIME_MS))) := ⟨_, rfl⟩
    have hs5_step : s5 = cpuStep s4 i_ld_gen := by rw [hs5, cpuStep_ld_gen, hadd_gen']
    have hs5' : s5 = cpuPut (cpuAdvance s4 4) 16#5 (BitVec.ofNat 64 gen) := by rw [hs5, hread_gen]
    have hag5' : StateAgrees e.canRead m5 s5 := hs5 ▸ hag5
    have hpc5 : s5.pc = e.base + BitVec.ofNat 64 20 := by rw [hs5, cpuPut_pc, cpuAdvance_pc, hpc4]; exact pc_add_off hwin (by decide)
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have himg5 : ∀ i < 48, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs5_mem]; exact himg i hi
    have hs5_a0 : s5.reg 10#5 = addr x.store := by rw [hs5', cpuPut_reg]; simp [hs4_a0]
    have hs5_a2 : s5.reg 12#5 = addr x.current_time_ms := by rw [hs5', cpuPut_reg]; simp [hs4_a2]
    have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 (x.slot * dur) := by rw [hs5', cpuPut_reg]; simp [hs4_a3]
    have hs5_a6 : s5.reg 16#5 = BitVec.ofNat 64 gen := by rw [hs5', cpuPut_reg]; simp
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5', cpuPut_reg]; simp [hs4_sp]
    -- Step 5: c.add a3, a6
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_c_add m5 s5 e.base hag5' hb5 hwin hba himg5 himgRead hpc5
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 i_c_add := ⟨_, rfl⟩
    have hag6' : StateAgrees e.canRead m6 s6 := hs6 ▸ hag6
    have hpc6 : s6.pc = e.base + BitVec.ofNat 64 22 := by rw [hs6, cpuStep_c_add, cpuPut_pc, cpuAdvance_pc, hpc5]; exact pc_add_off hwin (by decide)
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, cpuStep_c_add, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have himg6 : ∀ i < 48, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs6_mem]; exact himg i hi
    have hs6_a0 : s6.reg 10#5 = addr x.store := by rw [hs6, cpuStep_c_add, cpuPut_reg]; simp [hs5_a0]
    have hs6_a2 : s6.reg 12#5 = addr x.current_time_ms := by rw [hs6, cpuStep_c_add, cpuPut_reg]; simp [hs5_a2]
    have hs6_a6 : s6.reg 16#5 = BitVec.ofNat 64 gen := by rw [hs6, cpuStep_c_add, cpuPut_reg]; simp [hs5_a6]
    have hs6_a3 : s6.reg 13#5 = BitVec.ofNat 64 (x.slot * dur + gen) := by
      rw [hs6, cpuStep_c_add, cpuPut_reg]; simp only [cpuAdvance_reg, hs5_a3, hs5_a6]
      simp only [↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt hgen_lt]
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6, cpuStep_c_add, cpuPut_reg]; simp [hs5_sp]
    -- Step 6: bgeu a3, a6, +6
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_bgeu1 m6 s6 e.base hag6' hb6 hwin hba himg6 himgRead hpc6
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 i_bgeu1 := ⟨_, rfl⟩
    have hag7' : StateAgrees e.canRead m7 s7 := hs7 ▸ hag7
    have hpres6 : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have h0 := lp64dPreserved_ne_0 hr
      rw [hs6, cpuStep_c_add, cpuPut_reg]; simp [h0, lp64dPreserved_ne_13 hr]
      rw [hs5, cpuPut_reg]; simp [h0, lp64dPreserved_ne_16 hr]
      rw [hs4_eq, cpuAdvance_reg]; exact hpres3 r hr
    have hr1_6 : s6.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs6, cpuStep_c_add, cpuPut_reg]; simp
      rw [hs5, cpuPut_reg]; simp
      rw [hs4_eq, cpuAdvance_reg]; exact hr1_3
    have hev4_acc : dataAccessesAt s4 i_ld_gen = [⟨false, addr (x.store + STORE_GENESIS_TIME_MS), 8⟩] := by
      simp [dataAccessesAt, hadd_gen']
    have hev5_acc : dataAccessesAt s5 i_c_add = [] := rfl
    have hev6_acc : dataAccessesAt s6 i_bgeu1 = [] := rfl
    by_cases hsum : x.slot * dur + gen < 2 ^ 64
    · have hle : (s6.reg 16#5).toNat ≤ (s6.reg 13#5).toNat := by
        rw [hs6_a6, hs6_a3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hgen_lt, Nat.mod_eq_of_lt hsum]
        omega
      have hs7_eq : s7 = { s6 with pc := s6.pc + 6#64 } := by
        rw [hs7, cpuStep_bgeu1]; simp only [hle, ↓reduceIte]
      have hpc7 : s7.pc = e.base + BitVec.ofNat 64 28 := by rw [hs7_eq, hpc6]; exact pc_add_off hwin (by decide)
      have hst : slotTime = x.slot * dur + gen := by simp only [slotTime]; omega
      let seg1 : List Event :=
        [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld_dur, none⟩,
         ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_mulhu, none⟩,
         ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_mul, none⟩,
         ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_bne, none⟩,
         ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_ld_gen, none⟩,
         ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_c_add, none⟩,
         ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_bgeu1, none⟩]
      refine ⟨m7, s7, seg1, hpc7, by rw [hs7_eq]; exact hs6_mem, by rw [hs7_eq]; exact hs6_a0,
        by rw [hs7_eq]; exact hs6_a2, by rw [hs7_eq]; change s6.reg 13#5 = _; rw [hs6_a3, hst], by rw [hs7_eq]; exact hr1_6,
        fun r hr => by rw [hs7_eq]; exact hpres6 r hr, ?_, ?_, ?_, hb7, hag7', ?_⟩
      · intro ev hev
        simp only [seg1, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp]
      · simp [seg1, hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc, hmul]
      · simp [seg1, hmul, hsum]
      · intro ms ss evs hwalk
        refine .step rfl hm1 hs1_step hag1' (.step rfl hm2 hs2 hag2' (.step rfl hm3 hs3 hag3'
          (.step rfl hm4 hs4 hag4' (.step rfl hm5 hs5_step hag5' (.step rfl hm6 hs6 hag6'
          (.step rfl hm7 hs7 hag7' hwalk))))))
    · -- Add overflow at 0x16 -> fall through to 0x1a (c.li a3, -1)
      have hnle : ¬((s6.reg 16#5).toNat ≤ (s6.reg 13#5).toNat) := by
        rw [hs6_a6, hs6_a3, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgen_lt]
        have hlt2 : x.slot * dur + gen < 2 ^ 64 + 2 ^ 64 := by omega
        have hmod : (x.slot * dur + gen) % 2 ^ 64 = x.slot * dur + gen - 2 ^ 64 := by
          have : 2 ^ 64 ≤ x.slot * dur + gen := by omega
          omega
        rw [hmod]
        omega
      have hs7_eq : s7 = cpuAdvance s6 4 := by
        rw [hs7, cpuStep_bgeu1]; simp only [hnle, ↓reduceIte]
      have hpc7 : s7.pc = e.base + BitVec.ofNat 64 26 := by rw [hs7_eq, cpuAdvance_pc, hpc6]; exact pc_add_off hwin (by decide)
      have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, cpuAdvance_mem, hs6_mem]
      have himg7 : ∀ i < 48, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs7_mem]; exact himg i hi
      have hs7_a0 : s7.reg 10#5 = addr x.store := by rw [hs7_eq, cpuAdvance_reg, hs6_a0]
      have hs7_a2 : s7.reg 12#5 = addr x.current_time_ms := by rw [hs7_eq, cpuAdvance_reg, hs6_a2]
      have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq, cpuAdvance_reg, hs6_sp]
      obtain ⟨m8, hm8, hb8, hag8⟩ := step_cli13 m7 s7 e.base hag7' hb7 hwin hba himg7 himgRead hpc7
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 i_cli13 := ⟨_, rfl⟩
      have hag8' : StateAgrees e.canRead m8 s8 := hs8 ▸ hag8
      have hpc8 : s8.pc = e.base + BitVec.ofNat 64 28 := by rw [hs8, cpuStep_cli13, cpuPut_pc, cpuAdvance_pc, hpc7]; exact pc_add_off hwin (by decide)
      have hst : slotTime = 2 ^ 64 - 1 := by simp only [slotTime]; omega
      let seg1 : List Event :=
        [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld_dur, none⟩,
         ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_mulhu, none⟩,
         ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_mul, none⟩,
         ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_bne, none⟩,
         ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_ld_gen, none⟩,
         ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_c_add, none⟩,
         ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_bgeu1, none⟩,
         ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_cli13, none⟩]
      refine ⟨m8, s8, seg1, hpc8, by rw [hs8, cpuStep_cli13, cpuPut_mem, cpuAdvance_mem, hs7_mem],
        by rw [hs8, cpuStep_cli13, cpuPut_reg]; simp [hs7_a0],
        by rw [hs8, cpuStep_cli13, cpuPut_reg]; simp [hs7_a2],
        by rw [hs8, cpuStep_cli13, cpuPut_reg, hst]; simp,
        by rw [hs8, cpuStep_cli13, cpuPut_reg]; simp [hs7_eq, hr1_6],
        fun r hr => by
          have h0 := lp64dPreserved_ne_0 hr
          rw [hs8, cpuStep_cli13, cpuPut_reg]; simp [h0, lp64dPreserved_ne_13 hr, hs7_eq]
          exact hpres6 r hr, ?_, ?_, ?_, hb8, hag8', ?_⟩
      · intro ev hev
        simp only [seg1, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp]
      · simp [seg1, hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc,
          show dataAccessesAt s7 i_cli13 = [] from rfl, hmul]
      · simp [seg1, hmul, hsum]
      · intro ms ss evs hwalk
        refine .step rfl hm1 hs1_step hag1' (.step rfl hm2 hs2 hag2' (.step rfl hm3 hs3 hag3'
          (.step rfl hm4 hs4 hag4' (.step rfl hm5 hs5_step hag5' (.step rfl hm6 hs6 hag6'
          (.step rfl hm7 hs7 hag7' (.step rfl hm8 hs8 hag8' hwalk)))))))
  · -- Mul overflow: jump to 0x1a (26) then c.li a3, -1 -> 28
    have hge : 2 ^ 64 ≤ x.slot * dur := by omega
    have hne0 : s3.reg 17#5 ≠ s3.reg 0#5 := by
      intro heq
      rw [hs3_a7, hs3_r0] at heq
      have := (high_zero_iff x.slot dur hslot_lt hdur_lt).mp heq
      omega
    have hs4_eq : s4 = { s3 with pc := s3.pc + 14#64 } := by
      rw [hs4, cpuStep_bne]; simp only [eq_true hne0, ↓reduceIte]
    have hpc4 : s4.pc = e.base + BitVec.ofNat 64 26 := by rw [hs4_eq, hpc3]; exact pc_add_off hwin (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq]; exact hs3_mem
    have himg4 : ∀ i < 48, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs4_mem]; exact himg i hi
    have hs4_a0 : s4.reg 10#5 = addr x.store := by rw [hs4_eq]; exact hs3_a0
    have hs4_a2 : s4.reg 12#5 = addr x.current_time_ms := by rw [hs4_eq]; exact hs3_a2
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq]; exact hs3_sp
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_cli13 m4 s4 e.base hag4' hb4 hwin hba himg4 himgRead hpc4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuStep s4 i_cli13 := ⟨_, rfl⟩
    have hag5' : StateAgrees e.canRead m5 s5 := hs5 ▸ hag5
    have hpc5 : s5.pc = e.base + BitVec.ofNat 64 28 := by rw [hs5, cpuStep_cli13, cpuPut_pc, cpuAdvance_pc, hpc4]; exact pc_add_off hwin (by decide)
    have hst : slotTime = 2 ^ 64 - 1 := by simp only [slotTime]; omega
    let seg1 : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld_dur, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_mulhu, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_mul, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_bne, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_cli13, none⟩]
    refine ⟨m5, s5, seg1, hpc5, by rw [hs5, cpuStep_cli13, cpuPut_mem, cpuAdvance_mem, hs4_mem],
      by rw [hs5, cpuStep_cli13, cpuPut_reg]; simp [hs4_a0],
      by rw [hs5, cpuStep_cli13, cpuPut_reg]; simp [hs4_a2],
      by rw [hs5, cpuStep_cli13, cpuPut_reg, hst]; simp,
      by rw [hs5, cpuStep_cli13, cpuPut_reg]; simp [hs4_eq]; exact hr1_3,
      fun r hr => by
        have h0 := lp64dPreserved_ne_0 hr
        rw [hs5, cpuStep_cli13, cpuPut_reg]; simp [h0, lp64dPreserved_ne_13 hr, hs4_eq]
        exact hpres3 r hr, ?_, ?_, ?_, hb5, hag5', ?_⟩
    · intro ev hev
      simp only [seg1, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;>
        simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp]
    · simp [seg1, hev0_acc, hev1_acc, hev2_acc, hev3_acc,
        show dataAccessesAt s4 i_cli13 = [] from rfl, hmul]
    · simp [seg1, hmul]
    · intro ms ss evs hwalk
      refine .step rfl hm1 hs1_step hag1' (.step rfl hm2 hs2 hag2' (.step rfl hm3 hs3 hag3'
        (.step rfl hm4 hs4 hag4' (.step rfl hm5 hs5 hag5' hwalk))))

private theorem disp_tail_exec
    (e : Env) (m : Lantern.Reference.Memory) (x : Args)
    (ent : spec.entry m x)
    (adm : Admissible (argsList x) (spec.stackBound .riscv64 m x)
      (spec.readable m x) (spec.writable m x) e m)
    (hwin : RAMWindow e.base 48) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < 48, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within e.base.toNat 48 q → e.canRead q 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (m4 : SailMachine) (s4 : CPU)
    (hboard4 : ScalarBoard m4)
    (hagree4 : StateAgrees e.canRead m4 s4)
    (hpc4 : s4.pc = e.base + BitVec.ofNat 64 28)
    (hmem4 : s4.mem = e.cpu.mem)
    (ha0_4 : s4.reg 10#5 = addr x.store)
    (ha2_4 : s4.reg 12#5 = addr x.current_time_ms)
    (ha3_4 : s4.reg 13#5 = BitVec.ofNat 64 (min (x.slot * u64At m (x.store + STORE_SLOT_DURATION_MS) + u64At m (x.store + STORE_GENESIS_TIME_MS)) (2 ^ 64 - 1)))
    (hra_4 : s4.reg 1#5 = e.cpu.reg 1#5)
    (hpres4 : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    let dur := u64At m (x.store + STORE_SLOT_DURATION_MS)
    let gen := u64At m (x.store + STORE_GENESIS_TIME_MS)
    let disp := u64At m (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)
    let slotTime := min (x.slot * dur + gen) (2 ^ 64 - 1)
    let retVal := if isPastNat m x then 1#64 else 0#64
    ∃ mf sf seg2,
      sf.pc = e.cpu.reg 1#5 ∧
      sf.mem = e.cpu.mem ∧
      sf.reg 10#5 = retVal ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ ev ∈ seg2, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) ∧
      seg2.flatMap Event.accesses = [⟨false, addr (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ∧
      seg2.length = (if slotTime + disp < 2 ^ 64 then 5 else 6) ∧
      SailWalk e.canRead m4 s4 mf sf seg2 := by
  intro dur gen disp slotTime retVal
  have hfit : Fits x.store STORE_FIXED := ent.2.1
  have hfit_nat : x.store + STORE_FIXED ≤ 2 ^ 64 := hfit
  have hstore_bound : STORE_FIXED = 2224 := rfl
  have hdisp_off : STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY = 640 := rfl
  have hal_store : x.store % 8 = 0 := ent.1
  have hcur_lt : x.current_time_ms < 2 ^ 64 := ent.2.2.2
  have hdisp_lt : disp < 2 ^ 64 := SailData.Mem.u64At_lt m _
  have hst_lt : slotTime < 2 ^ 64 := by simp only [slotTime]; omega
  have hdisp_fit : Fits (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by unfold Fits; omega
  have hdisp_al : (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) % 8 = 0 := by omega
  have hdisp_perm : ∀ j < 8, e.canRead (addr (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) + BitVec.ofNat 64 j) 1 = true :=
    field_perm (canReadFn := (e.canRead · 1)) ent adm.readPerm STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY (by omega)
  have hadd_disp : s4.reg 10#5 + (640#12 : BitVec 12).signExtend 64 = addr (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    rw [ha0_4, show (640#12 : BitVec 12).signExtend 64 = 640#64 from by decide, hdisp_off]
    exact addr_add_nat x.store 640 (by omega)
  have hadd_disp' : s4.reg 10#5 + 640#64 = addr (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    simpa [show (640#12 : BitVec 12).signExtend 64 = 640#64 from by decide] using hadd_disp
  have hread_disp : read64Mem s4.mem (addr (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) = BitVec.ofNat 64 disp := by
    have hmem : ∀ p, s4.mem p = m p := fun p => by rw [hmem4]; exact adm.memory p
    rw [show read64Mem s4.mem (addr (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) =
        read64Mem m (addr (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) from by congr 1; funext p; exact hmem p]
    exact read64Mem_eq_ofNat_u64At m _ hdisp_fit
  have himg4 : ∀ i < 48, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hmem4]; exact himg i hi
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := hpres4 2 (by decide)
  -- Step 0 (0x1c = 28): ld a6, 640(a0)
  obtain ⟨m5, hm5, hb5, hag5⟩ := step_ld_field m4 s4 e.base 28 (by decide) (by decide)
    0x28053803#32 lw_1c not_rvc_1c 640#12 i_ld_disp rfl (dec_ld_disp m4 hboard4)
    (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) hdisp_fit hdisp_al hadd_disp
    hagree4 hboard4 hwin hba himg4 himgRead hrw hpc4 hdisp_perm
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cpuPut (cpuAdvance s4 4) 16#5 (read64Mem s4.mem (addr (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY))) := ⟨_, rfl⟩
  have hs5_step : s5 = cpuStep s4 i_ld_disp := by rw [hs5, cpuStep_ld_disp, hadd_disp']
  have hs5' : s5 = cpuPut (cpuAdvance s4 4) 16#5 (BitVec.ofNat 64 disp) := by rw [hs5, hread_disp]
  have hag5' : StateAgrees e.canRead m5 s5 := hs5 ▸ hag5
  have hpc5 : s5.pc = e.base + BitVec.ofNat 64 32 := by rw [hs5, cpuPut_pc, cpuAdvance_pc, hpc4]; exact pc_add_off hwin (by decide)
  have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuPut_mem, cpuAdvance_mem, hmem4]
  have himg5 : ∀ i < 48, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs5_mem]; exact himg i hi
  have hs5_a2 : s5.reg 12#5 = addr x.current_time_ms := by rw [hs5', cpuPut_reg]; simp [ha2_4]
  have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 slotTime := by rw [hs5', cpuPut_reg]; simp; exact ha3_4
  have hs5_a6 : s5.reg 16#5 = BitVec.ofNat 64 disp := by rw [hs5', cpuPut_reg]; simp
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5', cpuPut_reg]; simp [hs4_sp]
  -- Step 1 (0x20 = 32): add a4, a3, a6
  obtain ⟨m6, hm6, hb6, hag6⟩ := step_add m5 s5 e.base hag5' hb5 hwin hba himg5 himgRead hpc5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cpuStep s5 i_add := ⟨_, rfl⟩
  have hag6' : StateAgrees e.canRead m6 s6 := hs6 ▸ hag6
  have hpc6 : s6.pc = e.base + BitVec.ofNat 64 36 := by rw [hs6, cpuStep_add, cpuPut_pc, cpuAdvance_pc, hpc5]; exact pc_add_off hwin (by decide)
  have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, cpuStep_add, cpuPut_mem, cpuAdvance_mem, hs5_mem]
  have himg6 : ∀ i < 48, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs6_mem]; exact himg i hi
  have hs6_a2 : s6.reg 12#5 = addr x.current_time_ms := by rw [hs6, cpuStep_add, cpuPut_reg]; simp [hs5_a2]
  have hs6_a6 : s6.reg 16#5 = BitVec.ofNat 64 disp := by rw [hs6, cpuStep_add, cpuPut_reg]; simp [hs5_a6]
  have hs6_a4 : s6.reg 14#5 = BitVec.ofNat 64 (slotTime + disp) := by
    rw [hs6, cpuStep_add, cpuPut_reg]; simp only [cpuAdvance_reg, hs5_a3, hs5_a6]
    simp only [↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst_lt, Nat.mod_eq_of_lt hdisp_lt]
  have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6, cpuStep_add, cpuPut_reg]; simp [hs5_sp]
  -- Step 2 (0x24 = 36): bgeu a4, a6, +6
  obtain ⟨m7, hm7, hb7, hag7⟩ := step_bgeu2 m6 s6 e.base hag6' hb6 hwin hba himg6 himgRead hpc6
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cpuStep s6 i_bgeu2 := ⟨_, rfl⟩
  have hag7' : StateAgrees e.canRead m7 s7 := hs7 ▸ hag7
  have hpres6 : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have h0 := lp64dPreserved_ne_0 hr
    rw [hs6, cpuStep_add, cpuPut_reg]; simp [h0, lp64dPreserved_ne_14 hr]
    rw [hs5, cpuPut_reg]; simp [h0, lp64dPreserved_ne_16 hr]
    exact hpres4 r hr
  have hr1_6 : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6, cpuStep_add, cpuPut_reg]; simp
    rw [hs5, cpuPut_reg]; simp
    exact hra_4
  have hev0_acc : dataAccessesAt s4 i_ld_disp = [⟨false, addr (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
    simp [dataAccessesAt, hadd_disp']
  have hev1_acc : dataAccessesAt s5 i_add = [] := rfl
  have hev2_acc : dataAccessesAt s6 i_bgeu2 = [] := rfl
  have hret_eq : ∀ tot : Nat, tot = min (x.slot * dur + gen + disp) (2 ^ 64 - 1) →
      (if (BitVec.ofNat 64 tot).toNat < (addr x.current_time_ms).toNat then (1#64 : Addr) else 0#64) = retVal := by
    intro tot htot
    have htot_lt : tot < 2 ^ 64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot_lt, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt]
    have hiff : tot < x.current_time_ms ↔ isPastNat m x = true := by
      unfold isPastNat genesisTimeMs slotDurationMs disparity
      rw [decide_eq_true_iff]
      dsimp only [dur, gen, disp] at htot
      omega
    by_cases hp : isPastNat m x = true
    · have hlt : tot < x.current_time_ms := hiff.mpr hp
      simp [retVal, hlt, hp]
    · have hnlt : ¬(tot < x.current_time_ms) := fun h => hp (hiff.mp h)
      simp [retVal, hnlt, hp]
  by_cases htot : slotTime + disp < 2 ^ 64
  · -- Branch taken to 0x2a (42)
    have hle : (s6.reg 16#5).toNat ≤ (s6.reg 14#5).toNat := by
      rw [hs6_a6, hs6_a4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdisp_lt, Nat.mod_eq_of_lt htot]
      omega
    have hs7_eq : s7 = { s6 with pc := s6.pc + 6#64 } := by
      rw [hs7, cpuStep_bgeu2]; simp only [hle, ↓reduceIte]
    have hpc7 : s7.pc = e.base + BitVec.ofNat 64 42 := by rw [hs7_eq, hpc6]; exact pc_add_off hwin (by decide)
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq]; exact hs6_mem
    have himg7 : ∀ i < 48, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs7_mem]; exact himg i hi
    have hs7_a2 : s7.reg 12#5 = addr x.current_time_ms := by rw [hs7_eq]; exact hs6_a2
    have hs7_a4 : s7.reg 14#5 = BitVec.ofNat 64 (slotTime + disp) := by rw [hs7_eq]; exact hs6_a4
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq]; exact hs6_sp
    -- Step 3 (0x2a = 42): sltu a0, a4, a2
    obtain ⟨m8, hm8, hb8, hag8⟩ := step_sltu m7 s7 e.base hag7' hb7 hwin hba himg7 himgRead hpc7
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 i_sltu := ⟨_, rfl⟩
    have hag8' : StateAgrees e.canRead m8 s8 := hs8 ▸ hag8
    have hpc8 : s8.pc = e.base + BitVec.ofNat 64 46 := by rw [hs8, cpuStep_sltu, cpuPut_pc, cpuAdvance_pc, hpc7]; exact pc_add_off hwin (by decide)
    have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8, cpuStep_sltu, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have himg8 : ∀ i < 48, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs8_mem]; exact himg i hi
    have hs8_r1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs8, cpuStep_sltu, cpuPut_reg]; simp [hs7_eq]; exact hr1_6
    have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8, cpuStep_sltu, cpuPut_reg]; simp [hs7_sp]
    have hra8 : (s8.reg 1#5).toNat % 2 = 0 := by rw [hs8_r1]; exact adm.raEven
    -- Step 4 (0x2e = 46): c.jr ra
    obtain ⟨m9, hm9, _hb9, hag9⟩ := step_jr m8 s8 e.base hag8' hb8 hwin hba himg8 himgRead hpc8 hra8
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 i_jr := ⟨_, rfl⟩
    have hag9' : StateAgrees e.canRead m9 s9 := hs9 ▸ hag9
    have hmin : slotTime + disp = min (x.slot * dur + gen + disp) (2 ^ 64 - 1) := by
      simp only [slotTime] at htot ⊢; omega
    have hs8_a0 : s8.reg 10#5 = retVal := by
      rw [hs8, cpuStep_sltu, cpuPut_reg]; simp only [hs7_a4, hs7_a2, ↓reduceIte]
      exact hret_eq (slotTime + disp) hmin
    let seg2 : List Event :=
      [⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_ld_disp, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_add, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_bgeu2, none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_sltu, none⟩,
       ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_jr, none⟩]
    refine ⟨m9, s9, seg2, by rw [hs9, cpuStep_jr]; exact hs8_r1, by rw [hs9, cpuStep_jr]; exact hs8_mem,
      by rw [hs9, cpuStep_jr]; exact hs8_a0, fun r hr => by
        have h0 := lp64dPreserved_ne_0 hr
        rw [hs9, cpuStep_jr]; change s8.reg (BitVec.ofNat 5 r) = _
        rw [hs8, cpuStep_sltu, cpuPut_reg]; simp [h0, lp64dPreserved_ne_10 hr, hs7_eq]
        exact hpres6 r hr, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [seg2, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;>
        simp [hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp]
    · simp [seg2, hev0_acc, hev1_acc, hev2_acc,
        show dataAccessesAt s7 i_sltu = [] from rfl,
        show dataAccessesAt s8 i_jr = [] from rfl]
    · simp [seg2, htot]
    · exact .step rfl hm5 hs5_step hag5' (.step rfl hm6 hs6 hag6'
        (.step rfl hm7 hs7 hag7' (.step rfl hm8 hs8 hag8'
        (.last rfl hm9 hs9 hag9'))))
  · -- Overflow -> fall through to 0x28 (c.li a4, -1) -> 0x2a -> 0x2e
    have hnle : ¬((s6.reg 16#5).toNat ≤ (s6.reg 14#5).toNat) := by
      rw [hs6_a6, hs6_a4, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdisp_lt]
      have hlt2 : slotTime + disp < 2 ^ 64 + 2 ^ 64 := by omega
      have hmod : (slotTime + disp) % 2 ^ 64 = slotTime + disp - 2 ^ 64 := by
        have : 2 ^ 64 ≤ slotTime + disp := by omega
        omega
      rw [hmod]
      omega
    have hs7_eq : s7 = cpuAdvance s6 4 := by
      rw [hs7, cpuStep_bgeu2]; simp only [hnle, ↓reduceIte]
    have hpc7 : s7.pc = e.base + BitVec.ofNat 64 40 := by rw [hs7_eq, cpuAdvance_pc, hpc6]; exact pc_add_off hwin (by decide)
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, cpuAdvance_mem, hs6_mem]
    have himg7 : ∀ i < 48, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs7_mem]; exact himg i hi
    have hs7_a2 : s7.reg 12#5 = addr x.current_time_ms := by rw [hs7_eq, cpuAdvance_reg, hs6_a2]
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq, cpuAdvance_reg, hs6_sp]
    -- Step 3 (0x28 = 40): c.li a4, -1
    obtain ⟨m8, hm8, hb8, hag8⟩ := step_cli14 m7 s7 e.base hag7' hb7 hwin hba himg7 himgRead hpc7
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cpuStep s7 i_cli14 := ⟨_, rfl⟩
    have hag8' : StateAgrees e.canRead m8 s8 := hs8 ▸ hag8
    have hpc8 : s8.pc = e.base + BitVec.ofNat 64 42 := by rw [hs8, cpuStep_cli14, cpuPut_pc, cpuAdvance_pc, hpc7]; exact pc_add_off hwin (by decide)
    have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8, cpuStep_cli14, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have himg8 : ∀ i < 48, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs8_mem]; exact himg i hi
    have hs8_a2 : s8.reg 12#5 = addr x.current_time_ms := by rw [hs8, cpuStep_cli14, cpuPut_reg]; simp [hs7_a2]
    have hs8_a4 : s8.reg 14#5 = BitVec.ofNat 64 (2 ^ 64 - 1) := by rw [hs8, cpuStep_cli14, cpuPut_reg]; simp
    have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8, cpuStep_cli14, cpuPut_reg]; simp [hs7_sp]
    -- Step 4 (0x2a = 42): sltu a0, a4, a2
    obtain ⟨m9, hm9, hb9, hag9⟩ := step_sltu m8 s8 e.base hag8' hb8 hwin hba himg8 himgRead hpc8
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cpuStep s8 i_sltu := ⟨_, rfl⟩
    have hag9' : StateAgrees e.canRead m9 s9 := hs9 ▸ hag9
    have hpc9 : s9.pc = e.base + BitVec.ofNat 64 46 := by rw [hs9, cpuStep_sltu, cpuPut_pc, cpuAdvance_pc, hpc8]; exact pc_add_off hwin (by decide)
    have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9, cpuStep_sltu, cpuPut_mem, cpuAdvance_mem, hs8_mem]
    have himg9 : ∀ i < 48, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := fun i hi => by rw [hs9_mem]; exact himg i hi
    have hs9_r1 : s9.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs9, cpuStep_sltu, cpuPut_reg]; simp
      rw [hs8, cpuStep_cli14, cpuPut_reg]; simp [hs7_eq]; exact hr1_6
    have hs9_sp : s9.reg 2#5 = e.cpu.reg 2#5 := by rw [hs9, cpuStep_sltu, cpuPut_reg]; simp [hs8_sp]
    have hra9 : (s9.reg 1#5).toNat % 2 = 0 := by rw [hs9_r1]; exact adm.raEven
    -- Step 5 (0x2e = 46): c.jr ra
    obtain ⟨m10, hm10, _hb10, hag10⟩ := step_jr m9 s9 e.base hag9' hb9 hwin hba himg9 himgRead hpc9 hra9
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cpuStep s9 i_jr := ⟨_, rfl⟩
    have hag10' : StateAgrees e.canRead m10 s10 := hs10 ▸ hag10
    have hmin : 2 ^ 64 - 1 = min (x.slot * dur + gen + disp) (2 ^ 64 - 1) := by
      simp only [slotTime] at htot ⊢; omega
    have hs9_a0 : s9.reg 10#5 = retVal := by
      rw [hs9, cpuStep_sltu, cpuPut_reg]; simp only [hs8_a4, hs8_a2, ↓reduceIte]
      exact hret_eq (2 ^ 64 - 1) hmin
    let seg2 : List Event :=
      [⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_ld_disp, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_add, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_bgeu2, none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_cli14, none⟩,
       ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_sltu, none⟩,
       ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_jr, none⟩]
    refine ⟨m10, s10, seg2, by rw [hs10, cpuStep_jr]; exact hs9_r1, by rw [hs10, cpuStep_jr]; exact hs9_mem,
      by rw [hs10, cpuStep_jr]; exact hs9_a0, fun r hr => by
        have h0 := lp64dPreserved_ne_0 hr
        rw [hs10, cpuStep_jr]; change s9.reg (BitVec.ofNat 5 r) = _
        rw [hs9, cpuStep_sltu, cpuPut_reg]; simp [h0, lp64dPreserved_ne_10 hr]
        rw [hs8, cpuStep_cli14, cpuPut_reg]; simp [h0, lp64dPreserved_ne_14 hr, hs7_eq]
        exact hpres6 r hr, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [seg2, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp]
    · simp [seg2, hev0_acc, hev1_acc, hev2_acc,
        show dataAccessesAt s7 i_cli14 = [] from rfl,
        show dataAccessesAt s8 i_sltu = [] from rfl,
        show dataAccessesAt s9 i_jr = [] from rfl]
    · simp [seg2, htot]
    · exact .step rfl hm5 hs5_step hag5' (.step rfl hm6 hs6 hag6'
        (.step rfl hm7 hs7 hag7' (.step rfl hm8 hs8 hag8'
        (.step rfl hm9 hs9 hag9' (.last rfl hm10 hs10 hag10')))))

/-! ### Top-Level Execution, Equality, Public Trace, and Non-Vacuity -/

private theorem within_of_add {base off : Nat} (hoff : off + 8 ≤ 2224) (hfit : Fits (base + off) 8)
    {j : Nat} (hj : j < 8) :
    Within base 2224 (addr (base + off) + BitVec.ofNat 64 j) := by
  have hsum : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  have hbo : base + off < 2 ^ 64 := by unfold Fits at hfit; omega
  have hj64 : j < 2 ^ 64 := by omega
  unfold Within
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hbo, Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt hsum]
  exact ⟨by omega, by omega⟩

private theorem u64At_eq_of_readable_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    {off : Nat} (hoff : off + 8 ≤ STORE_FIXED) (hfit : Fits a.store STORE_FIXED) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hstep : ∀ w k, k + w ≤ 8 → readLE m₁ (a.store + off + k) w = readLE m₂ (a.store + off + k) w := by
    intro w
    induction w with
    | zero => intro k _; rfl
    | succ w ih =>
      intro k hk
      unfold readLE byteAt
      have hwithin : spec.readable m₁ a (addr (a.store + off + k)) := by
        change Within a.store STORE_FIXED (addr (a.store + off + k))
        unfold Within
        unfold Fits at hfit
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.store + off + k < 2 ^ 64)]
        omega
      have hb := hagree _ hwithin
      have htail := ih (k + 1) (by omega)
      rw [show a.store + off + (k + 1) = a.store + off + k + 1 by omega] at htail
      rw [hb, htail]
  exact hstep 8 0 (by omega)

private theorem eval_fn
    (e : Env) (m : Lantern.Reference.Memory) (x : Args)
    (ent : spec.entry m x) (adm : machine.admissible e m x) :
    let dur := u64At m (x.store + STORE_SLOT_DURATION_MS)
    let gen := u64At m (x.store + STORE_GENESIS_TIME_MS)
    let disp := u64At m (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)
    let slotTime := min (x.slot * dur + gen) (2 ^ 64 - 1)
    ∃ f evs,
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      (project e f.cpu evs).status = expectedFlag m x ∧
      (∀ p, (project e f.cpu evs).after p = m p) ∧
      Returned e f ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) ∧
      evs.flatMap Event.accesses =
        (if x.slot * dur < 2 ^ 64 then
           [⟨false, addr (x.store + STORE_SLOT_DURATION_MS), 8⟩,
            ⟨false, addr (x.store + STORE_GENESIS_TIME_MS), 8⟩,
            ⟨false, addr (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩]
         else
           [⟨false, addr (x.store + STORE_SLOT_DURATION_MS), 8⟩,
            ⟨false, addr (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩]) ∧
      evs.length =
        (if x.slot * dur < 2 ^ 64 then if x.slot * dur + gen < 2 ^ 64 then 7 else 8 else 5) +
        (if slotTime + disp < 2 ^ 64 then 5 else 6) := by
  rcases adm with ⟨⟨v, _, htext, heoff, hboard_eq, hview_eq, hplaced_eq, himgRead_eq, hrw, hexec_eq⟩, hadm⟩
  have hboard : ScalarBoard e.sail := hboard_eq ▸ hadm.board
  have hview : StateAgrees e.canRead e.sail e.cpu := hview_eq ▸ hadm.view
  obtain ⟨hwin, hba, himg_raw⟩ := hplaced_eq ▸ hadm.placed
  have himg : ∀ i < 48, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := himg_raw
  have himgRead : ∀ q, Within e.base.toNat 48 q → e.canRead q 1 = true := himgRead_eq ▸ hadm.imageRead
  obtain ⟨m4, s4, seg1, hpc4, hmem4, ha0_4, ha2_4, ha3_4, hra4, hpres4, hev1, hacc1, hlen1, hb4, hag4, hlift⟩ :=
    slotTime_exec e m x ent hadm hwin hba himg himgRead hrw heoff hboard hview
  obtain ⟨mf, sf, seg2, hpcf, hmemf, ha0f, hpresf, hev2, hacc2, hlen2, hwalk2⟩ :=
    disp_tail_exec e m x ent hadm hwin hba himg himgRead hrw m4 s4 hb4 hag4 hpc4 hmem4 ha0_4 ha2_4 ha3_4 hra4 hpres4
  have hwalk : SailWalk e.canRead e.sail e.cpu mf sf (seg1 ++ seg2) := hlift mf sf seg2 hwalk2
  refine ⟨⟨mf, sf⟩, seg1 ++ seg2, ?_, ?_, ?_, ⟨hpcf, hpresf⟩, ?_, ?_, ?_⟩
  · rw [hexec_eq]; exact hwalk
  · dsimp only [project]
    change (sf.reg 10#5).toNat = expectedFlag m x
    rw [ha0f, expectedFlag_eq m x ent.2.2.1 ent.2.2.2]
    by_cases hp : isPastNat m x = true <;> simp [hp]
  · intro p; dsimp only [project]; rw [hmemf]; exact hadm.memory p
  · intro ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact hev1 ev h1
    · exact hev2 ev h2
  · rw [List.flatMap_append, hacc1, hacc2]
    by_cases hm : x.slot * u64At m (x.store + STORE_SLOT_DURATION_MS) < 2 ^ 64 <;> simp [hm]
  · rw [List.length_append, hlen1, hlen2]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m x ent adm
  obtain ⟨f, evs, hex, hstat, hafter, hret, hev, hacc, hlen⟩ := eval_fn e m x ent adm
  obtain ⟨_v, _hv, _ht, _ho, _hb, _hv2, _hp, _hi, _hrw, hexec_eq⟩ := adm.1
  have hfit : Fits x.store STORE_FIXED := ent.2.1
  have hfit_nat : x.store + STORE_FIXED ≤ 2 ^ 64 := hfit
  have hstore_bound : STORE_FIXED = 2224 := rfl
  have hdur_off : STORE_SLOT_DURATION_MS = 416 := rfl
  have hgen_off : STORE_GENESIS_TIME_MS = 16 := rfl
  have hdisp_off : STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY = 640 := rfl
  have hdur_fit : Fits (x.store + STORE_SLOT_DURATION_MS) 8 := by unfold Fits; omega
  have hgen_fit : Fits (x.store + STORE_GENESIS_TIME_MS) 8 := by unfold Fits; omega
  have hdisp_fit : Fits (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by unfold Fits; omega
  have hwr : dataBytes e true evs = [] := by
    dsimp only [dataBytes]
    rw [hacc]
    split <;> rfl
  have hrd : ∀ p ∈ dataBytes e false evs, spec.readable m x p := by
    intro p hp
    dsimp only [dataBytes] at hp
    rw [hacc] at hp
    have hp1 := (List.mem_filter.mp hp).1
    by_cases hm : x.slot * u64At m (x.store + STORE_SLOT_DURATION_MS) < 2 ^ 64
    · simp only [hm, ↓reduceIte, List.filter_cons, beq_self_eq_true, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact within_of_add (by omega) hdur_fit hj
      · exact within_of_add (by omega) hgen_fit hj
      · exact within_of_add (by omega) hdisp_fit hj
    · simp only [hm, ↓reduceIte, List.filter_cons, beq_self_eq_true, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact within_of_add (by omega) hdur_fit hj
      · exact within_of_add (by omega) hdisp_fit hj
  have hcalls_nil : ∀ xs : List Event, (∀ ev ∈ xs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) →
      calls e xs = [] := by
    intro xs hxs
    dsimp only [calls]
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.filterMap_cons, (hxs y List.mem_cons_self).2, Option.map_none]
      exact ih fun z hz => hxs z (List.mem_cons_of_mem _ hz)
  have hcalls : calls e evs = [] := hcalls_nil evs hev
  have hstk_zero : ∀ xs : List Event, (∀ ev ∈ xs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) →
      stackUse e xs = 0 := by
    intro xs hxs
    dsimp only [stackUse]
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      have hsp : y.sp = e.cpu.reg 2#5 := (hxs y List.mem_cons_self).1
      have hsub : (e.cpu.reg 2 - y.sp : BitVec 64) = 0#64 := by rw [hsp]; exact BitVec.sub_self _
      simp only [List.map_cons, List.foldl_cons, hsub, BitVec.toNat_ofNat,
        Nat.zero_mod, Nat.max_self]
      exact ih fun z hz => hxs z (List.mem_cons_of_mem _ hz)
  have hstk : stackUse e evs = 0 := hstk_zero evs hev
  have hsteps : evs.length ≤ stepBound m x := by
    dsimp only [stepBound]
    rw [hlen]
    split
    · split <;> split <;> omega
    · split <;> omega
  refine ⟨⟨f, project e f.cpu evs, ⟨evs, hex, rfl⟩⟩, ?_⟩
  intro f' r' ⟨evs', hex', hr'⟩
  rcases f with ⟨fs, fc⟩
  rcases f' with ⟨fs', fc'⟩
  rw [hexec_eq] at hex hex'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hex hex'
  subst hr'
  refine ⟨?_, hret⟩
  refine
    { result := ⟨hafter, hstat⟩
      writes := fun p hp => by dsimp only [project] at hp; rw [hwr] at hp; cases hp
      reads := fun p hp => Or.inl (hrd p hp)
      unchanged := fun p _ _ _ => hafter p
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
      stack := by dsimp only [project]; rw [hstk]; simp [spec, IsPastSlot.spec]
      steps := by dsimp only [project]; exact hsteps
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ x _f₁ _f₂ _r₁ _r₂ ent₁ ent₂ adm₁ adm₂ hpub hpubBytes hrun₁ hrun₂
  obtain ⟨f₁, evs₁, hex₁, _, _, _, hev₁, hacc₁, hlen₁⟩ := eval_fn e₁ m₁ x ent₁ adm₁
  obtain ⟨f₂, evs₂, hex₂, _, _, _, hev₂, hacc₂, hlen₂⟩ := eval_fn e₂ m₂ x ent₂ adm₂
  obtain ⟨_, _, _, _, _, _, _, _, _, hexec₁⟩ := adm₁.1
  obtain ⟨_, _, _, _, _, _, _, _, _, hexec₂⟩ := adm₂.1
  rcases hrun₁ with ⟨evs₁', hex₁', rfl⟩
  rcases hrun₂ with ⟨evs₂', hex₂', rfl⟩
  rw [hexec₁] at hex₁ hex₁'
  rw [hexec₂] at hex₂ hex₂'
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hex₁ hex₁'
  obtain ⟨_, _, rfl⟩ := SailWalk.unique hex₂ hex₂'
  have hfit : Fits x.store STORE_FIXED := ent₁.2.1
  have hdur_eq : u64At m₁ (x.store + STORE_SLOT_DURATION_MS) = u64At m₂ (x.store + STORE_SLOT_DURATION_MS) :=
    u64At_eq_of_readable_eq (fun p hp => hpubBytes p hp (by simp [spec])) (by decide) hfit
  have hgen_eq : u64At m₁ (x.store + STORE_GENESIS_TIME_MS) = u64At m₂ (x.store + STORE_GENESIS_TIME_MS) :=
    u64At_eq_of_readable_eq (fun p hp => hpubBytes p hp (by simp [spec])) (by decide) hfit
  have hdisp_eq : u64At m₁ (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) = u64At m₂ (x.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) :=
    u64At_eq_of_readable_eq (fun p hp => hpubBytes p hp (by simp [spec])) (by decide) hfit
  let e₁' : Env := e₁
  let e₂' : Env := e₂
  rcases hpub with ⟨hbase, htext, _heoff, hbound, _, _, hsp, _⟩
  have hstack_eq : ∀ p, stack e₁' p ↔ stack e₂' p := fun p => by unfold stack; rw [hsp, hbound]
  have himg_eq : ∀ p, image e₁' p ↔ image e₂' p := fun p => by unfold image; rw [hbase, htext]
  have hpred : (fun p => !decide (stack e₁' p) && !decide (image e₁' p)) =
      (fun p => !decide (stack e₂' p) && !decide (image e₂' p)) := by
    funext p
    have h1 : decide (stack e₁' p) = decide (stack e₂' p) := decide_eq_decide.mpr (hstack_eq p)
    have h2 : decide (image e₁' p) = decide (image e₂' p) := decide_eq_decide.mpr (himg_eq p)
    rw [h1, h2]
  have hacc_eq : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses := by
    rw [hacc₁, hacc₂, hdur_eq]
  have hcalls : ∀ (e : Env) (evs : List Event), (∀ ev ∈ evs, ev.sp = e.cpu.reg 2 ∧ ev.target = none) →
      calls e evs = [] := by
    intro e evs h; induction evs with
    | nil => rfl
    | cons y ys ih => simp only [calls, List.filterMap_cons, (h y List.mem_cons_self).2, Option.map_none]; exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change dataBytes e₁' false evs₁ = dataBytes e₂' false evs₂; dsimp only [dataBytes]; rw [hacc_eq, hpred]
  · change dataBytes e₁' true evs₁ = dataBytes e₂' true evs₂; dsimp only [dataBytes]; rw [hacc_eq, hpred]
  · dsimp only [project]; rw [hcalls e₁ evs₁ hev₁, hcalls e₂ evs₂ hev₂]
  · dsimp only [project]; rw [hlen₁, hlen₂, hdur_eq, hgen_eq, hdisp_eq]

/-! ### Non-Vacuity Witness -/

private def nvBase : Addr := 0x80001000#64
private def nvSp : Addr := 0x80008000#64
private def nvRa : Addr := 0x80000800#64
private def nvX : Args := ⟨0x80002000, 10, 200000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if (p - nvBase).toNat < 48 then linkedByte (p - nvBase).toNat else 0#8

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    (0x80001000 ≤ q && q < 0x80001030) ||
    (0x80002000 ≤ q && q < 0x80002000 + STORE_FIXED)

private def nvCanWrite (_ : Addr) (_ : Nat) : Bool := false

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvX.store
      else if r = 11#5 then addr nvX.slot
      else if r = 12#5 then addr nvX.current_time_ms
      else 0#64
    mem := nvMem }

private theorem pairwise_range_map (base len : Nat) :
    ((List.range len).map (base + ·)).Pairwise (fun x y => (x == y) = false) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} hab => by simp; omega) List.pairwise_lt_range

private def nvAddrs : List Nat :=
  (List.range 48).map (0x80001000 + ·) ++
  (List.range STORE_FIXED).map (0x80002000 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by
    dsimp only [nvAddrs]
    rw [List.pairwise_append]
    refine ⟨pairwise_range_map 0x80001000 48, pairwise_range_map 0x80002000 STORE_FIXED, fun x hx y hy => ?_⟩
    simp only [List.mem_map, List.mem_range] at hx hy
    rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
    simp; omega
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030) ∨
               (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + STORE_FIXED) := by
      simpa [nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with h | h
      · left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80002000, by omega, by omega⟩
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
      textBytes := 48
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase 48 ∧ nvBase.toNat % 4 = 0 ∧
        (∀ i < 48, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte i)
      imageRead := ∀ p, Within nvBase.toNat 48 p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : RAMWindow nvBase 48 ∧ nvBase.toNat % 4 = 0 ∧
      (∀ i < 48, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte i) := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hsub : (nvBase + BitVec.ofNat 64 i - nvBase).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [nvCpu, nvMem, hsub, hi]
  have hv : ⟨none, .mainnet, some .fulu, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .fulu, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030) ∨
                 (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + STORE_FIXED) := by
        simpa [e, nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt] using hp
      rcases hp' with h | h
      · exact ⟨by omega, by omega⟩
      · unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at h; exact ⟨by omega, by omega⟩, rfl⟩
  refine ⟨e, nvMem, nvX, ⟨by decide, by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE nvX; decide,
    by decide, by decide⟩, ⟨⟨_, hv, him⟩, ?_⟩⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase] at hp
        have : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030 := by
          rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
        simp [nvCanRead, Nat.mod_eq_of_lt p.isLt, this]
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => simp [e, nvCpu, CPU.reg, argsList, nvX, addr]
        | 1 => simp [e, nvCpu, CPU.reg, argsList, nvX, addr]
        | 2 => simp [e, nvCpu, CPU.reg, argsList, nvX, addr]
        | n + 3 => simp [argsList] at hi; omega
      argFit := fun x hx => by simp [argsList, nvX] at hx; rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by simp [e, nvCpu, CPU.reg, nvSp]
      stackBound := rfl
      stackRAM := by simp [e, nvCpu, CPU.reg, nvSp, spec, stackBytes]
      raEven := by simp [e, nvCpu, CPU.reg, nvRa]
      stackApart := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      dataApart := fun p hp => False.elim hp
      stackPerm := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      readPerm := fun p hp => by
        change 0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + STORE_FIXED at hp
        dsimp only [e, nvCanRead]
        simp [Nat.mod_eq_of_lt p.isLt, hp.1, hp.2]
      writePerm := fun _ hp => False.elim hp }

end Lantern.RISCV64.lantern_is_past_slot
end
