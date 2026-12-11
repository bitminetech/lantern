import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_valid_dependent_rootImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.IsValidDependentRoot

/-!
Formal verification of `lantern_is_valid_dependent_root` on RISC-V (`RV64GC`, LP64D) against
`Lantern.Reference.IsValidDependentRoot.spec` and the built-code image
`Lantern.Models.RISCV64.lantern_is_valid_dependent_root.{bytes0, bytes1, relocations0, relocations1}`,
covering both presets (`mainnet`, `minimal`) and forks `fulu..gloas` over `LeanRV64D` (`stepScalar`).
-/

noncomputable section

namespace Lantern.RISCV64.lantern_is_valid_dependent_root

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_valid_dependent_root
open Lantern.Reference
open Lantern.Reference.IsValidDependentRoot
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

abbrev spec := Lantern.Reference.IsValidDependentRoot.spec
abbrev argsList := Lantern.Reference.IsValidDependentRoot.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  9 * blocksCount m a + 8

/-! ## Linked Built-Code Image (`bytes0`/`bytes1` + relocations) -/

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

/-- Linked byte at offset `i` for preset `p`, resolving the 5 local relocations:
    - `0x00` `R_RISCV_BRANCH` `.local+0x2c`: `0x00d58063` → `0x02d58663` (`beq a1, a3, +44`)
    - `0x0e` `R_RISCV_RVC_JUMP` `.local+0x28`: `0xc381` → `0xcf89` (`c.beqz a5, +26`)
    - `0x14` `R_RISCV_BRANCH` `.local+0x20`: `0x00b81063` → `0x00b81663` (`bne a6, a1, +12`)
    - `0x1c` `R_RISCV_BRANCH` `.local+0x2c`: `0x01066063` → `0x01066863` (`bltu a2, a6, +16`)
    - `0x26` `R_RISCV_RVC_BRANCH` `.local+0xe`: `0xa001` → `0xb7e5` (`c.j -24`) -/
def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let bs := presetBytes p
  let raw : UInt8 := if h : i < bs.size then bs[i] else 0
  let patched : UInt8 :=
    if i = 0x1 then 0x86
    else if i = 0x2 then 0xd5
    else if i = 0x3 then 0x02
    else if i = 0xe then 0x89
    else if i = 0xf then 0xcf
    else if i = 0x15 then 0x16
    else if i = 0x1d then 0x68
    else if i = 0x26 then 0xe5
    else if i = 0x27 then 0xb7
    else raw
  BitVec.ofNat 8 patched.toNat

private theorem relocs_check :
    relocations0 = [
      ⟨0x0, ".local+0x2c", "R_RISCV_BRANCH"⟩,
      ⟨0xe, ".local+0x28", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x14, ".local+0x20", "R_RISCV_BRANCH"⟩,
      ⟨0x1c, ".local+0x2c", "R_RISCV_BRANCH"⟩,
      ⟨0x26, ".local+0xe", "R_RISCV_RVC_BRANCH"⟩
    ] ∧
    relocations1 = relocations0 ∧
    bytes0.size = 48 ∧ bytes1.size = 48 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

private def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1)).append (linkedByte p off)

private def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3)).append (linkedByte p (off + 2))).append
    (linkedByte p (off + 1))).append (linkedByte p off)

private theorem lw_00 (p : Preset) : lWord p 0x00 = 0x02d58663#32 := by cases p <;> decide
private theorem lw_04 (p : Preset) : lWord p 0x04 = 0x11053783#32 := by cases p <;> decide
private theorem lw_08 (p : Preset) : lWord p 0x08 = 0x10853703#32 := by cases p <;> decide
private theorem lh_0c (p : Preset) : lHalf p 0x0c = 0x972a#16 := by cases p <;> decide
private theorem lh_0e (p : Preset) : lHalf p 0x0e = 0xcf89#16 := by cases p <;> decide
private theorem lw_10 (p : Preset) : lWord p 0x10 = 0x05073803#32 := by cases p <;> decide
private theorem lw_14 (p : Preset) : lWord p 0x14 = 0x00b81663#32 := by cases p <;> decide
private theorem lw_18 (p : Preset) : lWord p 0x18 = 0x04073803#32 := by cases p <;> decide
private theorem lw_1c (p : Preset) : lWord p 0x1c = 0x01066863#32 := by cases p <;> decide
private theorem lw_20_main : lWord .mainnet 0x20 = 0x24070713#32 := by decide
private theorem lw_20_min  : lWord .minimal 0x20 = 0x14870713#32 := by decide
private theorem lh_24 (p : Preset) : lHalf p 0x24 = 0x17fd#16 := by cases p <;> decide
private theorem lh_26 (p : Preset) : lHalf p 0x26 = 0xb7e5#16 := by cases p <;> decide
private theorem lh_28 (p : Preset) : lHalf p 0x28 = 0x4501#16 := by cases p <;> decide
private theorem lh_2a (p : Preset) : lHalf p 0x2a = 0x8082#16 := by cases p <;> decide
private theorem lh_2c (p : Preset) : lHalf p 0x2c = 0x4505#16 := by cases p <;> decide
private theorem lh_2e (p : Preset) : lHalf p 0x2e = 0x8082#16 := by cases p <;> decide

private theorem rvc_0c : isRVC 0x972a#16 = true := by decide
private theorem rvc_0e : isRVC 0xcf89#16 = true := by decide
private theorem rvc_24 : isRVC 0x17fd#16 = true := by decide
private theorem rvc_26 : isRVC 0xb7e5#16 = true := by decide
private theorem rvc_28 : isRVC 0x4501#16 = true := by decide
private theorem rvc_2a : isRVC 0x8082#16 = true := by decide
private theorem rvc_2c : isRVC 0x4505#16 = true := by decide
private theorem rvc_2e : isRVC 0x8082#16 = true := by decide

private theorem not_rvc_00 (p : Preset) : isRVC (lHalf p 0x00) = false := by cases p <;> decide
private theorem not_rvc_04 (p : Preset) : isRVC (lHalf p 0x04) = false := by cases p <;> decide
private theorem not_rvc_08 (p : Preset) : isRVC (lHalf p 0x08) = false := by cases p <;> decide
private theorem not_rvc_10 (p : Preset) : isRVC (lHalf p 0x10) = false := by cases p <;> decide
private theorem not_rvc_14 (p : Preset) : isRVC (lHalf p 0x14) = false := by cases p <;> decide
private theorem not_rvc_18 (p : Preset) : isRVC (lHalf p 0x18) = false := by cases p <;> decide
private theorem not_rvc_1c (p : Preset) : isRVC (lHalf p 0x1c) = false := by cases p <;> decide
private theorem not_rvc_20 (p : Preset) : isRVC (lHalf p 0x20) = false := by cases p <;> decide

/-! ## Decoded Instructions -/

private abbrev i00 : instruction := .Make_instruction_B (.BTYPE (44#13, .Regidx 13#5, .Regidx 11#5, .BEQ))
private abbrev i04 : instruction := .Make_instruction_L (.LOAD (272#12, .Regidx 10#5, .Regidx 15#5, false, 8))
private abbrev i08 : instruction := .Make_instruction_L (.LOAD (264#12, .Regidx 10#5, .Regidx 14#5, false, 8))
private abbrev i0c : instruction := .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 10#5))
private abbrev i0e : instruction := .Make_instruction_C (.C_BEQZ (13#8, .Cregidx 7#3))
private abbrev i10 : instruction := .Make_instruction_L (.LOAD (80#12, .Regidx 14#5, .Regidx 16#5, false, 8))
private abbrev i14 : instruction := .Make_instruction_B (.BTYPE (12#13, .Regidx 11#5, .Regidx 16#5, .BNE))
private abbrev i18 : instruction := .Make_instruction_L (.LOAD (64#12, .Regidx 14#5, .Regidx 16#5, false, 8))
private abbrev i1c : instruction := .Make_instruction_B (.BTYPE (16#13, .Regidx 16#5, .Regidx 12#5, .BLTU))
private abbrev i20 (p : Preset) : instruction :=
  .Make_instruction_I (.ITYPE (BitVec.ofNat 12 (blockNodeSize p), .Regidx 14#5, .Regidx 14#5, .ADDI))
private abbrev i24 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 15#5))
private abbrev i26 : instruction := .Make_instruction_C (.C_J 0x7f4#11)
private abbrev i28 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i2c : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 10#5))
private abbrev ijr : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02d58663#32).run m = .ok i00 m := by
  unfold ext_decode encdec_backwards i00
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x11053783#32).run m = .ok i04 m := by
  unfold ext_decode encdec_backwards i04
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x10853703#32).run m = .ok i08 m := by
  unfold ext_decode encdec_backwards i08
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x972a#16).run m = .ok i0c m := by
  unfold ext_decode_compressed i0c
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xcf89#16).run m = .ok i0e m := by
  unfold ext_decode_compressed i0e
  simp (config := {decide := true}) [encdec_compressed_backwards, encdec_creg_backwards,
    run_andM, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05073803#32).run m = .ok i10 m := by
  unfold ext_decode encdec_backwards i10
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00b81663#32).run m = .ok i14 m := by
  unfold ext_decode encdec_backwards i14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_18 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04073803#32).run m = .ok i18 m := by
  unfold ext_decode encdec_backwards i18
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01066863#32).run m = .ok i1c m := by
  unfold ext_decode encdec_backwards i1c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_20_main (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x24070713#32).run m = .ok (i20 .mainnet) m := by
  unfold ext_decode encdec_backwards i20
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_20_min (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x14870713#32).run m = .ok (i20 .minimal) m := by
  unfold ext_decode encdec_backwards i20
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x17fd#16).run m = .ok i24 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i24
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_26 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xb7e5#16).run m = .ok i26 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i26
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_28 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i28 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i28
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_2c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4505#16).run m = .ok i2c m := by
  unfold ext_decode_compressed encdec_compressed_backwards i2c
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_jr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok ijr m := by
  unfold ext_decode_compressed encdec_compressed_backwards ijr
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ## Pure CPU Step Semantics & `SailWalk` -/

private def instRet (i : instruction) : Bool :=
  match i with
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

private def dataAccessesAt (s : CPU) (i : instruction) : List DataAccess :=
  match i with
  | .Make_instruction_L (.LOAD (272#12, .Regidx 10#5, .Regidx 15#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 272#64, 8⟩]
  | .Make_instruction_L (.LOAD (264#12, .Regidx 10#5, .Regidx 14#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 264#64, 8⟩]
  | .Make_instruction_L (.LOAD (80#12, .Regidx 14#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 14#5 + 80#64, 8⟩]
  | .Make_instruction_L (.LOAD (64#12, .Regidx 14#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 14#5 + 64#64, 8⟩]
  | _ => []

private def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_B (.BTYPE (44#13, .Regidx 13#5, .Regidx 11#5, .BEQ)) =>
      if s.reg 11#5 = s.reg 13#5 then { s with pc := s.pc + 44#64 } else cpuAdvance s 4
  | .Make_instruction_L (.LOAD (272#12, .Regidx 10#5, .Regidx 15#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 15#5 (read64Mem s.mem (s.reg 10#5 + 272#64))
  | .Make_instruction_L (.LOAD (264#12, .Regidx 10#5, .Regidx 14#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 10#5 + 264#64))
  | .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + s.reg 10#5)
  | .Make_instruction_C (.C_BEQZ (13#8, .Cregidx 7#3)) =>
      if s.reg 15#5 = 0#64 then { s with pc := s.pc + 26#64 } else cpuAdvance s 2
  | .Make_instruction_L (.LOAD (80#12, .Regidx 14#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 14#5 + 80#64))
  | .Make_instruction_B (.BTYPE (12#13, .Regidx 11#5, .Regidx 16#5, .BNE)) =>
      if s.reg 16#5 ≠ s.reg 11#5 then { s with pc := s.pc + 12#64 } else cpuAdvance s 4
  | .Make_instruction_L (.LOAD (64#12, .Regidx 14#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 14#5 + 64#64))
  | .Make_instruction_B (.BTYPE (16#13, .Regidx 16#5, .Regidx 12#5, .BLTU)) =>
      if (s.reg 12#5).toNat < (s.reg 16#5).toNat then { s with pc := s.pc + 16#64 } else cpuAdvance s 4
  | .Make_instruction_I (.ITYPE (imm, .Regidx 14#5, .Regidx 14#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 14#5 (s.reg 14#5 + imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 15#5)) =>
      cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + 0xffffffffffffffff#64)
  | .Make_instruction_C (.C_J 0x7f4#11) =>
      { s with pc := s.pc + 0xffffffffffffffe8#64 }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_LI (1#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 1#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_00 (s : CPU) :
    cpuStep s i00 = if s.reg 11#5 = s.reg 13#5 then { s with pc := s.pc + 44#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_04 (s : CPU) :
    cpuStep s i04 = cpuPut (cpuAdvance s 4) 15#5 (read64Mem s.mem (s.reg 10#5 + 272#64)) := rfl
private theorem cpuStep_08 (s : CPU) :
    cpuStep s i08 = cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 10#5 + 264#64)) := rfl
private theorem cpuStep_0c (s : CPU) :
    cpuStep s i0c = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + s.reg 10#5) := rfl
private theorem cpuStep_0e (s : CPU) :
    cpuStep s i0e = if s.reg 15#5 = 0#64 then { s with pc := s.pc + 26#64 } else cpuAdvance s 2 := rfl
private theorem cpuStep_10 (s : CPU) :
    cpuStep s i10 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 14#5 + 80#64)) := rfl
private theorem cpuStep_14 (s : CPU) :
    cpuStep s i14 = if s.reg 16#5 ≠ s.reg 11#5 then { s with pc := s.pc + 12#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_18 (s : CPU) :
    cpuStep s i18 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 14#5 + 64#64)) := rfl
private theorem cpuStep_1c (s : CPU) :
    cpuStep s i1c = if (s.reg 12#5).toNat < (s.reg 16#5).toNat then { s with pc := s.pc + 16#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_20 (s : CPU) (p : Preset) :
    cpuStep s (i20 p) = cpuPut (cpuAdvance s 4) 14#5 (s.reg 14#5 + (BitVec.ofNat 12 (blockNodeSize p)).signExtend 64) := rfl
private theorem cpuStep_24 (s : CPU) :
    cpuStep s i24 = cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + 0xffffffffffffffff#64) := rfl
private theorem cpuStep_26 (s : CPU) :
    cpuStep s i26 = { s with pc := s.pc + 0xffffffffffffffe8#64 } := rfl
private theorem cpuStep_28 (s : CPU) :
    cpuStep s i28 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_2c (s : CPU) :
    cpuStep s i2c = cpuPut (cpuAdvance s 2) 10#5 1#64 := rfl
private theorem cpuStep_jr (s : CPU) :
    cpuStep s ijr = { s with pc := s.reg 1#5 } := rfl

private theorem cpu_pc_branch_reg (s : CPU) (c : Prop) [Decidable c] (pc' : Addr) (n : Nat) (r : Reg) :
    (if c then { s with pc := pc' } else cpuAdvance s n).reg r = s.reg r := by
  split <;> rfl

private theorem cpu_pc_branch_mem (s : CPU) (c : Prop) [Decidable c] (pc' : Addr) (n : Nat) :
    (if c then { s with pc := pc' } else cpuAdvance s n).mem = s.mem := by
  split <;> rfl

private theorem cpu_with_pc_reg (s : CPU) (pc' : Addr) (r : Reg) :
    ({ s with pc := pc' } : CPU).reg r = s.reg r := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) (p : Preset) : Prop :=
  e.textBytes = 48 ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base 48 ∧ e.base.toNat % 4 = 0 ∧
    (∀ i < 48, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte p i)) ∧
  e.imageRead = (∀ q, Within e.base.toNat 48 q → e.canRead q 1 = true) ∧
  (∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v.preset

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v.preset

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

/-! ## Fetch & Execution Helpers -/

private theorem img_read2 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < 48, mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (off : Nat) (hoff : off + 2 ≤ 48) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf p off := by
  simp only [readValue, readValue.eq_1, lHalf]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h1, himg (off + 1) (by omega), himg off (by omega)]

private theorem img_read4 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < 48, mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (off : Nat) (hoff : off + 4 ≤ 48) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord p off := by
  simp only [readValue, lWord]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h2 : base + BitVec.ofNat 64 off + 1#64 + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [h1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h3 : base + BitVec.ofNat 64 off + 1#64 + 1#64 + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [h2, BitVec.add_assoc, ← BitVec.ofNat_add]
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

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem run_BTYPE_BLTU (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BLTU)))).run m =
      .ok (.Retire_Success ())
        (if (s.reg x).toNat < (s.reg y).toNat then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    board.bare (access0_of_mod2 (mod2_add_even hpc2 himm2))
  change (execute_BTYPE imm (.Regidx y) (.Regidx x) .BLTU).run m = _
  unfold execute_BTYPE
  by_cases hlt : (s.reg x).toNat < (s.reg y).toNat
  · have hz : zopz0zI_u (s.reg x) (s.reg y) = true := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_true (Int.ofNat_lt.mpr hlt)
    simp [hlt, hz, run_readGpr _ _ h, run_readRegister _ h.pc,
      sign_extend, Sail.BitVec.signExtend, hJump]
  · have hz : zopz0zI_u (s.reg x) (s.reg y) = false := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_false (mt Int.ofNat_lt.mp hlt)
    simp [hlt, hz, run_readGpr _ _ h, RETIRE_SUCCESS]

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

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
private theorem lp64dPreserved_ne_0 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 0#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-! ## Store / Node Arithmetic Helpers -/

private theorem fits_bo {x : Nat} (h : Fits x STORE_FIXED) : Fits (x + STORE_BLOCKS_OFFSET) 8 := by
  unfold Fits at h ⊢; unfold STORE_FIXED CONFIG_SIZE at h; unfold STORE_BLOCKS_OFFSET; omega

private theorem fits_bc {x : Nat} (h : Fits x STORE_FIXED) : Fits (x + STORE_BLOCKS_COUNT) 8 := by
  unfold Fits at h ⊢; unfold STORE_FIXED CONFIG_SIZE at h; unfold STORE_BLOCKS_COUNT; omega

private theorem addr_add_always (a k : Nat) : addr a + BitVec.ofNat 64 k = addr (a + k) := by
  unfold addr; rw [← BitVec.ofNat_add]

private theorem bitvec_succ_add_neg1 (k : Nat) :
    BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := by
  rw [show (0xffffffffffffffff#64 : BitVec 64) = -1#64 from rfl, BitVec.ofNat_add, BitVec.add_assoc]
  simp

private theorem blockNodeAddr_mod8 {p : Preset} {m : Lantern.Reference.Memory} {a : Args}
    (hs : a.store % 8 = 0) (hb : blocksPartOffset m a % 8 = 0) (idx : Nat) :
    blockNodeAddr p m a idx % 8 = 0 := by
  unfold blockNodeAddr blocksBase
  cases p <;> dsimp [blockNodeSize] <;> omega

private theorem fits_node_parent {p : Preset} {m : Lantern.Reference.Memory} {a : Args} {idx : Nat}
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize p))
    (hidx : idx < blocksCount m a) :
    Fits (blockNodeAddr p m a idx + BLOCK_NODE_PARENT) 8 := by
  have hsz : BLOCK_NODE_PARENT + 8 ≤ blockNodeSize p := by
    unfold BLOCK_NODE_PARENT; cases p <;> decide
  have hmul : (idx + 1) * blockNodeSize p ≤ blocksCount m a * blockNodeSize p :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hmul
  unfold Fits at hfit ⊢; unfold blockNodeAddr; omega

private theorem fits_node_slot {p : Preset} {m : Lantern.Reference.Memory} {a : Args} {idx : Nat}
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize p))
    (hidx : idx < blocksCount m a) :
    Fits (blockNodeAddr p m a idx + BLOCK_NODE_SLOT) 8 := by
  have hsz : BLOCK_NODE_SLOT + 8 ≤ blockNodeSize p := by
    unfold BLOCK_NODE_SLOT; cases p <;> decide
  have hmul : (idx + 1) * blockNodeSize p ≤ blocksCount m a * blockNodeSize p :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hmul
  unfold Fits at hfit ⊢; unfold blockNodeAddr; omega

private theorem perm_store_field {canRead : Addr → Nat → Bool} {m : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits a.store STORE_FIXED)
    (hread : ∀ q, spec.readable m a q → canRead q 1 = true)
    (off : Nat) (hoff : off + 8 ≤ STORE_FIXED) :
    ∀ j < 8, canRead (addr (a.store + off) + BitVec.ofNat 64 j) 1 = true := by
  intro j hj
  have hsum : a.store + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat (a.store + off) j hsum]
  apply hread
  refine Or.inl ?_
  change Within a.store STORE_FIXED (addr (a.store + off + j))
  unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]; omega

private theorem perm_node_field {canRead : Addr → Nat → Bool} {m : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset))
    (hread : ∀ q, spec.readable m a q → canRead q 1 = true)
    {idx off : Nat} (hidx : idx < blocksCount m a) (hoff : off + 8 ≤ blockNodeSize a.preset) :
    ∀ j < 8, canRead (addr (blockNodeAddr a.preset m a idx + off) + BitVec.ofNat 64 j) 1 = true := by
  intro j hj
  have hmul : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hmul
  have hsum : blockNodeAddr a.preset m a idx + off + j < 2 ^ 64 := by
    unfold Fits at hfit; unfold blockNodeAddr; omega
  rw [addr_add_nat (blockNodeAddr a.preset m a idx + off) j hsum]
  apply hread
  refine Or.inr ?_
  change Within (blocksBase m a) (blocksCount m a * blockNodeSize a.preset)
    (addr (blockNodeAddr a.preset m a idx + off + j))
  unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  unfold blockNodeAddr; omega

private theorem within_of_add {base off len j : Nat}
    (hfit : Fits base len) (hoff : off + 8 ≤ len) (hj : j < 8) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  have hsum : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat (base + off) j hsum]
  unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]; omega

/-! ## Opaque Per-Instruction Step Lemmas -/

private theorem step_00 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some i00) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i00) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x02d58663#32 := by rw [hpc, img_read4 himg 0 (by decide), lw_00]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0 (by decide), not_rvc_00]
  have himm : ((44#13 : BitVec 13).signExtend 64) = 44#64 := by decide
  have hret := retire_branch m s hagree hboard 4 i00
    (decide (s.reg 11#5 = s.reg 13#5)) (s.pc + 44#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 11#5 13#5 44#13 (by decide) hpc2
      simpa [i00, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin 2 2 (by decide))
    0x02d58663#32 hread4 hnrvc i00 (dec_00 m hboard) hm', hb', ?_⟩
  rw [cpuStep_00]
  by_cases hc : s.reg 11#5 = s.reg 13#5
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'

private theorem step_load64 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 48) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : lWord p off = w) (hnrvc_w : isRVC (lHalf p off) = false)
    (imm : BitVec 12) (src dst : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_L (.LOAD (imm, .Regidx src, .Regidx dst, false, 8)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (fld : Nat) (hfld_fit : Fits fld 8) (hfld_al : fld % 8 = 0)
    (haddr_eq : s.reg src + imm.signExtend 64 = addr fld)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hperm : ∀ j < 8, canRead (addr fld + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (addr fld))) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread4 : readValue s.mem s.pc 4 = w := by rw [hpc, img_read4 himg off hoff4, hw]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg off (by omega), hnrvc_w]
  have hfld_lt : fld < 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have hfld_add8 : fld + 8 ≤ 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have had_lt : (addr fld).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_add8
  have hwin_fld : RAMWindow (s.reg src + imm.signExtend 64) 8 := by
    rw [haddr_eq]; exact ramWindow8_of had_lt hrw hperm
  have hal_fld : (s.reg src + imm.signExtend 64).toNat % 8 = 0 := by
    rw [haddr_eq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_al
  have hspan_fld : canReadSpan canRead (s.reg src + imm.signExtend 64) 8 = true := by
    rw [haddr_eq]; exact canReadSpan_of 8 hperm
  have hret := retire_gpr m s hagree hboard 4 inst dst (read64Mem s.mem (addr fld)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s src dst imm
      hbd hrg hrm hwin_fld hal_fld hspan_fld
    rw [hinst]
    simpa [haddr_eq] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff4)
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin off 4 hoff4)
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin off 2 (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin (off + 2) 2 (by omega))
    w hread4 hnrvc inst hdec hm', hb', hag'⟩

private theorem step_0c {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x0c) :
    ∃ m', stepScalar.run m = .ok (some i0c) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i0c) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x0c (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x972a#16 := by rw [hpc, img_read2 himg 0x0c (by decide), lh_0c]
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 14#5, .Regidx 14#5, .ADD))
  have hret := retire_gpr_expanded m s hagree hboard 2 i0c exp 14#5 (s.reg 14#5 + s.reg 10#5) rfl (by
    have hrg := hagree.regs.next (cpuAdvance s 2).pc
    have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 10#5 14#5 14#5 .ADD
    simpa [exp] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x0c) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x0c) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x0c 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x0c 4 (by decide))
    0x972a#16 hread2 rvc_0c i0c (dec_0c m hboard) hm', hb', ?_⟩
  rw [cpuStep_0c]; exact hag'

private theorem step_0e {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x0e) :
    ∃ m', stepScalar.run m = .ok (some i0e) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i0e) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x0e (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xcf89#16 := by rw [hpc, img_read2 himg 0x0e (by decide), lh_0e]
  let exp : instruction := .Make_instruction_B (.BTYPE (26#13, zreg, .Regidx 15#5, .BEQ))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i0e).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i0e, exp]
    simp [creg2reg_idx, sign_extend, Sail.BitVec.signExtend]
    rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ())
      (if decide (s.reg 15#5 = 0#64) then setNextPC next (s.pc + 26#64) else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have he := run_BTYPE_BEQ next s hr1 hb1 15#5 0#5 26#13 (by decide) hpc2
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have h26 : (26#13 : BitVec 13).signExtend 64 = 26#64 := by decide
    have hz : zreg = .Regidx 0#5 := rfl
    simp only [exp, hz]; rw [h26] at he
    have heq_cond : (s.reg 15#5 = s.reg 0#5) ↔ (s.reg 15#5 = 0#64) := by rw [h0]
    by_cases hc : s.reg 15#5 = 0#64
    · simp only [hc, decide_true, ↓reduceIte]; simpa [heq_cond.mpr hc] using he
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; simpa [mt heq_cond.mp hc] using he
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_branch_expanded m s hagree hboard 2 i0e exp (decide (s.reg 15#5 = 0#64)) (s.pc + 26#64)
      hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x0e) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x0e) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x0e 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x0e 4 (by decide))
    0xcf89#16 hread2 rvc_0e i0e (dec_0e m hboard) hm', hb', ?_⟩
  rw [cpuStep_0e]
  by_cases hc : s.reg 15#5 = 0#64
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'

private theorem step_14 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x14) :
    ∃ m', stepScalar.run m = .ok (some i14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i14) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x14 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00b81663#32 := by rw [hpc, img_read4 himg 0x14 (by decide), lw_14]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x14 (by decide), not_rvc_14]
  have himm : ((12#13 : BitVec 13).signExtend 64) = 12#64 := by decide
  have hret := retire_branch m s hagree hboard 4 i14
    (decide (s.reg 16#5 ≠ s.reg 11#5)) (s.pc + 12#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 16#5 11#5 12#13 (by decide) hpc2
      simpa [i14, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x14) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x14 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x14 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin 0x16 2 (by decide))
    0x00b81663#32 hread4 hnrvc i14 (dec_14 m hboard) hm', hb', ?_⟩
  rw [cpuStep_14]
  by_cases hc : s.reg 16#5 = s.reg 11#5
  · have hne : ¬(s.reg 16#5 ≠ s.reg 11#5) := fun h => h hc
    simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte]; exact hag'
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte]; exact hag'

private theorem step_1c {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x1c) :
    ∃ m', stepScalar.run m = .ok (some i1c) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1c) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x1c (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x01066863#32 := by rw [hpc, img_read4 himg 0x1c (by decide), lw_1c]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x1c (by decide), not_rvc_1c]
  have himm : ((16#13 : BitVec 13).signExtend 64) = 16#64 := by decide
  have hret := retire_branch m s hagree hboard 4 i1c
    (decide ((s.reg 12#5).toNat < (s.reg 16#5).toNat)) (s.pc + 16#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BLTU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 12#5 16#5 16#13 (by decide) hpc2
      simpa [i1c, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x1c) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x1c 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x1c 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin 0x1e 2 (by decide))
    0x01066863#32 hread4 hnrvc i1c (dec_1c m hboard) hm', hb', ?_⟩
  rw [cpuStep_1c]
  by_cases hc : (s.reg 12#5).toNat < (s.reg 16#5).toNat
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'

private theorem step_20 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x20) :
    ∃ m', stepScalar.run m = .ok (some (i20 p)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (i20 p)) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x20 (by decide) (by decide)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x20 (by decide), not_rvc_20]
  have hret := retire_gpr m s hagree hboard 4 (i20 p) 14#5
    (s.reg 14#5 + (BitVec.ofNat 12 (blockNodeSize p)).signExtend 64) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      exact exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s hrg
        (BitVec.ofNat 12 (blockNodeSize p)) 14#5 14#5 .ADDI)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  cases p
  · have hread4 : readValue s.mem s.pc 4 = 0x24070713#32 := by
      rw [hpc, img_read4 himg 0x20 (by decide), lw_20_main]
    refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
      (by rw [hpc]; exact hwin.offset (k := 0x20) (size := 4) (by decide))
      (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x20 4 (by decide))
      (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x20 2 (by decide))
      (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin 0x22 2 (by decide))
      0x24070713#32 hread4 hnrvc (i20 .mainnet) (dec_20_main m hboard) hm', hb', ?_⟩
    rw [cpuStep_20]; exact hag'
  · have hread4 : readValue s.mem s.pc 4 = 0x14870713#32 := by
      rw [hpc, img_read4 himg 0x20 (by decide), lw_20_min]
    refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
      (by rw [hpc]; exact hwin.offset (k := 0x20) (size := 4) (by decide))
      (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x20 4 (by decide))
      (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x20 2 (by decide))
      (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_48 base himgRead hwin 0x22 2 (by decide))
      0x14870713#32 hread4 hnrvc (i20 .minimal) (dec_20_min m hboard) hm', hb', ?_⟩
    rw [cpuStep_20]; exact hag'

private theorem step_24 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x24) :
    ∃ m', stepScalar.run m = .ok (some i24) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i24) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x24 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x17fd#16 := by rw [hpc, img_read2 himg 0x24 (by decide), lh_24]
  let exp : instruction := .Make_instruction_I (.ITYPE (0xfff#12, .Regidx 15#5, .Regidx 15#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i24).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i24, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (s.reg 15#5 + 0xffffffffffffffff#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hse : (0xfff#12 : BitVec 12).signExtend 64 = 0xffffffffffffffff#64 := by decide
    simpa [exp, hse] using exec_ITYPE next s hr1 0xfff#12 15#5 15#5 .ADDI
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i24 exp 15#5 (s.reg 15#5 + 0xffffffffffffffff#64) hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x24) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x24) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x24 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x24 4 (by decide))
    0x17fd#16 hread2 rvc_24 i24 (dec_24 m hboard) hm', hb', ?_⟩
  rw [cpuStep_24]; exact hag'

private theorem step_26 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x26) :
    ∃ m', stepScalar.run m = .ok (some i26) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i26) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x26 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xb7e5#16 := by rw [hpc, img_read2 himg 0x26 (by decide), lh_26]
  let exp : instruction := .Make_instruction_J (.JAL (-24#21, zreg))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i26).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i26, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.pc + 0xffffffffffffffe8#64)) 0#5 (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc := lookup_setNextPC m (cpuAdvance s 2).pc
    have hse : (-24#21 : BitVec 21).signExtend 64 = 0xffffffffffffffe8#64 := by decide
    have he := run_JAL next s hr1 hb1 0#5 (-24#21) (cpuAdvance s 2).pc hlink (by decide) hpc2
    have hz : zreg = .Regidx 0#5 := rfl
    simpa [exp, hz, hse] using he
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_jump_expanded m s hagree hboard 2 i26 exp (s.pc + 0xffffffffffffffe8#64) hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x26) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x26) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x26 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x26 4 (by decide))
    0xb7e5#16 hread2 rvc_26 i26 (dec_26 m hboard) hm', hb', ?_⟩
  rw [cpuStep_26]; exact hag'

private theorem step_28 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x28) :
    ∃ m', stepScalar.run m = .ok (some i28) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i28) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x28 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by rw [hpc, img_read2 himg 0x28 (by decide), lh_28]
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i28).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i28, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have h0 : s.reg 0#5 = 0#64 := rfl
    have hz : zreg = .Regidx 0#5 := rfl
    dsimp only [exp]; rw [hz]
    simpa [h0] using exec_ITYPE next s hr1 0#12 0#5 10#5 .ADDI
  obtain ⟨m', hm', hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i28 exp 10#5 0#64 hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x28) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x28) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x28 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x28 4 (by decide))
    0x4501#16 hread2 rvc_28 i28 (dec_28 m hboard) hm', hb', ?_⟩
  rw [cpuStep_28]; exact hag'

private theorem step_2c {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x2c) :
    ∃ m', stepScalar.run m = .ok (some i2c) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i2c) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x2c (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4505#16 := by rw [hpc, img_read2 himg 0x2c (by decide), lh_2c]
  let exp : instruction := .Make_instruction_I (.ITYPE (1#12, zreg, .Regidx 10#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i2c).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i2c, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 1#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have h0 : s.reg 0#5 = 0#64 := rfl
    have hz : zreg = .Regidx 0#5 := rfl
    dsimp only [exp]; rw [hz]
    simpa [h0] using exec_ITYPE next s hr1 1#12 0#5 10#5 .ADDI
  obtain ⟨m', hm', hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i2c exp 10#5 1#64 hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x2c) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x2c) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x2c 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin 0x2c 4 (by decide))
    0x4505#16 hread2 rvc_2c i2c (dec_2c m hboard) hm', hb', ?_⟩
  rw [cpuStep_2c]; exact hag'

private theorem step_jr {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off = 0x2a ∨ off = 0x2e)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 48) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 48 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some ijr) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ijr) := by
  have hoff_lt : off < 48 := by rcases hoff with rfl | rfl <;> decide
  have hoff2 : off + 2 ≤ 48 := by rcases hoff with rfl | rfl <;> decide
  have heven : off % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  have hmod4_ne : off % 4 ≠ 0 := by rcases hoff with rfl | rfl <;> decide
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off hoff_lt heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := off) (size := 2) hoff2
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    by_cases hal : is_aligned_vaddr (.Virtaddr s.pc) 4 = true
    · rw [hpc] at hal; exact absurd (pc_aligned4_imp hba hwin hoff_lt hal) hmod4_ne
    · exact Bool.eq_false_iff.mpr hal
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, img_read2 himg off hoff2]
    rcases hoff with rfl | rfl
    · exact lh_2a p
    · exact lh_2e p
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hz : zreg = .Regidx 0#5 := rfl
  have hret := retire_jump_expanded m s hagree hboard 2 ijr exp (s.reg 1#5)
    (by simp [executeSupported, executeScalar, exp, zeros])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5
        (cpuAdvance s 2).pc (lookup_setNextPC m _) hra
      simpa [exp, hz] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2 hwin2
    (fun h => by rw [hnot4] at h; cases h)
    (fun _ => by rw [hpc]; exact fetch_map_48 base himgRead hwin off 2 hoff2)
    (fun h => by rw [hnot4] at h; cases h)
    0x8082#16 hread2 rvc_2e ijr (dec_jr m hboard) hm', hb', ?_⟩
  rw [cpuStep_jr]; exact hag'

/-! ## Expected Execution Traces & Loop Semantics -/

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : Nat → List DataAccess
  | 0 => []
  | k + 1 =>
      [⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT), 8⟩] ++
      (if nodeParent a.preset m a idx == a.node then
         [⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT), 8⟩] ++
         (if a.dependent_slot < nodeSlot a.preset m a idx then [] else loopAccesses m a (idx + 1) k)
       else loopAccesses m a (idx + 1) k)

private def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  if a.node == a.head then []
  else
    [⟨false, addr (a.store + STORE_BLOCKS_COUNT), 8⟩,
     ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩] ++
    loopAccesses m a 0 (blocksCount m a)

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : Nat → Nat
  | 0 => 3
  | k + 1 =>
      if nodeParent a.preset m a idx == a.node then
        if a.dependent_slot < nodeSlot a.preset m a idx then 7
        else 8 + loopSteps m a (idx + 1) k
      else 6 + loopSteps m a (idx + 1) k

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if a.node == a.head then 3
  else 4 + loopSteps m a 0 (blocksCount m a)

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx, loopSteps m a idx rem ≤ 9 * rem + 3
  | 0, _ => by simp [loopSteps]
  | k + 1, idx => by
    have ih := loopSteps_le m a k (idx + 1)
    unfold loopSteps
    split
    · split <;> omega
    · omega

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  have hl := loopSteps_le m a (blocksCount m a) 0
  unfold expectedSteps stepBound
  split <;> omega

private theorem expectedAccesses_writes_false (m : Lantern.Reference.Memory) (a : Args) :
    ∀ acc ∈ expectedAccesses m a, acc.write = false := by
  have hl : ∀ rem idx acc, acc ∈ loopAccesses m a idx rem → acc.write = false := by
    intro rem
    induction rem with
    | zero => intro idx acc h; simp [loopAccesses] at h
    | succ k ih =>
      intro idx acc h
      simp only [loopAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | hrest
      · rfl
      · split at hrest
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrest
          rcases hrest with rfl | hrest2
          · rfl
          · split at hrest2
            · cases hrest2
            · exact ih (idx + 1) acc hrest2
        · exact ih (idx + 1) acc hrest
  intro acc h
  unfold expectedAccesses at h
  split at h
  · cases h
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl) | hlp
    · rfl
    · rfl
    · exact hl (blocksCount m a) 0 acc hlp

private theorem dataBytes_false_of_all (e : Env) (evs : List Event)
    (hall : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false) :
    dataBytes e false evs =
      ((evs.flatMap Event.accesses).flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
  dsimp only [dataBytes]
  have hf : (evs.flatMap Event.accesses).filter (fun acc => acc.write == false) =
      evs.flatMap Event.accesses := by
    rw [List.filter_eq_self]
    intro acc hacc
    simp [hall acc hacc]
  rw [hf]

private theorem dataBytes_true_nil_of_all (e : Env) (evs : List Event)
    (hall : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false) :
    dataBytes e true evs = [] := by
  dsimp only [dataBytes]
  have hf : (evs.flatMap Event.accesses).filter (fun acc => acc.write == true) = [] := by
    rw [List.filter_eq_nil_iff]
    intro acc hacc
    simp [hall acc hacc]
  rw [hf]; rfl

private theorem calls_eq_nil_of_all (e : Env) (evs : List Event)
    (hnone : ∀ ev ∈ evs, ev.target = none) :
    calls e evs = [] := by
  induction evs with
  | nil => rfl
  | cons ev tl ih =>
    simp only [calls, List.filterMap_cons, hnone ev List.mem_cons_self, Option.map_none]
    exact ih fun x hx => hnone x (List.mem_cons_of_mem _ hx)

private theorem stackUse_eq_zero_of_sp (e : Env) (evs : List Event)
    (hsp : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) :
    stackUse e evs = 0 := by
  unfold stackUse
  have hfold : ∀ (l : List Event) (acc : Nat), (∀ ev ∈ l, ev.sp = e.cpu.reg 2#5) →
      (l.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max acc = acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons ev tl ih =>
      intro acc hl
      have hev : (e.cpu.reg 2#5 - ev.sp).toNat = 0 := by
        rw [hl ev List.mem_cons_self, BitVec.sub_self]; rfl
      simp only [List.map_cons, List.foldl_cons, hev, Nat.max_zero]
      exact ih acc fun x hx => hl x (List.mem_cons_of_mem _ hx)
  exact hfold evs 0 hsp

/-! ## Return-Gadget Evaluations (`0x28..0x2a` and `0x2c..0x2e`) -/

private theorem eval_ret_false (e : Env) (a : Args) (m : SailMachine) (s : CPU)
    (hboard : ScalarBoard m) (hagree : StateAgrees e.canRead m s)
    (hwin : RAMWindow e.base 48) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i)
    (himgRead : ∀ q, Within e.base.toNat 48 q → e.canRead q 1 = true)
    (hpc : s.pc = e.base + BitVec.ofNat 64 0x28)
    (hsp : s.reg 2#5 = e.cpu.reg 2#5)
    (hra : s.reg 1#5 = e.cpu.reg 1#5) (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf evs,
      SailWalk e.canRead m s mf sf evs ∧
      (sf.reg 10#5).toNat = 0 ∧
      sf.mem = s.mem ∧
      Returned e ⟨mf, sf⟩ ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none := by
  obtain ⟨m1, hm1, hb1, hag1⟩ :=
    step_28 a.preset m s e.base hagree hboard hwin hba himg himgRead hpc
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s i28 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x2a := by
    rw [hs1_eq, cpuStep_28, cpuPut_pc, cpuAdvance_pc, hpc, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [hs1_eq, cpuStep_28, cpuPut_mem, cpuAdvance_mem]
  have hs1_img : ∀ i < 48, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs1_mem]; exact himg
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep_28, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra]
  have hs1_ra_even : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_ra]; exact hra_even
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuStep_28, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp]
  have hs1_a0 : s1.reg 10#5 = 0#64 := by
    rw [hs1_eq, cpuStep_28, cpuPut_reg_eq _ (by decide)]
  obtain ⟨mf, hmf, _hbf, hagf⟩ :=
    step_jr a.preset m1 s1 e.base 0x2a (Or.inl rfl) hag1 hb1 hwin hba hs1_img himgRead hs1_pc hs1_ra_even
  obtain ⟨sf, hsf_eq⟩ : ∃ sf, sf = cpuStep s1 ijr := ⟨_, rfl⟩
  rw [← hsf_eq] at hagf
  have hsf_pc : sf.pc = e.cpu.reg 1#5 := by rw [hsf_eq, cpuStep_jr, hs1_ra]
  have hsf_mem : sf.mem = s.mem := by rw [hsf_eq, cpuStep_jr]; exact hs1_mem
  have hsf_a0 : sf.reg 10#5 = 0#64 := by rw [hsf_eq, cpuStep_jr, cpu_with_pc_reg]; exact hs1_a0
  have hsf_pres : ∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    rw [hsf_eq, cpuStep_jr, cpu_with_pc_reg, hs1_eq, cpuStep_28,
        cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_10 hr), cpuAdvance_reg]
    exact hpres r hr
  refine ⟨mf, sf, [⟨s.pc, s.reg 2#5, dataAccessesAt s i28, none⟩,
                  ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 ijr, none⟩],
    .step rfl hm1 hs1_eq hag1 (.last rfl hmf hsf_eq hagf), ?_, hsf_mem, ⟨hsf_pc, hsf_pres⟩,
    by simp [dataAccessesAt], rfl, ?_⟩
  · rw [hsf_a0]; rfl
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact ⟨hsp, rfl⟩
    · exact ⟨hs1_sp, rfl⟩

private theorem eval_ret_true (e : Env) (a : Args) (m : SailMachine) (s : CPU)
    (hboard : ScalarBoard m) (hagree : StateAgrees e.canRead m s)
    (hwin : RAMWindow e.base 48) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < 48, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i)
    (himgRead : ∀ q, Within e.base.toNat 48 q → e.canRead q 1 = true)
    (hpc : s.pc = e.base + BitVec.ofNat 64 0x2c)
    (hsp : s.reg 2#5 = e.cpu.reg 2#5)
    (hra : s.reg 1#5 = e.cpu.reg 1#5) (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf evs,
      SailWalk e.canRead m s mf sf evs ∧
      (sf.reg 10#5).toNat = 1 ∧
      sf.mem = s.mem ∧
      Returned e ⟨mf, sf⟩ ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none := by
  obtain ⟨m1, hm1, hb1, hag1⟩ :=
    step_2c a.preset m s e.base hagree hboard hwin hba himg himgRead hpc
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s i2c := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x2e := by
    rw [hs1_eq, cpuStep_2c, cpuPut_pc, cpuAdvance_pc, hpc, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [hs1_eq, cpuStep_2c, cpuPut_mem, cpuAdvance_mem]
  have hs1_img : ∀ i < 48, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs1_mem]; exact himg
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep_2c, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra]
  have hs1_ra_even : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_ra]; exact hra_even
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuStep_2c, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp]
  have hs1_a0 : s1.reg 10#5 = 1#64 := by
    rw [hs1_eq, cpuStep_2c, cpuPut_reg_eq _ (by decide)]
  obtain ⟨mf, hmf, _hbf, hagf⟩ :=
    step_jr a.preset m1 s1 e.base 0x2e (Or.inr rfl) hag1 hb1 hwin hba hs1_img himgRead hs1_pc hs1_ra_even
  obtain ⟨sf, hsf_eq⟩ : ∃ sf, sf = cpuStep s1 ijr := ⟨_, rfl⟩
  rw [← hsf_eq] at hagf
  have hsf_pc : sf.pc = e.cpu.reg 1#5 := by rw [hsf_eq, cpuStep_jr, hs1_ra]
  have hsf_mem : sf.mem = s.mem := by rw [hsf_eq, cpuStep_jr]; exact hs1_mem
  have hsf_a0 : sf.reg 10#5 = 1#64 := by rw [hsf_eq, cpuStep_jr, cpu_with_pc_reg]; exact hs1_a0
  have hsf_pres : ∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    rw [hsf_eq, cpuStep_jr, cpu_with_pc_reg, hs1_eq, cpuStep_2c,
        cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_10 hr), cpuAdvance_reg]
    exact hpres r hr
  refine ⟨mf, sf, [⟨s.pc, s.reg 2#5, dataAccessesAt s i2c, none⟩,
                  ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 ijr, none⟩],
    .step rfl hm1 hs1_eq hag1 (.last rfl hmf hsf_eq hagf), ?_, hsf_mem, ⟨hsf_pc, hsf_pres⟩,
    by simp [dataAccessesAt], rfl, ?_⟩
  · rw [hsf_a0]; rfl
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact ⟨hsp, rfl⟩
    · exact ⟨hs1_sp, rfl⟩

/-! ## Loop Evaluation -/

private theorem eval_loop (e : Env) (refMem : Lantern.Reference.Memory) (a : Args)
    (hwin : RAMWindow e.base 48) (hba : e.base.toNat % 4 = 0)
    (himgRead : ∀ q, Within e.base.toNat 48 q → e.canRead q 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hread : ∀ q, spec.readable refMem a q → e.canRead q 1 = true)
    (hstore_al : a.store % 8 = 0) (hbo_al : blocksPartOffset refMem a % 8 = 0)
    (hfit_base : Fits (blocksBase refMem a) (blocksCount refMem a * blockNodeSize a.preset))
    (hnode_lt : a.node < 2 ^ 64) (hdep_lt : a.dependent_slot < 2 ^ 64)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∀ rem idx m s,
      idx + rem = blocksCount refMem a →
      ScalarBoard m →
      StateAgrees e.canRead m s →
      s.mem = refMem →
      (∀ i < 48, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i) →
      s.pc = e.base + BitVec.ofNat 64 0x0e →
      s.reg 2#5 = e.cpu.reg 2#5 →
      s.reg 1#5 = e.cpu.reg 1#5 →
      s.reg 11#5 = addr a.node →
      s.reg 12#5 = addr a.dependent_slot →
      s.reg 14#5 = addr (blockNodeAddr a.preset refMem a idx) →
      s.reg 15#5 = BitVec.ofNat 64 rem →
      (∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf sf evs,
        SailWalk e.canRead m s mf sf evs ∧
        (sf.reg 10#5).toNat = (if hasChildAfter refMem a idx rem then 1 else 0) ∧
        sf.mem = refMem ∧
        Returned e ⟨mf, sf⟩ ∧
        evs.flatMap Event.accesses = loopAccesses refMem a idx rem ∧
        evs.length = loopSteps refMem a idx rem ∧
        ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none
  | 0, idx, m, s, _hsum, hb, hag, hmem, himg, hpc, hsp, hra, _hx11, _hx12, _hx14, hx15, hpres => by
    obtain ⟨m1, hm1, hb1, hag1⟩ := step_0e a.preset m s e.base hag hb hwin hba himg himgRead hpc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s i0e := ⟨_, rfl⟩
    rw [← hs1_eq] at hag1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x28 := by
      rw [hs1_eq, cpuStep_0e]; simp [hx15, hpc, BitVec.add_assoc]
    have hs1_mem : s1.mem = refMem := by
      rw [hs1_eq, cpuStep_0e, cpu_pc_branch_mem, hmem]
    have hs1_img : ∀ i < 48, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      rw [hs1_mem, ← hmem]; exact himg
    have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs1_eq, cpuStep_0e, cpu_pc_branch_reg, hsp]
    have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_eq, cpuStep_0e, cpu_pc_branch_reg, hra]
    have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs1_eq, cpuStep_0e, cpu_pc_branch_reg]; exact hpres r hr
    obtain ⟨mf, sf, evs_ret, hw_ret, ha0_ret, hmem_ret, hret, hacc_ret, hlen_ret, hlow_ret⟩ :=
      eval_ret_false e a m1 s1 hb1 hag1 hwin hba hs1_img himgRead hs1_pc hs1_sp hs1_ra hra_even hs1_pres
    refine ⟨mf, sf, ⟨s.pc, s.reg 2#5, dataAccessesAt s i0e, none⟩ :: evs_ret,
      .step rfl hm1 hs1_eq hag1 hw_ret, ?_, hmem_ret.trans hs1_mem, hret, ?_, ?_, ?_⟩
    · simp [hasChildAfter, ha0_ret]
    · simp [dataAccessesAt, hacc_ret, loopAccesses]
    · simp [hlen_ret, loopSteps]
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | htl
      · exact ⟨hsp, rfl⟩
      · exact hlow_ret ev htl
  | k + 1, idx, m, s, hsum, hb, hag, hmem, himg, hpc, hsp, hra, hx11, hx12, hx14, hx15, hpres => by
    have hidx_lt : idx < blocksCount refMem a := by omega
    have hpar_fit := fits_node_parent hfit_base hidx_lt
    have hsl_fit := fits_node_slot hfit_base hidx_lt
    have hpar_lt : blockNodeAddr a.preset refMem a idx + 80 < 2 ^ 64 := by
      unfold Fits BLOCK_NODE_PARENT at hpar_fit; omega
    have hsl_lt : blockNodeAddr a.preset refMem a idx + 64 < 2 ^ 64 := by
      unfold Fits BLOCK_NODE_SLOT at hsl_fit; omega
    have hperm_par := perm_node_field hfit_base hread hidx_lt (off := BLOCK_NODE_PARENT)
      (by unfold BLOCK_NODE_PARENT; cases a.preset <;> decide)
    have hperm_sl := perm_node_field hfit_base hread hidx_lt (off := BLOCK_NODE_SLOT)
      (by unfold BLOCK_NODE_SLOT; cases a.preset <;> decide)
    have hnode_al := blockNodeAddr_mod8 (p := a.preset) hstore_al hbo_al idx
    have hpar_al : (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PARENT) % 8 = 0 := by
      unfold BLOCK_NODE_PARENT; omega
    have hsl_al : (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT) % 8 = 0 := by
      unfold BLOCK_NODE_SLOT; omega
    have hnext_addr : blockNodeAddr a.preset refMem a idx + blockNodeSize a.preset =
        blockNodeAddr a.preset refMem a (idx + 1) := by
      unfold blockNodeAddr; rw [Nat.succ_mul]; omega
    have hk_ne : s.reg 15#5 ≠ 0#64 := by
      rw [hx15]; intro heq
      have hnat := congrArg BitVec.toNat heq
      have hcnt_lt : blocksCount refMem a < 2 ^ 64 := Lantern.Reference.IsValidDependentRoot.u64At_lt refMem _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at hnat
      have h0t : (0#64 : Addr).toNat = 0 := rfl
      rw [h0t] at hnat; omega
    -- 0x0e: c.beqz a5 (not taken)
    obtain ⟨m1, hm1, hb1, hag1⟩ := step_0e a.preset m s e.base hag hb hwin hba himg himgRead hpc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s i0e := ⟨_, rfl⟩
    rw [← hs1_eq] at hag1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x10 := by
      rw [hs1_eq, cpuStep_0e]; simp [hk_ne, cpuAdvance_pc, hpc, BitVec.add_assoc]
    have hs1_mem : s1.mem = refMem := by rw [hs1_eq, cpuStep_0e, cpu_pc_branch_mem, hmem]
    have hs1_img : ∀ i < 48, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      rw [hs1_mem, ← hmem]; exact himg
    have hs1_reg : ∀ r, s1.reg r = s.reg r := fun r => by
      rw [hs1_eq, cpuStep_0e, cpu_pc_branch_reg]
    -- 0x10: ld a6, 0x50(a4)
    have haddr_par64 : s1.reg 14#5 + 80#64 = addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PARENT) := by
      rw [hs1_reg, hx14]
      simpa [BLOCK_NODE_PARENT] using addr_add_nat (blockNodeAddr a.preset refMem a idx) 80 hpar_lt
    have haddr_par : s1.reg 14#5 + (80#12 : BitVec 12).signExtend 64 =
        addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PARENT) := haddr_par64
    obtain ⟨m2, hm2, hb2, hag2⟩ := step_load64 a.preset m1 s1 e.base 0x10 (by decide) (by decide)
      0x05073803#32 (lw_10 _) (not_rvc_10 _) 80#12 14#5 16#5 i10 rfl (dec_10 m1 hb1)
      (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PARENT) hpar_fit hpar_al haddr_par
      hag1 hb1 hwin hba hs1_img himgRead hrw hs1_pc hperm_par
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i10 := ⟨_, rfl⟩
    have hs2_simp : s2 = cpuPut (cpuAdvance s1 4) 16#5
        (read64Mem s1.mem (addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PARENT))) := by
      rw [hs2_eq, cpuStep_10, haddr_par64]
    rw [← hs2_simp, hs2_eq] at hag2
    rw [← hs2_eq] at hag2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x14 := by
      rw [hs2_simp, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = refMem := by rw [hs2_simp, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_img : ∀ i < 48, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      rw [hs2_mem, ← hmem]; exact himg
    have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hsp]
    have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hra]
    have hs2_x11 : s2.reg 11#5 = addr a.node := by
      rw [hs2_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hx11]
    have hs2_x12 : s2.reg 12#5 = addr a.dependent_slot := by
      rw [hs2_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hx12]
    have hs2_x14 : s2.reg 14#5 = addr (blockNodeAddr a.preset refMem a idx) := by
      rw [hs2_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hx14]
    have hs2_x15 : s2.reg 15#5 = BitVec.ofNat 64 (k + 1) := by
      rw [hs2_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hx15]
    have hs2_x16 : s2.reg 16#5 = addr (nodeParent a.preset refMem a idx) := by
      rw [hs2_simp, cpuPut_reg_eq _ (by decide), hs1_mem]
      unfold nodeParent; exact read64Mem_eq_ofNat_u64At refMem _ hpar_fit
    have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      rw [hs2_simp, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_16 hr), cpuAdvance_reg, hs1_reg]
      exact hpres r hr
    have hev_10_acc : dataAccessesAt s1 i10 =
        [⟨false, addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PARENT), 8⟩] := by
      simp only [dataAccessesAt]; rw [haddr_par64]
    -- 0x14: bne a6, a1, +12
    obtain ⟨m3, hm3, hb3, hag3⟩ := step_14 a.preset m2 s2 e.base hag2 hb2 hwin hba hs2_img himgRead hs2_pc
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i14 := ⟨_, rfl⟩
    rw [← hs3_eq] at hag3
    have hs3_mem : s3.mem = refMem := by rw [hs3_eq, cpuStep_14, cpu_pc_branch_mem, hs2_mem]
    have hs3_img : ∀ i < 48, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      rw [hs3_mem, ← hmem]; exact himg
    have hs3_reg : ∀ r, s3.reg r = s2.reg r := fun r => by
      rw [hs3_eq, cpuStep_14, cpu_pc_branch_reg]
    have hpar_iff : s2.reg 16#5 = s2.reg 11#5 ↔ nodeParent a.preset refMem a idx = a.node := by
      rw [hs2_x16, hs2_x11]
      have hnp_lt : nodeParent a.preset refMem a idx < 2 ^ 64 :=
        Lantern.Reference.IsValidDependentRoot.u64At_lt refMem _
      constructor
      · intro heq
        have hnat := congrArg BitVec.toNat heq
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnp_lt, Nat.mod_eq_of_lt hnode_lt] at hnat
        exact hnat
      · intro heq; rw [heq]
    by_cases hpar_eq : nodeParent a.preset refMem a idx = a.node
    · -- Parent matches
      have hpar_reg : s2.reg 16#5 = s2.reg 11#5 := hpar_iff.mpr hpar_eq
      have hpar_not_ne : ¬(s2.reg 16#5 ≠ s2.reg 11#5) := fun h => h hpar_reg
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x18 := by
        rw [hs3_eq, cpuStep_14]; simp [hpar_not_ne, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]
      -- 0x18: ld a6, 0x40(a4)
      have haddr_sl64 : s3.reg 14#5 + 64#64 = addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT) := by
        rw [hs3_reg, hs2_x14]
        simpa [BLOCK_NODE_SLOT] using addr_add_nat (blockNodeAddr a.preset refMem a idx) 64 hsl_lt
      have haddr_sl : s3.reg 14#5 + (64#12 : BitVec 12).signExtend 64 =
          addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT) := haddr_sl64
      obtain ⟨m4, hm4, hb4, hag4⟩ := step_load64 a.preset m3 s3 e.base 0x18 (by decide) (by decide)
        0x04073803#32 (lw_18 _) (not_rvc_18 _) 64#12 14#5 16#5 i18 rfl (dec_18 m3 hb3)
        (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT) hsl_fit hsl_al haddr_sl
        hag3 hb3 hwin hba hs3_img himgRead hrw hs3_pc hperm_sl
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 i18 := ⟨_, rfl⟩
      have hs4_simp : s4 = cpuPut (cpuAdvance s3 4) 16#5
          (read64Mem s3.mem (addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT))) := by
        rw [hs4_eq, cpuStep_18, haddr_sl64]
      rw [← hs4_simp] at hag4
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x1c := by
        rw [hs4_simp, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
      have hs4_mem : s4.mem = refMem := by rw [hs4_simp, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_img : ∀ i < 48, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        rw [hs4_mem, ← hmem]; exact himg
      have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs4_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_sp]
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_ra]
      have hs4_x11 : s4.reg 11#5 = addr a.node := by
        rw [hs4_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x11]
      have hs4_x12 : s4.reg 12#5 = addr a.dependent_slot := by
        rw [hs4_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x12]
      have hs4_x14 : s4.reg 14#5 = addr (blockNodeAddr a.preset refMem a idx) := by
        rw [hs4_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x14]
      have hs4_x15 : s4.reg 15#5 = BitVec.ofNat 64 (k + 1) := by
        rw [hs4_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x15]
      have hs4_x16 : s4.reg 16#5 = addr (nodeSlot a.preset refMem a idx) := by
        rw [hs4_simp, cpuPut_reg_eq _ (by decide), hs3_mem]
        unfold nodeSlot; exact read64Mem_eq_ofNat_u64At refMem _ hsl_fit
      have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        rw [hs4_simp, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_16 hr),
          cpuAdvance_reg, hs3_reg]
        exact hs2_pres r hr
      have hev_18_acc : dataAccessesAt s3 i18 =
          [⟨false, addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT), 8⟩] := by
        simp only [dataAccessesAt]; rw [haddr_sl64]
      -- 0x1c: bltu a2, a6, +16
      obtain ⟨m5, hm5, hb5, hag5⟩ := step_1c a.preset m4 s4 e.base hag4 hb4 hwin hba hs4_img himgRead hs4_pc
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 i1c := ⟨_, rfl⟩
      rw [← hs5_eq] at hag5
      have hs5_mem : s5.mem = refMem := by rw [hs5_eq, cpuStep_1c, cpu_pc_branch_mem, hs4_mem]
      have hs5_img : ∀ i < 48, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        rw [hs5_mem, ← hmem]; exact himg
      have hs5_reg : ∀ r, s5.reg r = s4.reg r := fun r => by
        rw [hs5_eq, cpuStep_1c, cpu_pc_branch_reg]
      have hsl_iff : (s4.reg 12#5).toNat < (s4.reg 16#5).toNat ↔
          a.dependent_slot < nodeSlot a.preset refMem a idx := by
        rw [hs4_x12, hs4_x16]
        have hns_lt : nodeSlot a.preset refMem a idx < 2 ^ 64 :=
          Lantern.Reference.IsValidDependentRoot.u64At_lt refMem _
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdep_lt, Nat.mod_eq_of_lt hns_lt]
      by_cases hsl_lt : a.dependent_slot < nodeSlot a.preset refMem a idx
      · -- Slot > dependent_slot: branch to 0x2c (return 1)
        have hsl_reg : (s4.reg 12#5).toNat < (s4.reg 16#5).toNat := hsl_iff.mpr hsl_lt
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x2c := by
          rw [hs5_eq, cpuStep_1c]; simp [hsl_reg, hs4_pc, BitVec.add_assoc]
        have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := (hs5_reg 2#5).trans hs4_sp
        have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := (hs5_reg 1#5).trans hs4_ra
        have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
          fun r hr => (hs5_reg _).trans (hs4_pres r hr)
        obtain ⟨mf, sf, evs_ret, hw_ret, ha0_ret, hmem_ret, hret, hacc_ret, hlen_ret, hlow_ret⟩ :=
          eval_ret_true e a m5 s5 hb5 hag5 hwin hba hs5_img himgRead hs5_pc hs5_sp hs5_ra hra_even hs5_pres
        let evs5 : List Event :=
          [⟨s.pc, s.reg 2#5, dataAccessesAt s i0e, none⟩,
           ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i10, none⟩,
           ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i14, none⟩,
           ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i18, none⟩,
           ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i1c, none⟩]
        refine ⟨mf, sf, evs5 ++ evs_ret,
          .step rfl hm1 hs1_eq hag1 (.step rfl hm2 hs2_eq hag2
            (.step rfl hm3 hs3_eq hag3 (.step rfl hm4 hs4_eq hag4
              (.step rfl hm5 hs5_eq hag5 hw_ret)))), ?_, hmem_ret.trans hs5_mem, hret, ?_, ?_, ?_⟩
        · simp [hasChildAfter, hpar_eq, hsl_lt, ha0_ret]
        · dsimp only [evs5]
          simp [dataAccessesAt, haddr_par64, haddr_sl64, hacc_ret, loopAccesses, hpar_eq, hsl_lt]
        · dsimp only [evs5]; simp [hlen_ret, loopSteps, hpar_eq, hsl_lt]
        · intro ev hev
          rw [List.mem_append] at hev
          rcases hev with h5 | htl
          · simp only [evs5, List.mem_cons, List.not_mem_nil, or_false] at h5
            rcases h5 with rfl | rfl | rfl | rfl | rfl
            · exact ⟨hsp, rfl⟩
            · exact ⟨(hs1_reg 2#5).trans hsp, rfl⟩
            · exact ⟨hs2_sp, rfl⟩
            · exact ⟨(hs3_reg 2#5).trans hs2_sp, rfl⟩
            · exact ⟨hs4_sp, rfl⟩
          · exact hlow_ret ev htl
      · -- Slot ≤ dependent_slot: fall through to 0x20
        have hsl_not_reg : ¬((s4.reg 12#5).toNat < (s4.reg 16#5).toNat) := mt hsl_iff.mp hsl_lt
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x20 := by
          rw [hs5_eq, cpuStep_1c]; simp [hsl_not_reg, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]
        -- 0x20: addi a4, a4, blockNodeSize
        obtain ⟨m6, hm6, hb6, hag6⟩ := step_20 a.preset m5 s5 e.base hag5 hb5 hwin hba hs5_img himgRead hs5_pc
        obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 (i20 a.preset) := ⟨_, rfl⟩
        rw [← hs6_eq] at hag6
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x24 := by
          rw [hs6_eq, cpuStep_20, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
        have hs6_mem : s6.mem = refMem := by
          rw [hs6_eq, cpuStep_20, cpuPut_mem, cpuAdvance_mem, hs5_mem]
        have hs6_img : ∀ i < 48, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
          rw [hs6_mem, ← hmem]; exact himg
        have hs6_x14 : s6.reg 14#5 = addr (blockNodeAddr a.preset refMem a (idx + 1)) := by
          rw [hs6_eq, cpuStep_20, cpuPut_reg_eq _ (by decide), hs5_reg, hs4_x14]
          have hse : ((BitVec.ofNat 12 (blockNodeSize a.preset)).signExtend 64) =
              BitVec.ofNat 64 (blockNodeSize a.preset) := by cases a.preset <;> decide
          rw [hse, addr_add_always, hnext_addr]
        have hs6_x15 : s6.reg 15#5 = BitVec.ofNat 64 (k + 1) := by
          rw [hs6_eq, cpuStep_20, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_x15]
        have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs6_eq, cpuStep_20, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_sp]
        have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs6_eq, cpuStep_20, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_ra]
        have hs6_x11 : s6.reg 11#5 = addr a.node := by
          rw [hs6_eq, cpuStep_20, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_x11]
        have hs6_x12 : s6.reg 12#5 = addr a.dependent_slot := by
          rw [hs6_eq, cpuStep_20, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_x12]
        have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr
          rw [hs6_eq, cpuStep_20, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_14 hr),
            cpuAdvance_reg, hs5_reg]
          exact hs4_pres r hr
        -- 0x24: c.addi a5, -1
        obtain ⟨m7, hm7, hb7, hag7⟩ := step_24 a.preset m6 s6 e.base hag6 hb6 hwin hba hs6_img himgRead hs6_pc
        obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 i24 := ⟨_, rfl⟩
        rw [← hs7_eq] at hag7
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x26 := by
          rw [hs7_eq, cpuStep_24, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc]; rfl
        have hs7_mem : s7.mem = refMem := by rw [hs7_eq, cpuStep_24, cpuPut_mem, cpuAdvance_mem, hs6_mem]
        have hs7_img : ∀ i < 48, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
          rw [hs7_mem, ← hmem]; exact himg
        have hs7_x15 : s7.reg 15#5 = BitVec.ofNat 64 k := by
          rw [hs7_eq, cpuStep_24, cpuPut_reg_eq _ (by decide), hs6_x15]
          exact bitvec_succ_add_neg1 k
        have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs7_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_sp]
        have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs7_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_ra]
        have hs7_x11 : s7.reg 11#5 = addr a.node := by
          rw [hs7_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x11]
        have hs7_x12 : s7.reg 12#5 = addr a.dependent_slot := by
          rw [hs7_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x12]
        have hs7_x14 : s7.reg 14#5 = addr (blockNodeAddr a.preset refMem a (idx + 1)) := by
          rw [hs7_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x14]
        have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr
          rw [hs7_eq, cpuStep_24, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_15 hr),
            cpuAdvance_reg]
          exact hs6_pres r hr
        -- 0x26: c.j -24
        obtain ⟨m8, hm8, hb8, hag8⟩ := step_26 a.preset m7 s7 e.base hag7 hb7 hwin hba hs7_img himgRead hs7_pc
        obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 i26 := ⟨_, rfl⟩
        rw [← hs8_eq] at hag8
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x0e := by
          rw [hs8_eq, cpuStep_26, hs7_pc, BitVec.add_assoc]; rfl
        have hs8_mem : s8.mem = refMem := by rw [hs8_eq, cpuStep_26]; exact hs7_mem
        have hs8_img : ∀ i < 48, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
          rw [hs8_mem, ← hmem]; exact himg
        have hs8_reg : ∀ r, s8.reg r = s7.reg r := fun _ => by rw [hs8_eq, cpuStep_26, cpu_with_pc_reg]
        obtain ⟨mf, sf, evs_tail, hw_tail, ha0_tail, hmem_tail, hret, hacc_tail, hlen_tail, hlow_tail⟩ :=
          eval_loop e refMem a hwin hba himgRead hrw hread hstore_al hbo_al hfit_base hnode_lt hdep_lt hra_even
            k (idx + 1) m8 s8 (by omega) hb8 hag8 hs8_mem hs8_img hs8_pc
            ((hs8_reg _).trans hs7_sp) ((hs8_reg _).trans hs7_ra)
            ((hs8_reg _).trans hs7_x11) ((hs8_reg _).trans hs7_x12)
            ((hs8_reg _).trans hs7_x14) ((hs8_reg _).trans hs7_x15)
            (fun r hr => (hs8_reg _).trans (hs7_pres r hr))
        let evs8 : List Event :=
          [⟨s.pc, s.reg 2#5, dataAccessesAt s i0e, none⟩,
           ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i10, none⟩,
           ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i14, none⟩,
           ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i18, none⟩,
           ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i1c, none⟩,
           ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (i20 a.preset), none⟩,
           ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i24, none⟩,
           ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i26, none⟩]
        refine ⟨mf, sf, evs8 ++ evs_tail,
          .step rfl hm1 hs1_eq hag1 (.step rfl hm2 hs2_eq hag2
            (.step rfl hm3 hs3_eq hag3 (.step rfl hm4 hs4_eq hag4
              (.step rfl hm5 hs5_eq hag5 (.step rfl hm6 hs6_eq hag6
                (.step rfl hm7 hs7_eq hag7 (.step rfl hm8 hs8_eq hag8 hw_tail))))))),
          ?_, hmem_tail, hret, ?_, ?_, ?_⟩
        · simp [hasChildAfter, hpar_eq, hsl_lt, ha0_tail]
        · dsimp only [evs8]
          cases a.preset <;> simp [dataAccessesAt, haddr_par64, haddr_sl64, hacc_tail, loopAccesses, hpar_eq, hsl_lt]
        · dsimp only [evs8]; simp [hlen_tail, loopSteps, hpar_eq, hsl_lt]; omega
        · intro ev hev
          rw [List.mem_append] at hev
          rcases hev with h8 | htl
          · simp only [evs8, List.mem_cons, List.not_mem_nil, or_false] at h8
            rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨hsp, rfl⟩
            · exact ⟨(hs1_reg 2#5).trans hsp, rfl⟩
            · exact ⟨hs2_sp, rfl⟩
            · exact ⟨(hs3_reg 2#5).trans hs2_sp, rfl⟩
            · exact ⟨hs4_sp, rfl⟩
            · exact ⟨(hs5_reg 2#5).trans hs4_sp, rfl⟩
            · exact ⟨hs6_sp, rfl⟩
            · exact ⟨hs7_sp, rfl⟩
          · exact hlow_tail ev htl
    · -- Parent mismatch: branch to 0x20
      have hpar_ne : s2.reg 16#5 ≠ s2.reg 11#5 := mt hpar_iff.mp hpar_eq
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x20 := by
        rw [hs3_eq, cpuStep_14]; simp [hpar_ne, hs2_pc, BitVec.add_assoc]
      -- 0x20: addi a4, a4, blockNodeSize
      obtain ⟨m4, hm4, hb4, hag4⟩ := step_20 a.preset m3 s3 e.base hag3 hb3 hwin hba hs3_img himgRead hs3_pc
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 (i20 a.preset) := ⟨_, rfl⟩
      rw [← hs4_eq] at hag4
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x24 := by
        rw [hs4_eq, cpuStep_20, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
      have hs4_mem : s4.mem = refMem := by
        rw [hs4_eq, cpuStep_20, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_img : ∀ i < 48, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        rw [hs4_mem, ← hmem]; exact himg
      have hs4_x14 : s4.reg 14#5 = addr (blockNodeAddr a.preset refMem a (idx + 1)) := by
        rw [hs4_eq, cpuStep_20, cpuPut_reg_eq _ (by decide), hs3_reg, hs2_x14]
        have hse : ((BitVec.ofNat 12 (blockNodeSize a.preset)).signExtend 64) =
            BitVec.ofNat 64 (blockNodeSize a.preset) := by cases a.preset <;> decide
        rw [hse, addr_add_always, hnext_addr]
      have hs4_x15 : s4.reg 15#5 = BitVec.ofNat 64 (k + 1) := by
        rw [hs4_eq, cpuStep_20, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x15]
      have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs4_eq, cpuStep_20, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_sp]
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_eq, cpuStep_20, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_ra]
      have hs4_x11 : s4.reg 11#5 = addr a.node := by
        rw [hs4_eq, cpuStep_20, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x11]
      have hs4_x12 : s4.reg 12#5 = addr a.dependent_slot := by
        rw [hs4_eq, cpuStep_20, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x12]
      have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        rw [hs4_eq, cpuStep_20, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_14 hr),
          cpuAdvance_reg, hs3_reg]
        exact hs2_pres r hr
      -- 0x24: c.addi a5, -1
      obtain ⟨m5, hm5, hb5, hag5⟩ := step_24 a.preset m4 s4 e.base hag4 hb4 hwin hba hs4_img himgRead hs4_pc
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 i24 := ⟨_, rfl⟩
      rw [← hs5_eq] at hag5
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x26 := by
        rw [hs5_eq, cpuStep_24, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
      have hs5_mem : s5.mem = refMem := by rw [hs5_eq, cpuStep_24, cpuPut_mem, cpuAdvance_mem, hs4_mem]
      have hs5_img : ∀ i < 48, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        rw [hs5_mem, ← hmem]; exact himg
      have hs5_x15 : s5.reg 15#5 = BitVec.ofNat 64 k := by
        rw [hs5_eq, cpuStep_24, cpuPut_reg_eq _ (by decide), hs4_x15]
        exact bitvec_succ_add_neg1 k
      have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs5_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_sp]
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs5_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_ra]
      have hs5_x11 : s5.reg 11#5 = addr a.node := by
        rw [hs5_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_x11]
      have hs5_x12 : s5.reg 12#5 = addr a.dependent_slot := by
        rw [hs5_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_x12]
      have hs5_x14 : s5.reg 14#5 = addr (blockNodeAddr a.preset refMem a (idx + 1)) := by
        rw [hs5_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_x14]
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        rw [hs5_eq, cpuStep_24, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_15 hr),
          cpuAdvance_reg]
        exact hs4_pres r hr
      -- 0x26: c.j -24
      obtain ⟨m6, hm6, hb6, hag6⟩ := step_26 a.preset m5 s5 e.base hag5 hb5 hwin hba hs5_img himgRead hs5_pc
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 i26 := ⟨_, rfl⟩
      rw [← hs6_eq] at hag6
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x0e := by
        rw [hs6_eq, cpuStep_26, hs5_pc, BitVec.add_assoc]; rfl
      have hs6_mem : s6.mem = refMem := by rw [hs6_eq, cpuStep_26]; exact hs5_mem
      have hs6_img : ∀ i < 48, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        rw [hs6_mem, ← hmem]; exact himg
      have hs6_reg : ∀ r, s6.reg r = s5.reg r := fun _ => by rw [hs6_eq, cpuStep_26, cpu_with_pc_reg]
      obtain ⟨mf, sf, evs_tail, hw_tail, ha0_tail, hmem_tail, hret, hacc_tail, hlen_tail, hlow_tail⟩ :=
        eval_loop e refMem a hwin hba himgRead hrw hread hstore_al hbo_al hfit_base hnode_lt hdep_lt hra_even
          k (idx + 1) m6 s6 (by omega) hb6 hag6 hs6_mem hs6_img hs6_pc
          ((hs6_reg _).trans hs5_sp) ((hs6_reg _).trans hs5_ra)
          ((hs6_reg _).trans hs5_x11) ((hs6_reg _).trans hs5_x12)
          ((hs6_reg _).trans hs5_x14) ((hs6_reg _).trans hs5_x15)
          (fun r hr => (hs6_reg _).trans (hs5_pres r hr))
      let evs6 : List Event :=
        [⟨s.pc, s.reg 2#5, dataAccessesAt s i0e, none⟩,
         ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i10, none⟩,
         ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i14, none⟩,
         ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (i20 a.preset), none⟩,
         ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i24, none⟩,
         ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i26, none⟩]
      refine ⟨mf, sf, evs6 ++ evs_tail,
        .step rfl hm1 hs1_eq hag1 (.step rfl hm2 hs2_eq hag2
          (.step rfl hm3 hs3_eq hag3 (.step rfl hm4 hs4_eq hag4
            (.step rfl hm5 hs5_eq hag5 (.step rfl hm6 hs6_eq hag6 hw_tail))))),
        ?_, hmem_tail, hret, ?_, ?_, ?_⟩
      · simp [hasChildAfter, hpar_eq, ha0_tail]
      · dsimp only [evs6]
        cases a.preset <;> simp [dataAccessesAt, haddr_par64, hacc_tail, loopAccesses, hpar_eq]
      · dsimp only [evs6]; simp [hlen_tail, loopSteps, hpar_eq]; omega
      · intro ev hev
        rw [List.mem_append] at hev
        rcases hev with h6 | htl
        · simp only [evs6, List.mem_cons, List.not_mem_nil, or_false] at h6
          rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hsp, rfl⟩
          · exact ⟨(hs1_reg 2#5).trans hsp, rfl⟩
          · exact ⟨hs2_sp, rfl⟩
          · exact ⟨(hs3_reg 2#5).trans hs2_sp, rfl⟩
          · exact ⟨hs4_sp, rfl⟩
          · exact ⟨hs5_sp, rfl⟩
        · exact hlow_tail ev htl

/-! ## Whole-Function Execution (`eval_fn`) -/

private theorem eval_fn (e : Env) (refMem : Lantern.Reference.Memory) (a : Args)
    (ent : spec.entry refMem a)
    (hvMatch : VariantMatch e a.preset)
    (adm : Admissible (argsList a) (spec.stackBound .riscv64 refMem a)
      (spec.readable refMem a) (spec.writable refMem a) e refMem) :
    ∃ mf sf evs,
      SailWalk e.canRead e.sail e.cpu mf sf evs ∧
      (sf.reg 10#5).toNat = (if expectedBool refMem a then 1 else 0) ∧
      sf.mem = refMem ∧
      Returned e ⟨mf, sf⟩ ∧
      evs.flatMap Event.accesses = expectedAccesses refMem a ∧
      evs.length = expectedSteps refMem a ∧
      ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none := by
  rcases hvMatch with ⟨v, _hv, hvp, htb, heoff, hbd_prop, hvw_prop, hpl_prop, himg_prop, hrw, hexec_prop⟩
  have hboard : ScalarBoard e.sail := by rw [← hbd_prop]; exact adm.board
  have hagree : StateAgrees e.canRead e.sail e.cpu := by rw [← hvw_prop]; exact adm.view
  have hplaced : RAMWindow e.base 48 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 48, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte v.preset i := by
    rw [← hpl_prop]; exact adm.placed
  rcases hplaced with ⟨hwin, hba, himg⟩
  have himgRead : ∀ q, Within e.base.toNat 48 q → e.canRead q 1 = true := by
    rw [← himg_prop]; exact adm.imageRead
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    have := adm.pc; rw [heoff] at this; exact this
  have hx10 : e.cpu.reg 10#5 = addr a.store := adm.argRegs 0 (by rw [show (argsList a).length = 4 from rfl]; decide)
  have hx11 : e.cpu.reg 11#5 = addr a.node := adm.argRegs 1 (by rw [show (argsList a).length = 4 from rfl]; decide)
  have hx12 : e.cpu.reg 12#5 = addr a.dependent_slot := adm.argRegs 2 (by rw [show (argsList a).length = 4 from rfl]; decide)
  have hx13 : e.cpu.reg 13#5 = addr a.head := adm.argRegs 3 (by rw [show (argsList a).length = 4 from rfl]; decide)
  rcases ent with ⟨hstore_al, hstore_fit, hbo_al, hbo_ge, hfit_base, hnode_lt_cnt, hhead_lt_cnt, hdep_lt, _⟩
  have hcnt_lt : blocksCount refMem a < 2 ^ 64 := Lantern.Reference.IsValidDependentRoot.u64At_lt refMem _
  have hnode_lt : a.node < 2 ^ 64 := by omega
  have hhead_lt : a.head < 2 ^ 64 := by omega
  have hcpu_mem : e.cpu.mem = refMem := funext adm.memory
  have himg_mem : ∀ i < 48, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [← hvp]; exact himg
  -- 0x00: beq a1, a3, +44
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_00 a.preset e.sail e.cpu e.base hagree hboard hwin hba himg_mem himgRead hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_mem : s1.mem = refMem := by rw [hs1_eq, cpuStep_00, cpu_pc_branch_mem, hcpu_mem]
  have hs1_img : ∀ i < 48, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs1_mem, ← hcpu_mem]; exact himg_mem
  have hs1_reg : ∀ r, s1.reg r = e.cpu.reg r := fun r => by
    rw [hs1_eq, cpuStep_00, cpu_pc_branch_reg]
  have hnh_iff : e.cpu.reg 11#5 = e.cpu.reg 13#5 ↔ a.node = a.head := by
    rw [hx11, hx13]
    constructor
    · intro heq
      have hnat := congrArg BitVec.toNat heq
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnode_lt, Nat.mod_eq_of_lt hhead_lt] at hnat
      exact hnat
    · intro heq; rw [heq]
  by_cases hnh : a.node = a.head
  · -- Fast path: node == head -> 0x2c
    have hnh_reg : e.cpu.reg 11#5 = e.cpu.reg 13#5 := hnh_iff.mpr hnh
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x2c := by
      rw [hs1_eq, cpuStep_00]; simp [hnh_reg, hpc0]
    obtain ⟨mf, sf, evs_ret, hw_ret, ha0_ret, hmem_ret, hret, hacc_ret, hlen_ret, hlow_ret⟩ :=
      eval_ret_true e a m1 s1 hb1 hag1 hwin hba hs1_img himgRead hs1_pc
        (hs1_reg 2#5) (hs1_reg 1#5) adm.raEven (fun r _ => hs1_reg _)
    refine ⟨mf, sf, ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩ :: evs_ret,
      .step rfl hm1 hs1_eq hag1 hw_ret, ?_, hmem_ret.trans hs1_mem, hret, ?_, ?_, ?_⟩
    · simp [expectedBool, hnh, ha0_ret]
    · simp [dataAccessesAt, hacc_ret, expectedAccesses, hnh]
    · simp [hlen_ret, expectedSteps, hnh]
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | htl
      · exact ⟨rfl, rfl⟩
      · exact hlow_ret ev htl
  · -- Loop path: node ≠ head
    have hnh_ne : e.cpu.reg 11#5 ≠ e.cpu.reg 13#5 := mt hnh_iff.mp hnh
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x04 := by
      rw [hs1_eq, cpuStep_00]; simp [hnh_ne, cpuAdvance_pc, hpc0]
    have hbc_fit := fits_bc hstore_fit
    have hbo_fit := fits_bo hstore_fit
    have hbc_lt : a.store + 272 < 2 ^ 64 := by unfold Fits STORE_BLOCKS_COUNT at hbc_fit; omega
    have hbo_lt : a.store + 264 < 2 ^ 64 := by unfold Fits STORE_BLOCKS_OFFSET at hbo_fit; omega
    have hbc_al : (a.store + STORE_BLOCKS_COUNT) % 8 = 0 := by unfold STORE_BLOCKS_COUNT; omega
    have hbo_al_f : (a.store + STORE_BLOCKS_OFFSET) % 8 = 0 := by unfold STORE_BLOCKS_OFFSET; omega
    have hperm_bc := perm_store_field hstore_fit adm.readPerm STORE_BLOCKS_COUNT
      (by unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; decide)
    have hperm_bo := perm_store_field hstore_fit adm.readPerm STORE_BLOCKS_OFFSET
      (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; decide)
    -- 0x04: ld a5, 0x110(a0)
    have haddr_bc64 : s1.reg 10#5 + 272#64 = addr (a.store + STORE_BLOCKS_COUNT) := by
      rw [hs1_reg, hx10]; simpa [STORE_BLOCKS_COUNT] using addr_add_nat a.store 272 hbc_lt
    have haddr_bc : s1.reg 10#5 + (272#12 : BitVec 12).signExtend 64 = addr (a.store + STORE_BLOCKS_COUNT) :=
      haddr_bc64
    obtain ⟨m2, hm2, hb2, hag2⟩ := step_load64 a.preset m1 s1 e.base 0x04 (by decide) (by decide)
      0x11053783#32 (lw_04 _) (not_rvc_04 _) 272#12 10#5 15#5 i04 rfl (dec_04 m1 hb1)
      (a.store + STORE_BLOCKS_COUNT) hbc_fit hbc_al haddr_bc
      hag1 hb1 hwin hba hs1_img himgRead hrw hs1_pc hperm_bc
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i04 := ⟨_, rfl⟩
    have hs2_simp : s2 = cpuPut (cpuAdvance s1 4) 15#5 (read64Mem s1.mem (addr (a.store + STORE_BLOCKS_COUNT))) := by
      rw [hs2_eq, cpuStep_04, haddr_bc64]
    rw [← hs2_simp] at hag2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x08 := by
      rw [hs2_simp, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = refMem := by rw [hs2_simp, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_img : ∀ i < 48, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      rw [hs2_mem, ← hcpu_mem]; exact himg_mem
    have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]
    have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]
    have hs2_x10 : s2.reg 10#5 = addr a.store := by
      rw [hs2_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hx10]
    have hs2_x11 : s2.reg 11#5 = addr a.node := by
      rw [hs2_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hx11]
    have hs2_x12 : s2.reg 12#5 = addr a.dependent_slot := by
      rw [hs2_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hx12]
    have hs2_x15 : s2.reg 15#5 = BitVec.ofNat 64 (blocksCount refMem a) := by
      rw [hs2_simp, cpuPut_reg_eq _ (by decide), hs1_mem]
      unfold blocksCount; exact read64Mem_eq_ofNat_u64At refMem _ hbc_fit
    have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      rw [hs2_simp, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_15 hr), cpuAdvance_reg, hs1_reg]
    have hev_04_acc : dataAccessesAt s1 i04 = [⟨false, addr (a.store + STORE_BLOCKS_COUNT), 8⟩] := by
      simp only [dataAccessesAt]; rw [haddr_bc64]
    -- 0x08: ld a4, 0x108(a0)
    have haddr_bo64 : s2.reg 10#5 + 264#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
      rw [hs2_x10]; simpa [STORE_BLOCKS_OFFSET] using addr_add_nat a.store 264 hbo_lt
    have haddr_bo : s2.reg 10#5 + (264#12 : BitVec 12).signExtend 64 = addr (a.store + STORE_BLOCKS_OFFSET) :=
      haddr_bo64
    obtain ⟨m3, hm3, hb3, hag3⟩ := step_load64 a.preset m2 s2 e.base 0x08 (by decide) (by decide)
      0x10853703#32 (lw_08 _) (not_rvc_08 _) 264#12 10#5 14#5 i08 rfl (dec_08 m2 hb2)
      (a.store + STORE_BLOCKS_OFFSET) hbo_fit hbo_al_f haddr_bo
      hag2 hb2 hwin hba hs2_img himgRead hrw hs2_pc hperm_bo
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i08 := ⟨_, rfl⟩
    have hs3_simp : s3 = cpuPut (cpuAdvance s2 4) 14#5 (read64Mem s2.mem (addr (a.store + STORE_BLOCKS_OFFSET))) := by
      rw [hs3_eq, cpuStep_08, haddr_bo64]
    rw [← hs3_simp] at hag3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0c := by
      rw [hs3_simp, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = refMem := by rw [hs3_simp, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_img : ∀ i < 48, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      rw [hs3_mem, ← hcpu_mem]; exact himg_mem
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_sp]
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_ra]
    have hs3_x10 : s3.reg 10#5 = addr a.store := by
      rw [hs3_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_x10]
    have hs3_x11 : s3.reg 11#5 = addr a.node := by
      rw [hs3_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_x11]
    have hs3_x12 : s3.reg 12#5 = addr a.dependent_slot := by
      rw [hs3_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_x12]
    have hs3_x14 : s3.reg 14#5 = addr (blocksPartOffset refMem a) := by
      rw [hs3_simp, cpuPut_reg_eq _ (by decide), hs2_mem]
      unfold blocksPartOffset; exact read64Mem_eq_ofNat_u64At refMem _ hbo_fit
    have hs3_x15 : s3.reg 15#5 = BitVec.ofNat 64 (blocksCount refMem a) := by
      rw [hs3_simp, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_x15]
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      rw [hs3_simp, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_14 hr), cpuAdvance_reg]
      exact hs2_pres r hr
    have hev_08_acc : dataAccessesAt s2 i08 = [⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩] := by
      simp only [dataAccessesAt]; rw [haddr_bo64]
    -- 0x0c: c.add a4, a0
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_0c a.preset m3 s3 e.base hag3 hb3 hwin hba hs3_img himgRead hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 i0c := ⟨_, rfl⟩
    rw [← hs4_eq] at hag4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0e := by
      rw [hs4_eq, cpuStep_0c, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = refMem := by rw [hs4_eq, cpuStep_0c, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_img : ∀ i < 48, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      rw [hs4_mem, ← hcpu_mem]; exact himg_mem
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs4_eq, cpuStep_0c, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_sp]
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_eq, cpuStep_0c, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_ra]
    have hs4_x11 : s4.reg 11#5 = addr a.node := by
      rw [hs4_eq, cpuStep_0c, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_x11]
    have hs4_x12 : s4.reg 12#5 = addr a.dependent_slot := by
      rw [hs4_eq, cpuStep_0c, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_x12]
    have hs4_x14 : s4.reg 14#5 = addr (blockNodeAddr a.preset refMem a 0) := by
      rw [hs4_eq, cpuStep_0c, cpuPut_reg_eq _ (by decide), hs3_x14, hs3_x10]
      unfold addr; rw [← BitVec.ofNat_add]; congr 1; unfold blockNodeAddr blocksBase; omega
    have hs4_x15 : s4.reg 15#5 = BitVec.ofNat 64 (blocksCount refMem a) := by
      rw [hs4_eq, cpuStep_0c, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_x15]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      rw [hs4_eq, cpuStep_0c, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_14 hr), cpuAdvance_reg]
      exact hs3_pres r hr
    obtain ⟨mf, sf, evs_loop, hw_loop, ha0_loop, hmem_loop, hret, hacc_loop, hlen_loop, hlow_loop⟩ :=
      eval_loop e refMem a hwin hba himgRead hrw adm.readPerm hstore_al hbo_al hfit_base hnode_lt hdep_lt adm.raEven
        (blocksCount refMem a) 0 m4 s4 (Nat.zero_add _) hb4 hag4 hs4_mem hs4_img hs4_pc hs4_sp hs4_ra
        hs4_x11 hs4_x12 hs4_x14 hs4_x15 hs4_pres
    let evs4 : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i04, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i08, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i0c, none⟩]
    refine ⟨mf, sf, evs4 ++ evs_loop,
      .step rfl hm1 hs1_eq hag1 (.step rfl hm2 hs2_eq hag2
        (.step rfl hm3 hs3_eq hag3 (.step rfl hm4 hs4_eq hag4 hw_loop))),
      ?_, hmem_loop, hret, ?_, ?_, ?_⟩
    · simp [expectedBool, hnh, ha0_loop]
    · dsimp only [evs4]
      simp [dataAccessesAt, haddr_bc64, haddr_bo64, hacc_loop, expectedAccesses, hnh]
    · dsimp only [evs4]; simp [hlen_loop, expectedSteps, hnh]; omega
    · intro ev hev
      rw [List.mem_append] at hev
      rcases hev with h4 | htl
      · simp only [evs4, List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact ⟨hs1_reg 2#5, rfl⟩
        · exact ⟨hs2_sp, rfl⟩
        · exact ⟨hs3_sp, rfl⟩
      · exact hlow_loop ev htl

/-! ## `equal` and `publicTrace` -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent ⟨⟨_hfix, hadm⟩, hvMatch⟩
  have hexec_prop : e.execRun = SailWalk e.canRead := by
    rcases hvMatch with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  obtain ⟨mf, sf, evs, hwalk, hstatus, hf_mem, hret, hacc, hlen, hlow⟩ := eval_fn e m a ent hvMatch hadm
  have hall_w : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false := by
    intro acc hacc_m; rw [hacc] at hacc_m
    exact expectedAccesses_writes_false m a acc hacc_m
  have hwr : dataBytes e true evs = [] := dataBytes_true_nil_of_all e evs hall_w
  have hcalls : calls e evs = [] := calls_eq_nil_of_all e evs fun ev hev => (hlow ev hev).2
  have hstk : stackUse e evs = 0 := stackUse_eq_zero_of_sp e evs fun ev hev => (hlow ev hev).1
  have hguar : spec.Guarantees .riscv64 stepBound (machine.stack e) m a (project e sf evs) := by
    refine
      { result := ⟨fun p => by dsimp only [project]; rw [hf_mem],
          by dsimp only [project]; exact hstatus⟩
        writes := fun p hp => by dsimp only [project] at hp; rw [hwr] at hp; cases hp
        reads := fun p hp => by
          dsimp only [project] at hp
          rw [dataBytes_false_of_all e evs hall_w, hacc] at hp
          have hmem_raw : p ∈ (expectedAccesses m a).flatMap DataAccess.addresses :=
            (List.mem_filter.mp hp).1
          rcases ent with ⟨_hsa, hstore_fit, _hboa, _hbog, hfit_base, _⟩
          by_cases hnh : a.node = a.head
          · have hacc_nil : expectedAccesses m a = [] := by simp [expectedAccesses, hnh]
            rw [hacc_nil] at hmem_raw; cases hmem_raw
          · have hnh_b : (a.node == a.head) = false := beq_false_of_ne hnh
            have hacc_eq : expectedAccesses m a =
                [⟨false, addr (a.store + STORE_BLOCKS_COUNT), 8⟩,
                 ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩] ++
                loopAccesses m a 0 (blocksCount m a) := by
              simp [expectedAccesses, hnh_b]
            rw [hacc_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
              List.flatMap_nil, List.append_nil] at hmem_raw
            simp only [List.mem_append] at hmem_raw
            rcases hmem_raw with (hbc_m | hbo_m) | hmem_lp
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hbc_m
              obtain ⟨j, hj, hp_eq⟩ := hbc_m; subst hp_eq
              refine Or.inl (Or.inl ?_)
              have hw := within_of_add hstore_fit (off := STORE_BLOCKS_COUNT)
                (by unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; decide) hj
              simpa only [STORE_BLOCKS_COUNT, STORE_FIXED, CONFIG_SIZE] using hw
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hbo_m
              obtain ⟨j, hj, hp_eq⟩ := hbo_m; subst hp_eq
              refine Or.inl (Or.inl ?_)
              have hw := within_of_add hstore_fit (off := STORE_BLOCKS_OFFSET)
                (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; decide) hj
              simpa only [STORE_BLOCKS_OFFSET, STORE_FIXED, CONFIG_SIZE] using hw
            · have hmem_in : ∀ rem idx, idx + rem = blocksCount m a →
                  p ∈ (loopAccesses m a idx rem).flatMap DataAccess.addresses →
                  Within (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) p := by
                intro rem
                induction rem with
                | zero => intro idx _ hp0; simp [loopAccesses] at hp0
                | succ k ih =>
                  intro idx hsum hpk
                  simp only [loopAccesses, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                    List.append_nil, List.mem_append] at hpk
                  have hstride_le : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
                    Nat.mul_le_mul_right _ (by omega)
                  rcases hpk with hpar_m | hrest
                  · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpar_m
                    obtain ⟨j, hj, hp_eq⟩ := hpar_m; subst hp_eq
                    have hsz : BLOCK_NODE_PARENT + 8 ≤ blockNodeSize a.preset := by
                      unfold BLOCK_NODE_PARENT; cases a.preset <;> decide
                    have hlt64 : blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT + j < 2 ^ 64 := by
                      have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j) <
                          blocksCount m a * blockNodeSize a.preset := by
                        rw [Nat.succ_mul] at hstride_le; omega
                      unfold Fits at hfit_base; unfold blockNodeAddr; omega
                    dsimp only [Within, Lantern.Reference.addr]
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                      Nat.mod_eq_of_lt hlt64]
                    have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j) <
                        blocksCount m a * blockNodeSize a.preset := by
                      rw [Nat.succ_mul] at hstride_le; omega
                    unfold blockNodeAddr; omega
                  · split at hrest
                    · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                        List.append_nil, List.mem_append] at hrest
                      rcases hrest with hsl_m | hrest2
                      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hsl_m
                        obtain ⟨j, hj, hp_eq⟩ := hsl_m; subst hp_eq
                        have hsz : BLOCK_NODE_SLOT + 8 ≤ blockNodeSize a.preset := by
                          unfold BLOCK_NODE_SLOT; cases a.preset <;> decide
                        have hlt64 : blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT + j < 2 ^ 64 := by
                          have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j) <
                              blocksCount m a * blockNodeSize a.preset := by
                            rw [Nat.succ_mul] at hstride_le; omega
                          unfold Fits at hfit_base; unfold blockNodeAddr; omega
                        dsimp only [Within, Lantern.Reference.addr]
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                          Nat.mod_eq_of_lt hlt64]
                        have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j) <
                            blocksCount m a * blockNodeSize a.preset := by
                          rw [Nat.succ_mul] at hstride_le; omega
                        unfold blockNodeAddr; omega
                      · split at hrest2
                        · cases hrest2
                        · exact ih (idx + 1) (by omega) hrest2
                    · exact ih (idx + 1) (by omega) hrest
              exact Or.inl (Or.inr (hmem_in (blocksCount m a) 0 (Nat.zero_add _) hmem_lp))
        unchanged := fun p _ _ _ => by dsimp only [project]; rw [hf_mem]
        rollback := fun _ p hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
        stack := by dsimp only [project]; rw [hstk]; exact Nat.le_refl _
        steps := by dsimp only [project]; rw [hlen]; exact expectedSteps_le m a
        effects := rfl }
  refine ⟨⟨⟨mf, sf⟩, project e sf evs, evs, ?_, rfl⟩, ?_⟩
  · change e.execRun e.sail e.cpu mf sf evs
    rw [hexec_prop]; exact hwalk
  · rintro ⟨mf', sf'⟩ r' ⟨evs', hw', rfl⟩
    change e.execRun e.sail e.cpu mf' sf' evs' at hw'
    rw [hexec_prop] at hw'
    obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk hw'
    exact ⟨hguar, hret⟩

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {base : Nat}
    (hagree : ∀ j < 8, m₁ (addr (base + j)) = m₂ (addr (base + j))) :
    u64At m₁ base = u64At m₂ base := by
  have hb : ∀ j < 8, byteAt m₁ (base + j) = byteAt m₂ (base + j) := fun j hj => by
    unfold byteAt; rw [hagree j hj]
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [u64At, readLE, Nat.add_assoc, b0, b1, b2, b3, b4, b5, b6, b7]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a _f₁ _f₂ _r₁ _r₂ ent₁ ent₂ adm₁ adm₂ hpub hnonsec hex₁ hex₂
  rcases adm₁ with ⟨⟨_hfix₁, adm₁⟩, hv₁⟩
  rcases adm₂ with ⟨⟨_hfix₂, adm₂⟩, hv₂⟩
  obtain ⟨f₁, sf₁, evs₁, hw₁, _, _, _, hacc₁, hlen₁, hlow₁⟩ := eval_fn e₁ m₁ a ent₁ hv₁ adm₁
  obtain ⟨f₂, sf₂, evs₂, hw₂, _, _, _, hacc₂, hlen₂, hlow₂⟩ := eval_fn e₂ m₂ a ent₂ hv₂ adm₂
  have hexec₁ : e₁.execRun = SailWalk e₁.canRead := by
    rcases hv₁ with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  have hexec₂ : e₂.execRun = SailWalk e₂.canRead := by
    rcases hv₂ with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  rcases hex₁ with ⟨evs₁', hw₁', rfl⟩
  rcases hex₂ with ⟨evs₂', hw₂', rfl⟩
  change e₁.execRun e₁.sail e₁.cpu _ _ evs₁' at hw₁'
  change e₂.execRun e₂.sail e₂.cpu _ _ evs₂' at hw₂'
  rw [hexec₁] at hw₁'
  rw [hexec₂] at hw₂'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hw₁ hw₁'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hw₂ hw₂'
  have hstore_fit₁ : Fits a.store STORE_FIXED := ent₁.2.1
  have hfit_base₁ : Fits (blocksBase m₁ a) (blocksCount m₁ a * blockNodeSize a.preset) := ent₁.2.2.2.2.1
  have hbo_eq : blocksPartOffset m₁ a = blocksPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    apply hnonsec (addr (a.store + STORE_BLOCKS_OFFSET + j))
    · refine Or.inl ?_
      change Within a.store STORE_FIXED (addr (a.store + STORE_BLOCKS_OFFSET + j))
      have hsum : a.store + STORE_BLOCKS_OFFSET + j < 2 ^ 64 := by
        unfold Fits STORE_FIXED CONFIG_SIZE at hstore_fit₁; unfold STORE_BLOCKS_OFFSET; omega
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE STORE_BLOCKS_OFFSET; omega
    · intro h; cases h
  have hbc_eq : blocksCount m₁ a = blocksCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    apply hnonsec (addr (a.store + STORE_BLOCKS_COUNT + j))
    · refine Or.inl ?_
      change Within a.store STORE_FIXED (addr (a.store + STORE_BLOCKS_COUNT + j))
      have hsum : a.store + STORE_BLOCKS_COUNT + j < 2 ^ 64 := by
        unfold Fits STORE_FIXED CONFIG_SIZE at hstore_fit₁; unfold STORE_BLOCKS_COUNT; omega
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE STORE_BLOCKS_COUNT; omega
    · intro h; cases h
  have hbase_eq : blocksBase m₁ a = blocksBase m₂ a := by
    unfold blocksBase; rw [hbo_eq]
  have haddr_eq : ∀ idx, blockNodeAddr a.preset m₁ a idx = blockNodeAddr a.preset m₂ a idx := by
    intro idx; unfold blockNodeAddr; rw [hbase_eq]
  have hnode_eq : ∀ idx < blocksCount m₁ a,
      nodeParent a.preset m₁ a idx = nodeParent a.preset m₂ a idx ∧
      nodeSlot a.preset m₁ a idx = nodeSlot a.preset m₂ a idx := by
    intro idx hidx
    have hmul : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m₁ a * blockNodeSize a.preset :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at hmul
    constructor
    · unfold nodeParent; rw [haddr_eq idx]
      apply u64At_eq_of_agree
      intro j hj
      have hsz : BLOCK_NODE_PARENT + 8 ≤ blockNodeSize a.preset := by
        unfold BLOCK_NODE_PARENT; cases a.preset <;> decide
      have hsum : blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_PARENT + j < 2 ^ 64 := by
        unfold Fits at hfit_base₁; unfold blockNodeAddr; omega
      rw [← haddr_eq idx]
      apply hnonsec (addr (blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_PARENT + j))
      · refine Or.inr ?_
        change Within (blocksBase m₁ a) (blocksCount m₁ a * blockNodeSize a.preset)
          (addr (blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_PARENT + j))
        unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
        unfold blockNodeAddr; omega
      · intro h; cases h
    · unfold nodeSlot; rw [haddr_eq idx]
      apply u64At_eq_of_agree
      intro j hj
      have hsz : BLOCK_NODE_SLOT + 8 ≤ blockNodeSize a.preset := by
        unfold BLOCK_NODE_SLOT; cases a.preset <;> decide
      have hsum : blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_SLOT + j < 2 ^ 64 := by
        unfold Fits at hfit_base₁; unfold blockNodeAddr; omega
      rw [← haddr_eq idx]
      apply hnonsec (addr (blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_SLOT + j))
      · refine Or.inr ?_
        change Within (blocksBase m₁ a) (blocksCount m₁ a * blockNodeSize a.preset)
          (addr (blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_SLOT + j))
        unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
        unfold blockNodeAddr; omega
      · intro h; cases h
  have hloop_eq : ∀ rem idx, idx + rem = blocksCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem ∧
      loopSteps m₁ a idx rem = loopSteps m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; simp [loopAccesses, loopSteps]
    | succ k ih =>
      intro idx hsum
      have hidx : idx < blocksCount m₁ a := by omega
      obtain ⟨hp_eq, hs_eq⟩ := hnode_eq idx hidx
      obtain ⟨ih_acc, ih_st⟩ := ih (idx + 1) (by omega)
      constructor
      · simp only [loopAccesses, haddr_eq idx, hp_eq, hs_eq, ih_acc]
      · simp only [loopSteps, hp_eq, hs_eq, ih_st]
  obtain ⟨hla_eq, hls_eq⟩ := hloop_eq (blocksCount m₁ a) 0 (Nat.zero_add _)
  have hacc_eq : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses := by
    rw [hacc₁, hacc₂]; unfold expectedAccesses; rw [← hbc_eq, hla_eq]
  have hlen_eq : evs₁.length = evs₂.length := by
    rw [hlen₁, hlen₂]; unfold expectedSteps; rw [← hbc_eq, hls_eq]
  rcases hpub with ⟨hbase, htext, _heoff, hbound, _, _, hsp, _⟩
  let e₁' : Env := e₁
  let e₂' : Env := e₂
  have hstack_eq : ∀ p, stack e₁' p ↔ stack e₂' p := fun p => by unfold stack; rw [hsp, hbound]
  have himg_eq : ∀ p, image e₁' p ↔ image e₂' p := fun p => by unfold image; rw [hbase, htext]
  have hpred : (fun p => !decide (stack e₁' p) && !decide (image e₁' p)) =
      (fun p => !decide (stack e₂' p) && !decide (image e₂' p)) := by
    funext p
    rw [decide_eq_decide.mpr (hstack_eq p), decide_eq_decide.mpr (himg_eq p)]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change dataBytes e₁' false evs₁ = dataBytes e₂' false evs₂
    dsimp only [dataBytes]; rw [hacc_eq, hpred]
  · change dataBytes e₁' true evs₁ = dataBytes e₂' true evs₂
    dsimp only [dataBytes]; rw [hacc_eq, hpred]
  · dsimp only [project]
    rw [calls_eq_nil_of_all e₁ evs₁ fun ev hev => (hlow₁ ev hev).2,
        calls_eq_nil_of_all e₂ evs₂ fun ev hev => (hlow₂ ev hev).2]
  · dsimp only [project]; exact hlen_eq

/-! ## Non-Vacuity Witness -/

private def nvBase : Addr := 0x80001000#64
private def nvSp : Addr := 0x80020000#64
private def nvRa : Addr := 0x80001000#64
private def nvStore : Nat := 0x80002000
private def nvArgs : Args := ⟨.mainnet, nvStore, 0, 1, 0⟩

private def nvMem0 : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030 then
    linkedByte .mainnet (p.toNat - 0x80001000)
  else 0#8

private def nvMem1 : Lantern.Reference.Memory :=
  store64Mem nvMem0 (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED)

private def nvMem2 : Lantern.Reference.Memory :=
  store64Mem nvMem1 (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64

private def nvMem3 : Lantern.Reference.Memory :=
  store64Mem nvMem2 (addr (nvStore + STORE_FIXED)) 1#64

private def nvMem : Lantern.Reference.Memory :=
  store64Mem nvMem3 (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)) 1#64

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    (0x80001000 ≤ q && q < 0x80001030) ||
    (0x80002000 ≤ q && q < 0x80002000 + STORE_FIXED + blockNodeSize .mainnet)

private def nvCanWrite (_ : Addr) (_ : Nat) : Bool := false

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.store
      else if r = 11#5 then addr nvArgs.node
      else if r = 12#5 then addr nvArgs.dependent_slot
      else if r = 13#5 then addr nvArgs.head
      else 0#64
    mem := nvMem }

private theorem pairwise_range_map (base len : Nat) :
    ((List.range len).map (base + ·)).Pairwise (fun x y => (x == y) = false) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} hab => by simp; omega) List.pairwise_lt_range

private def nvAddrs : List Nat :=
  (List.range 48).map (0x80001000 + ·) ++
  (List.range (STORE_FIXED + blockNodeSize .mainnet)).map (0x80002000 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

private theorem nvBo : blocksPartOffset nvMem nvArgs = STORE_FIXED := by
  have hu : ∀ j < 8,
      nvMem (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
      nvMem1 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
    intro j hj
    have hsum : nvStore + STORE_BLOCKS_OFFSET + j < 2 ^ 64 := by
      unfold STORE_BLOCKS_OFFSET nvStore; omega
    have h4j : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT STORE_BLOCKS_OFFSET nvStore; omega
    have h3j : ¬Within (nvStore + STORE_FIXED) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE STORE_BLOCKS_OFFSET nvStore; omega
    have h2j : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_BLOCKS_COUNT STORE_BLOCKS_OFFSET nvStore; omega
    unfold nvMem nvMem3 nvMem2
    rw [store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; decide) _ h4j,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE nvStore; decide) _ h3j,
        store64Mem_outside _ _ _ (by unfold Fits STORE_BLOCKS_COUNT nvStore; decide) _ h2j]
  have heq : u64At nvMem (nvStore + STORE_BLOCKS_OFFSET) = u64At nvMem1 (nvStore + STORE_BLOCKS_OFFSET) :=
    u64At_eq_of_agree hu
  unfold blocksPartOffset nvArgs
  change u64At nvMem (nvStore + STORE_BLOCKS_OFFSET) = STORE_FIXED
  rw [heq]
  unfold nvMem1
  rw [u64At_store64Mem nvMem0 (nvStore + STORE_BLOCKS_OFFSET) (BitVec.ofNat 64 STORE_FIXED)
    (by unfold Fits STORE_BLOCKS_OFFSET nvStore; decide)]
  unfold STORE_FIXED CONFIG_SIZE; decide

private theorem nvBc : blocksCount nvMem nvArgs = 1 := by
  have hu : ∀ j < 8,
      nvMem (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
      nvMem2 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
    intro j hj
    have hsum : nvStore + STORE_BLOCKS_COUNT + j < 2 ^ 64 := by
      unfold STORE_BLOCKS_COUNT nvStore; omega
    have h4j : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT STORE_BLOCKS_COUNT nvStore; omega
    have h3j : ¬Within (nvStore + STORE_FIXED) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE STORE_BLOCKS_COUNT nvStore; omega
    unfold nvMem nvMem3
    rw [store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; decide) _ h4j,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE nvStore; decide) _ h3j]
  have heq : u64At nvMem (nvStore + STORE_BLOCKS_COUNT) = u64At nvMem2 (nvStore + STORE_BLOCKS_COUNT) :=
    u64At_eq_of_agree hu
  unfold blocksCount nvArgs
  change u64At nvMem (nvStore + STORE_BLOCKS_COUNT) = 1
  rw [heq]
  unfold nvMem2
  rw [u64At_store64Mem nvMem1 (nvStore + STORE_BLOCKS_COUNT) 1#64
    (by unfold Fits STORE_BLOCKS_COUNT nvStore; decide)]
  rfl

private theorem nvNodeParent0 : nodeParent .mainnet nvMem nvArgs 0 = 1 := by
  have hbo' : blocksPartOffset nvMem nvArgs = STORE_FIXED := nvBo
  have haddr : blockNodeAddr .mainnet nvMem nvArgs 0 = nvStore + STORE_FIXED := by
    unfold blockNodeAddr blocksBase
    change nvArgs.store + blocksPartOffset nvMem nvArgs + 0 * blockNodeSize .mainnet = nvStore + STORE_FIXED
    rw [hbo']; simp [nvArgs]
  unfold nodeParent; rw [haddr]
  unfold nvMem
  rw [u64At_store64Mem nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 1#64
    (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; decide)]
  rfl

private theorem nvRoot0_ne_parentRoot0 : nodeParentRoot .mainnet nvMem nvArgs 0 ≠ nodeRoot .mainnet nvMem nvArgs 0 := by
  intro heq
  have hbo' : blocksPartOffset nvMem nvArgs = STORE_FIXED := nvBo
  have haddr : blockNodeAddr .mainnet nvMem nvArgs 0 = nvStore + STORE_FIXED := by
    unfold blockNodeAddr blocksBase
    change nvArgs.store + blocksPartOffset nvMem nvArgs + 0 * blockNodeSize .mainnet = nvStore + STORE_FIXED
    rw [hbo']; simp [nvArgs]
  have h0 := congrArg (fun r : EthLib.Consensus.Root => r[0]) heq
  simp only [nodeParentRoot, nodeRoot, Vector.getElem_ofFn, byteAt, haddr,
    BLOCK_NODE_PARENT_ROOT, BLOCK_NODE_ROOT, Nat.add_zero] at h0
  have hb_root : nvMem (addr (nvStore + STORE_FIXED)) = 1#8 := by
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_FIXED)) := by
      unfold Within STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; decide
    have heq4 : nvMem (addr (nvStore + STORE_FIXED)) = nvMem3 (addr (nvStore + STORE_FIXED)) :=
      store64Mem_outside nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 1#64
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; decide) _ h4
    have hin := store64Mem_byte nvMem2 (nvStore + STORE_FIXED) 1#64
      (by unfold Fits STORE_FIXED CONFIG_SIZE nvStore; decide) 0 (by decide)
    rw [Nat.add_zero] at hin
    exact heq4.trans (hin.trans (by decide))
  have hb_pr : nvMem (addr (nvStore + STORE_FIXED + 32)) = 0#8 := by
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_FIXED + 32)) := by
      unfold Within STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; decide
    have h3 : ¬Within (nvStore + STORE_FIXED) 8 (addr (nvStore + STORE_FIXED + 32)) := by
      unfold Within STORE_FIXED CONFIG_SIZE nvStore; decide
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (nvStore + STORE_FIXED + 32)) := by
      unfold Within STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE nvStore; decide
    have h1 : ¬Within (nvStore + STORE_BLOCKS_OFFSET) 8 (addr (nvStore + STORE_FIXED + 32)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE nvStore; decide
    unfold nvMem nvMem3 nvMem2 nvMem1
    rw [store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; decide) _ h4,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE nvStore; decide) _ h3,
        store64Mem_outside _ _ _ (by unfold Fits STORE_BLOCKS_COUNT nvStore; decide) _ h2,
        store64Mem_outside _ _ _ (by unfold Fits STORE_BLOCKS_OFFSET nvStore; decide) _ h1]
    have hnot' : ¬(0x80001000 ≤ (nvStore + STORE_FIXED + 32) % 2 ^ 64 ∧
        (nvStore + STORE_FIXED + 32) % 2 ^ 64 < 0x80001030) := by
      unfold STORE_FIXED CONFIG_SIZE nvStore; decide
    simp only [nvMem0, addr, BitVec.toNat_ofNat, hnot', ↓reduceIte]
  rw [hb_root, hb_pr] at h0
  have h1 := congrArg UInt8.toBitVec h0
  revert h1; decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by
    dsimp only [nvAddrs]
    rw [List.pairwise_append]
    refine ⟨pairwise_range_map 0x80001000 48,
      pairwise_range_map 0x80002000 (STORE_FIXED + blockNodeSize .mainnet), fun x hx y hy => ?_⟩
    simp only [List.mem_map, List.mem_range] at hx hy
    rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
    simp; omega
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030) ∨
               (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + STORE_FIXED + blockNodeSize .mainnet) := by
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
        (∀ i < 48, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte .mainnet i)
      imageRead := ∀ p, Within nvBase.toNat 48 p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : RAMWindow nvBase 48 ∧ nvBase.toNat % 4 = 0 ∧
      (∀ i < 48, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte .mainnet i) := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      change (0x80001000#64 + BitVec.ofNat 64 i).toNat = 0x80001000 + i
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; omega
    have h3 : ¬Within (nvStore + STORE_FIXED) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_FIXED CONFIG_SIZE nvStore; omega
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_BLOCKS_COUNT nvStore; omega
    have h1 : ¬Within (nvStore + STORE_BLOCKS_OFFSET) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_BLOCKS_OFFSET nvStore; omega
    change nvMem (nvBase + BitVec.ofNat 64 i) = linkedByte .mainnet i
    unfold nvMem nvMem3 nvMem2 nvMem1
    rw [store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore; decide) _ h4,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE nvStore; decide) _ h3,
        store64Mem_outside _ _ _ (by unfold Fits STORE_BLOCKS_COUNT nvStore; decide) _ h2,
        store64Mem_outside _ _ _ (by unfold Fits STORE_BLOCKS_OFFSET nvStore; decide) _ h1]
    have hin1 : 0x80001000 ≤ 0x80001000 + i := by omega
    have hin2 : 0x80001000 + i < 0x80001030 := by omega
    simp only [nvMem0, hnat, hin1, hin2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hv : ⟨none, .mainnet, some .fulu, 0⟩ ∈ variants := by simp [variants]
  have hImg : HasImage e .mainnet :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030) ∨
                 (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + STORE_FIXED + blockNodeSize .mainnet) := by
        simpa [e, nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt] using hp
      rcases hp' with h | h
      · exact ⟨by omega, by omega⟩
      · unfold STORE_FIXED CONFIG_SIZE at h; dsimp [blockNodeSize] at h; exact ⟨by omega, by omega⟩, rfl⟩
  have hvm : VariantMatch e nvArgs.preset := ⟨_, hv, rfl, hImg⟩
  have hbo' : blocksPartOffset nvMem nvArgs = STORE_FIXED := nvBo
  have hbc' : blocksCount nvMem nvArgs = 1 := nvBc
  have hent : spec.entry nvMem nvArgs := by
    refine ⟨by unfold nvArgs nvStore; decide,
      by unfold Fits STORE_FIXED CONFIG_SIZE nvArgs nvStore; decide,
      ?_, ?_, ?_, ?_, ?_, by unfold nvArgs; decide, ?_, ?_⟩
    · change blocksPartOffset nvMem nvArgs % 8 = 0
      rw [hbo']; unfold STORE_FIXED CONFIG_SIZE; decide
    · change STORE_FIXED ≤ blocksPartOffset nvMem nvArgs
      rw [hbo']; exact Nat.le_refl _
    · change Fits (nvArgs.store + blocksPartOffset nvMem nvArgs) (blocksCount nvMem nvArgs * blockNodeSize .mainnet)
      rw [hbo', hbc']
      unfold Fits STORE_FIXED CONFIG_SIZE nvArgs nvStore; dsimp [blockNodeSize]; decide
    · change nvArgs.node < blocksCount nvMem nvArgs
      rw [hbc']; unfold nvArgs; decide
    · change nvArgs.head < blocksCount nvMem nvArgs
      rw [hbc']; unfold nvArgs; decide
    · intro i j hi hj hne
      have hi' : i < blocksCount nvMem nvArgs := hi
      have hj' : j < blocksCount nvMem nvArgs := hj
      rw [hbc'] at hi' hj'; omega
    · intro i hi
      have hi' : i < blocksCount nvMem nvArgs := hi
      rw [hbc'] at hi'
      have hi0 : i = 0 := by omega
      subst hi0
      dsimp only [nvArgs]
      constructor
      · intro h1
        have hnp' : nodeParent .mainnet nvMem
            { preset := .mainnet, store := nvStore, node := 0, dependent_slot := 1, head := 0 } 0 = 1 :=
          nvNodeParent0
        rw [hnp'] at h1; cases h1
      · intro h2; exact False.elim (nvRoot0_ne_parentRoot0 h2)
  refine ⟨e, nvMem, nvArgs, hent, ⟨⟨_, hv, hImg⟩, ?_⟩, hvm⟩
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
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
        | n + 4 =>
          have hlen : (argsList nvArgs).length = 4 := rfl
          rw [hlen] at hi; omega
      argFit := fun x hx => by
        have hx' : x = 0x80002000 ∨ x = 0 ∨ x = 1 ∨ x = 0 := by
          change x ∈ [0x80002000, 0, 1, 0] at hx
          simpa using hx
        rcases hx' with rfl | rfl | rfl | rfl <;> decide
      spAligned := by simp [e, nvCpu, CPU.reg, nvSp]
      stackBound := rfl
      stackRAM := by dsimp only [spec, IsValidDependentRoot.spec, stackBytes]; simp [e, nvCpu, CPU.reg, nvSp]
      raEven := by simp [e, nvCpu, CPU.reg, nvRa]
      stackApart := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      dataApart := fun p hp => False.elim hp
      stackPerm := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      readPerm := fun p hp => by
        have hp_range : nvStore ≤ p.toNat ∧ p.toNat < nvStore + STORE_FIXED + blockNodeSize .mainnet := by
          rcases hp with h1 | h2
          · change Within nvStore STORE_FIXED p at h1
            unfold Within at h1; unfold nvStore STORE_FIXED CONFIG_SIZE at h1 ⊢
            dsimp only [blockNodeSize]; omega
          · change Within (nvArgs.store + blocksPartOffset nvMem nvArgs)
              (blocksCount nvMem nvArgs * blockNodeSize .mainnet) p at h2
            rw [hbo', hbc'] at h2
            unfold Within at h2; unfold nvArgs at h2
            unfold nvStore STORE_FIXED CONFIG_SIZE at h2 ⊢
            dsimp only [blockNodeSize] at h2 ⊢; omega
        have hp1 : 0x80002000 ≤ p.toNat := hp_range.1
        have hp2 : p.toNat < 0x80002000 + STORE_FIXED + blockNodeSize .mainnet := hp_range.2
        dsimp only [e, nvCanRead]
        simp [Nat.mod_eq_of_lt p.isLt, hp1, hp2]
      writePerm := fun _ hp => False.elim hp }

end Lantern.RISCV64.lantern_is_valid_dependent_root
end
