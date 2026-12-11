import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_proposer_equivocationImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.IsProposerEquivocation

/-!
Formal verification of `lantern_is_proposer_equivocation` on RISC-V (`RV64GC`, LP64D) against
`Lantern.Reference.IsProposerEquivocation.spec` and the built-code image
`Lantern.Models.RISCV64.lantern_is_proposer_equivocation.{bytes0, bytes1, relocations0, relocations1}`,
covering both presets (`mainnet`, `minimal`) and forks `phase0..gloas` over `LeanRV64D` (`stepScalar`).
-/

noncomputable section

namespace Lantern.RISCV64.lantern_is_proposer_equivocation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_proposer_equivocation
open Lantern.Reference
open Lantern.Reference.IsProposerEquivocation
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

abbrev spec := Lantern.Reference.IsProposerEquivocation.spec
abbrev argsList := Lantern.Reference.IsProposerEquivocation.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  9 * blocksCount m a + 15

/-! ## Linked Built-Code Image (`bytes0`/`bytes1` + relocations) -/

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

/-- Linked byte at offset `i` for preset `p`, resolving the 4 local relocations:
    - `0x26` `R_RISCV_RVC_JUMP` `.local+0x3e`: `0xc281` → `0xce81` (`c.beqz a3, +24`)
    - `0x2a` `R_RISCV_BRANCH` `.local+0x36`: `0x00679063` → `0x00679663` (`bne a5, t1, +12`)
    - `0x30` `R_RISCV_BRANCH` `.local+0x36`: `0x00779063` → `0x00779363` (`bne a5, t2, +6`)
    - `0x3c` `R_RISCV_RVC_BRANCH` `.local+0x26`: `0xa001` → `0xb7ed` (`c.j -22`) -/
def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let bs := presetBytes p
  let raw : UInt8 := if h : i < bs.size then bs[i] else 0
  let patched : UInt8 :=
    if i = 0x27 then 0xce
    else if i = 0x2b then 0x96
    else if i = 0x31 then 0x93
    else if i = 0x3c then 0xed
    else if i = 0x3d then 0xb7
    else raw
  BitVec.ofNat 8 patched.toNat

private theorem relocs_check :
    relocations0 = [
      ⟨0x26, ".local+0x3e", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x2a, ".local+0x36", "R_RISCV_BRANCH"⟩,
      ⟨0x30, ".local+0x36", "R_RISCV_BRANCH"⟩,
      ⟨0x3c, ".local+0x26", "R_RISCV_RVC_BRANCH"⟩
    ] ∧
    relocations1 = relocations0 ∧
    bytes0.size = 70 ∧ bytes1.size = 70 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

private def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1)).append (linkedByte p off)

private def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3)).append (linkedByte p (off + 2))).append
    (linkedByte p (off + 1))).append (linkedByte p off)

private theorem lw_00 (p : Preset) : lWord p 0x00 = 0x10853803#32 := by cases p <;> decide
private theorem lh_04 (p : Preset) : lHalf p 0x04 = 0x982a#16 := by cases p <;> decide
private theorem lw_06_main : lWord .mainnet 0x06 = 0x24000893#32 := by decide
private theorem lw_06_min  : lWord .minimal 0x06 = 0x14800893#32 := by decide
private theorem lw_0a (p : Preset) : lWord p 0x0a = 0x031588b3#32 := by cases p <;> decide
private theorem lw_0e (p : Preset) : lWord p 0x0e = 0x011802b3#32 := by cases p <;> decide
private theorem lw_12 (p : Preset) : lWord p 0x12 = 0x0482b303#32 := by cases p <;> decide
private theorem lw_16 (p : Preset) : lWord p 0x16 = 0x0402b383#32 := by cases p <;> decide
private theorem lw_1a (p : Preset) : lWord p 0x1a = 0x11053683#32 := by cases p <;> decide
private theorem lw_1e (p : Preset) : lWord p 0x1e = 0x10853603#32 := by cases p <;> decide
private theorem lh_22 (p : Preset) : lHalf p 0x22 = 0x962a#16 := by cases p <;> decide
private theorem lh_24 (p : Preset) : lHalf p 0x24 = 0x4701#16 := by cases p <;> decide
private theorem lh_26 (p : Preset) : lHalf p 0x26 = 0xce81#16 := by cases p <;> decide
private theorem lh_28 (p : Preset) : lHalf p 0x28 = 0x663c#16 := by cases p <;> decide
private theorem lw_2a (p : Preset) : lWord p 0x2a = 0x00679663#32 := by cases p <;> decide
private theorem lh_2e (p : Preset) : lHalf p 0x2e = 0x623c#16 := by cases p <;> decide
private theorem lw_30 (p : Preset) : lWord p 0x30 = 0x00779363#32 := by cases p <;> decide
private theorem lh_34 (p : Preset) : lHalf p 0x34 = 0x0705#16 := by cases p <;> decide
private theorem lw_36_main : lWord .mainnet 0x36 = 0x24060613#32 := by decide
private theorem lw_36_min  : lWord .minimal 0x36 = 0x14860613#32 := by decide
private theorem lh_3a (p : Preset) : lHalf p 0x3a = 0x16fd#16 := by cases p <;> decide
private theorem lh_3c (p : Preset) : lHalf p 0x3c = 0xb7ed#16 := by cases p <;> decide
private theorem lh_3e (p : Preset) : lHalf p 0x3e = 0x4785#16 := by cases p <;> decide
private theorem lw_40 (p : Preset) : lWord p 0x40 = 0x00e7b533#32 := by cases p <;> decide
private theorem lh_44 (p : Preset) : lHalf p 0x44 = 0x8082#16 := by cases p <;> decide

private theorem rvc_04 (p : Preset) : isRVC (lHalf p 0x04) = true := by cases p <;> decide
private theorem rvc_22 (p : Preset) : isRVC (lHalf p 0x22) = true := by cases p <;> decide
private theorem rvc_24 (p : Preset) : isRVC (lHalf p 0x24) = true := by cases p <;> decide
private theorem rvc_26 (p : Preset) : isRVC (lHalf p 0x26) = true := by cases p <;> decide
private theorem rvc_28 (p : Preset) : isRVC (lHalf p 0x28) = true := by cases p <;> decide
private theorem rvc_2e (p : Preset) : isRVC (lHalf p 0x2e) = true := by cases p <;> decide
private theorem rvc_34 (p : Preset) : isRVC (lHalf p 0x34) = true := by cases p <;> decide
private theorem rvc_3a (p : Preset) : isRVC (lHalf p 0x3a) = true := by cases p <;> decide
private theorem rvc_3c (p : Preset) : isRVC (lHalf p 0x3c) = true := by cases p <;> decide
private theorem rvc_3e (p : Preset) : isRVC (lHalf p 0x3e) = true := by cases p <;> decide
private theorem rvc_44 (p : Preset) : isRVC (lHalf p 0x44) = true := by cases p <;> decide

private theorem not_rvc_00 (p : Preset) : isRVC (lHalf p 0x00) = false := by cases p <;> decide
private theorem not_rvc_06 (p : Preset) : isRVC (lHalf p 0x06) = false := by cases p <;> decide
private theorem not_rvc_0a (p : Preset) : isRVC (lHalf p 0x0a) = false := by cases p <;> decide
private theorem not_rvc_0e (p : Preset) : isRVC (lHalf p 0x0e) = false := by cases p <;> decide
private theorem not_rvc_12 (p : Preset) : isRVC (lHalf p 0x12) = false := by cases p <;> decide
private theorem not_rvc_16 (p : Preset) : isRVC (lHalf p 0x16) = false := by cases p <;> decide
private theorem not_rvc_1a (p : Preset) : isRVC (lHalf p 0x1a) = false := by cases p <;> decide
private theorem not_rvc_1e (p : Preset) : isRVC (lHalf p 0x1e) = false := by cases p <;> decide
private theorem not_rvc_2a (p : Preset) : isRVC (lHalf p 0x2a) = false := by cases p <;> decide
private theorem not_rvc_30 (p : Preset) : isRVC (lHalf p 0x30) = false := by cases p <;> decide
private theorem not_rvc_36 (p : Preset) : isRVC (lHalf p 0x36) = false := by cases p <;> decide
private theorem not_rvc_40 (p : Preset) : isRVC (lHalf p 0x40) = false := by cases p <;> decide

/-! ## Decoded Instructions -/

private abbrev i00 : instruction := .Make_instruction_L (.LOAD (264#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i04 : instruction := .Make_instruction_C (.C_ADD (.Regidx 16#5, .Regidx 10#5))
private abbrev i06 (p : Preset) : instruction :=
  .Make_instruction_I (.ITYPE (BitVec.ofNat 12 (blockNodeSize p), .Regidx 0#5, .Regidx 17#5, .ADDI))
private abbrev i0a : instruction :=
  .Make_instruction_M (.MUL (.Regidx 17#5, .Regidx 11#5, .Regidx 17#5,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i0e : instruction := .Make_instruction_R (.RTYPE (.Regidx 17#5, .Regidx 16#5, .Regidx 5#5, .ADD))
private abbrev i12 : instruction := .Make_instruction_L (.LOAD (72#12, .Regidx 5#5, .Regidx 6#5, false, 8))
private abbrev i16 : instruction := .Make_instruction_L (.LOAD (64#12, .Regidx 5#5, .Regidx 7#5, false, 8))
private abbrev i1a : instruction := .Make_instruction_L (.LOAD (272#12, .Regidx 10#5, .Regidx 13#5, false, 8))
private abbrev i1e : instruction := .Make_instruction_L (.LOAD (264#12, .Regidx 10#5, .Regidx 12#5, false, 8))
private abbrev i22 : instruction := .Make_instruction_C (.C_ADD (.Regidx 12#5, .Regidx 10#5))
private abbrev i24 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 14#5))
private abbrev i26 : instruction := .Make_instruction_C (.C_BEQZ (12#8, .Cregidx 5#3))
private abbrev i28 : instruction := .Make_instruction_C (.C_LD (9#5, .Cregidx 4#3, .Cregidx 7#3))
private abbrev i2a : instruction := .Make_instruction_B (.BTYPE (12#13, .Regidx 6#5, .Regidx 15#5, .BNE))
private abbrev i2e : instruction := .Make_instruction_C (.C_LD (8#5, .Cregidx 4#3, .Cregidx 7#3))
private abbrev i30 : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 7#5, .Regidx 15#5, .BNE))
private abbrev i34 : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 14#5))
private abbrev i36 (p : Preset) : instruction :=
  .Make_instruction_I (.ITYPE (BitVec.ofNat 12 (blockNodeSize p), .Regidx 12#5, .Regidx 12#5, .ADDI))
private abbrev i3a : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 13#5))
private abbrev i3c : instruction := .Make_instruction_C (.C_J 0x7f5#11)
private abbrev i3e : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 15#5))
private abbrev i40 : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 15#5, .Regidx 10#5, .SLTU))
private abbrev i44 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x10853803#32).run m = .ok i00 m := by
  unfold ext_decode encdec_backwards i00
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x982a#16).run m = .ok i04 m := by
  unfold ext_decode_compressed i04
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_06_main (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x24000893#32).run m = .ok (i06 .mainnet) m := by
  unfold ext_decode encdec_backwards i06
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_06_min (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x14800893#32).run m = .ok (i06 .minimal) m := by
  unfold ext_decode encdec_backwards i06
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x031588b3#32).run m = .ok i0a m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x031588b3#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i0a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x011802b3#32).run m = .ok i0e m := by
  unfold ext_decode encdec_backwards i0e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0482b303#32).run m = .ok i12 m := by
  unfold ext_decode encdec_backwards i12
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0402b383#32).run m = .ok i16 m := by
  unfold ext_decode encdec_backwards i16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x11053683#32).run m = .ok i1a m := by
  unfold ext_decode encdec_backwards i1a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x10853603#32).run m = .ok i1e m := by
  unfold ext_decode encdec_backwards i1e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_22 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x962a#16).run m = .ok i22 m := by
  unfold ext_decode_compressed i22
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4701#16).run m = .ok i24 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i24
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_26 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xce81#16).run m = .ok i26 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i26
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_28 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x663c#16).run m = .ok i28 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i28
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_2a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00679663#32).run m = .ok i2a m := by
  unfold ext_decode encdec_backwards i2a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_2e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x623c#16).run m = .ok i2e m := by
  unfold ext_decode_compressed encdec_compressed_backwards i2e
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_30 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00779363#32).run m = .ok i30 m := by
  unfold ext_decode encdec_backwards i30
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_34 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0705#16).run m = .ok i34 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i34
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_36_main (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x24060613#32).run m = .ok (i36 .mainnet) m := by
  unfold ext_decode encdec_backwards i36
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_36_min (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x14860613#32).run m = .ok (i36 .minimal) m := by
  unfold ext_decode encdec_backwards i36
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_3a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x16fd#16).run m = .ok i3a m := by
  unfold ext_decode_compressed encdec_compressed_backwards i3a
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_3c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xb7ed#16).run m = .ok i3c m := by
  unfold ext_decode_compressed encdec_compressed_backwards i3c
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_3e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4785#16).run m = .ok i3e m := by
  unfold ext_decode_compressed encdec_compressed_backwards i3e
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_40 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00e7b533#32).run m = .ok i40 m := by
  unfold ext_decode encdec_backwards i40
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_44 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i44 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i44
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ## Pure CPU Step Semantics & `SailWalk` -/

private def instRet (i : instruction) : Bool :=
  match i with
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

private def dataAccessesAt (s : CPU) (i : instruction) : List DataAccess :=
  match i with
  | .Make_instruction_L (.LOAD (264#12, .Regidx 10#5, _, false, 8)) =>
      [⟨false, s.reg 10#5 + 264#64, 8⟩]
  | .Make_instruction_L (.LOAD (272#12, .Regidx 10#5, .Regidx 13#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 272#64, 8⟩]
  | .Make_instruction_L (.LOAD (72#12, .Regidx 5#5, .Regidx 6#5, false, 8)) =>
      [⟨false, s.reg 5#5 + 72#64, 8⟩]
  | .Make_instruction_L (.LOAD (64#12, .Regidx 5#5, .Regidx 7#5, false, 8)) =>
      [⟨false, s.reg 5#5 + 64#64, 8⟩]
  | .Make_instruction_C (.C_LD (9#5, .Cregidx 4#3, .Cregidx 7#3)) =>
      [⟨false, s.reg 12#5 + 72#64, 8⟩]
  | .Make_instruction_C (.C_LD (8#5, .Cregidx 4#3, .Cregidx 7#3)) =>
      [⟨false, s.reg 12#5 + 64#64, 8⟩]
  | _ => []

private def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_L (.LOAD (264#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 264#64))
  | .Make_instruction_C (.C_ADD (.Regidx 16#5, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 16#5 (s.reg 16#5 + s.reg 10#5)
  | .Make_instruction_I (.ITYPE (imm, .Regidx 0#5, .Regidx 17#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 17#5 (imm.signExtend 64)
  | .Make_instruction_M (.MUL (.Regidx 17#5, .Regidx 11#5, .Regidx 17#5, _)) =>
      cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 17#5).toNat) % 2 ^ 64))
  | .Make_instruction_R (.RTYPE (.Regidx 17#5, .Regidx 16#5, .Regidx 5#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 5#5 (s.reg 16#5 + s.reg 17#5)
  | .Make_instruction_L (.LOAD (72#12, .Regidx 5#5, .Regidx 6#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 5#5 + 72#64))
  | .Make_instruction_L (.LOAD (64#12, .Regidx 5#5, .Regidx 7#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 7#5 (read64Mem s.mem (s.reg 5#5 + 64#64))
  | .Make_instruction_L (.LOAD (272#12, .Regidx 10#5, .Regidx 13#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 13#5 (read64Mem s.mem (s.reg 10#5 + 272#64))
  | .Make_instruction_L (.LOAD (264#12, .Regidx 10#5, .Regidx 12#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 12#5 (read64Mem s.mem (s.reg 10#5 + 264#64))
  | .Make_instruction_C (.C_ADD (.Regidx 12#5, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 + s.reg 10#5)
  | .Make_instruction_C (.C_LI (0#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 0#64
  | .Make_instruction_C (.C_BEQZ (12#8, .Cregidx 5#3)) =>
      if s.reg 13#5 = 0#64 then { s with pc := s.pc + 24#64 } else cpuAdvance s 2
  | .Make_instruction_C (.C_LD (9#5, .Cregidx 4#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 12#5 + 72#64))
  | .Make_instruction_B (.BTYPE (12#13, .Regidx 6#5, .Regidx 15#5, .BNE)) =>
      if s.reg 15#5 ≠ s.reg 6#5 then { s with pc := s.pc + 12#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_LD (8#5, .Cregidx 4#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 12#5 + 64#64))
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 7#5, .Regidx 15#5, .BNE)) =>
      if s.reg 15#5 ≠ s.reg 7#5 then { s with pc := s.pc + 6#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_ADDI (1#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 1#64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx 12#5, .Regidx 12#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 12#5 (s.reg 12#5 + imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + 0xffffffffffffffff#64)
  | .Make_instruction_C (.C_J 0x7f5#11) =>
      { s with pc := s.pc + 0xffffffffffffffea#64 }
  | .Make_instruction_C (.C_LI (1#6, .Regidx 15#5)) =>
      cpuPut (cpuAdvance s 2) 15#5 1#64
  | .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 15#5, .Regidx 10#5, .SLTU)) =>
      cpuPut (cpuAdvance s 4) 10#5 (if (s.reg 15#5).toNat < (s.reg 14#5).toNat then 1#64 else 0#64)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 264#64)) := rfl
private theorem cpuStep_04 (s : CPU) :
    cpuStep s i04 = cpuPut (cpuAdvance s 2) 16#5 (s.reg 16#5 + s.reg 10#5) := rfl
private theorem cpuStep_06 (s : CPU) (p : Preset) :
    cpuStep s (i06 p) = cpuPut (cpuAdvance s 4) 17#5 ((BitVec.ofNat 12 (blockNodeSize p)).signExtend 64) := rfl
private theorem cpuStep_0a (s : CPU) :
    cpuStep s i0a = cpuPut (cpuAdvance s 4) 17#5
      (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 17#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_0e (s : CPU) :
    cpuStep s i0e = cpuPut (cpuAdvance s 4) 5#5 (s.reg 16#5 + s.reg 17#5) := rfl
private theorem cpuStep_12 (s : CPU) :
    cpuStep s i12 = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 5#5 + 72#64)) := rfl
private theorem cpuStep_16 (s : CPU) :
    cpuStep s i16 = cpuPut (cpuAdvance s 4) 7#5 (read64Mem s.mem (s.reg 5#5 + 64#64)) := rfl
private theorem cpuStep_1a (s : CPU) :
    cpuStep s i1a = cpuPut (cpuAdvance s 4) 13#5 (read64Mem s.mem (s.reg 10#5 + 272#64)) := rfl
private theorem cpuStep_1e (s : CPU) :
    cpuStep s i1e = cpuPut (cpuAdvance s 4) 12#5 (read64Mem s.mem (s.reg 10#5 + 264#64)) := rfl
private theorem cpuStep_22 (s : CPU) :
    cpuStep s i22 = cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 + s.reg 10#5) := rfl
private theorem cpuStep_24 (s : CPU) :
    cpuStep s i24 = cpuPut (cpuAdvance s 2) 14#5 0#64 := rfl
private theorem cpuStep_26 (s : CPU) :
    cpuStep s i26 = if s.reg 13#5 = 0#64 then { s with pc := s.pc + 24#64 } else cpuAdvance s 2 := rfl
private theorem cpuStep_28 (s : CPU) :
    cpuStep s i28 = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 12#5 + 72#64)) := rfl
private theorem cpuStep_2a (s : CPU) :
    cpuStep s i2a = if s.reg 15#5 ≠ s.reg 6#5 then { s with pc := s.pc + 12#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_2e (s : CPU) :
    cpuStep s i2e = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 12#5 + 64#64)) := rfl
private theorem cpuStep_30 (s : CPU) :
    cpuStep s i30 = if s.reg 15#5 ≠ s.reg 7#5 then { s with pc := s.pc + 6#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_34 (s : CPU) :
    cpuStep s i34 = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 1#64) := rfl
private theorem cpuStep_36 (s : CPU) (p : Preset) :
    cpuStep s (i36 p) = cpuPut (cpuAdvance s 4) 12#5 (s.reg 12#5 + (BitVec.ofNat 12 (blockNodeSize p)).signExtend 64) := rfl
private theorem cpuStep_3a (s : CPU) :
    cpuStep s i3a = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + 0xffffffffffffffff#64) := rfl
private theorem cpuStep_3c (s : CPU) :
    cpuStep s i3c = { s with pc := s.pc + 0xffffffffffffffea#64 } := rfl
private theorem cpuStep_3e (s : CPU) :
    cpuStep s i3e = cpuPut (cpuAdvance s 2) 15#5 1#64 := rfl
private theorem cpuStep_40 (s : CPU) :
    cpuStep s i40 = cpuPut (cpuAdvance s 4) 10#5 (if (s.reg 15#5).toNat < (s.reg 14#5).toNat then 1#64 else 0#64) := rfl
private theorem cpuStep_44 (s : CPU) :
    cpuStep s i44 = { s with pc := s.reg 1#5 } := rfl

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
  e.textBytes = 70 ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base 72 ∧ e.base.toNat % 4 = 0 ∧
    (∀ i < 70, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte p i) ∧
    e.canRead (e.base + 70#64) 1 = true ∧ e.canRead (e.base + 71#64) 1 = true) ∧
  e.imageRead = (∀ q, Within e.base.toNat 70 q → e.canRead q 1 = true) ∧
  (∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v.preset

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v.preset

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

/-! ## Fetch & Arithmetic Helpers -/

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

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

private theorem img_read2 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < 70, mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (off : Nat) (hoff : off + 2 ≤ 70) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf p off := by
  simp only [readValue, readValue.eq_1, lHalf]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h1, himg (off + 1) (by omega), himg off (by omega)]

private theorem img_read4 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < 70, mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (off : Nat) (hoff : off + 4 ≤ 70) :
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

private theorem fetch_map_72 {canRead : Addr → Nat → Bool}
    (base : Addr) (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hwin : RAMWindow base 72) (off k : Nat) (hk : off + k ≤ 72) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases hlt : off + j < 70
  · apply himgRead
    unfold Within
    have hno := hwin.noWrap
    have hnat : (base + BitVec.ofNat 64 (off + j)).toNat = base.toNat + (off + j) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    rw [hnat]; omega
  · rcases (by omega : off + j = 70 ∨ off + j = 71) with h | h
    · rw [h]; exact hpad.1
    · rw [h]; exact hpad.2

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 72)
    (off : Nat) (hoff : off < 72) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

private theorem pc_aligned4_imp {base : Addr} (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 72)
    {off : Nat} (hoff : off < 72)
    (h : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true) :
    off % 4 = 0 := by
  have hno := hwin.noWrap
  have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
  have htmod : (↑(base + BitVec.ofNat 64 off).toNat : Int).tmod (↑(4 : Nat) : Int) =
      (↑((base + BitVec.ofNat 64 off).toNat % 4) : Int) :=
    (Int.ofNat_tmod _ 4).symm
  change (↑(base + BitVec.ofNat 64 off).toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h
  rw [htmod] at h
  have hm := Int.ofNat.inj h
  rw [hnat] at hm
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



private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem lp64dPreserved_ne_0 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 0#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
private theorem lp64dPreserved_ne_12 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 12#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem lp64dPreserved_ne_13 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 13#5 := by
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
private theorem lp64dPreserved_ne_17 {r : Nat} (hr : r ∈ lp64dPreservedRegs) : BitVec.ofNat 5 r ≠ 17#5 := by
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

private theorem fits_node_pi {p : Preset} {m : Lantern.Reference.Memory} {a : Args} {idx : Nat}
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize p))
    (hidx : idx < blocksCount m a) :
    Fits (blockNodeAddr p m a idx + BLOCK_NODE_PROPOSER_INDEX) 8 := by
  have hsz : BLOCK_NODE_PROPOSER_INDEX + 8 ≤ blockNodeSize p := by
    unfold BLOCK_NODE_PROPOSER_INDEX; cases p <;> decide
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

private theorem blocksCount_lt (m : Lantern.Reference.Memory) (a : Args) :
    blocksCount m a < 2 ^ 64 := by
  unfold blocksCount; exact Lantern.Reference.IsProposerEquivocation.readLE_lt m _ 8

private theorem blocksPartOffset_lt (m : Lantern.Reference.Memory) (a : Args) :
    blocksPartOffset m a < 2 ^ 64 := by
  unfold blocksPartOffset; exact Lantern.Reference.IsProposerEquivocation.readLE_lt m _ 8

private theorem nodeProposerIndex_lt (p : Preset) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    nodeProposerIndex p m a i < 2 ^ 64 := by
  unfold nodeProposerIndex; exact Lantern.Reference.IsProposerEquivocation.readLE_lt m _ 8

private theorem nodeSlot_lt (p : Preset) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    nodeSlot p m a i < 2 ^ 64 := by
  unfold nodeSlot; exact Lantern.Reference.IsProposerEquivocation.readLE_lt m _ 8

private theorem readLE_congr (m₁ m₂ : Lantern.Reference.Memory) (b : Nat) :
    ∀ w, (∀ j < w, m₁ (addr (b + j)) = m₂ (addr (b + j))) →
      readLE m₁ b w = readLE m₂ b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 := h 0 (by omega)
    have hrest : readLE m₁ (b + 1) w = readLE m₂ (b + 1) w :=
      readLE_congr m₁ m₂ (b + 1) w fun j hj => by
        have := h (j + 1) (by omega)
        rwa [Nat.add_comm j 1, ← Nat.add_assoc] at this
    simp only [readLE, byteAt, Nat.add_zero] at *
    rw [h0, hrest]

private theorem u64At_congr {m₁ m₂ : Lantern.Reference.Memory} {b₁ b₂ : Nat}
    (hb : b₁ = b₂) (h : ∀ j < 8, m₁ (addr (b₁ + j)) = m₂ (addr (b₂ + j))) :
    u64At m₁ b₁ = u64At m₂ b₂ := by
  subst hb
  exact readLE_congr m₁ m₂ b₁ 8 h

private theorem within_of_add {base off len j : Nat}
    (hfit : Fits base len) (hoff : off + 8 ≤ len) (hj : j < 8) :
    Within base len (Lantern.Reference.addr (base + off) + BitVec.ofNat 64 j) := by
  have hsum : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat (base + off) j hsum]
  unfold Within Lantern.Reference.addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]; omega

private theorem canRead_within {canRead : Addr → Nat → Bool} {m : Lantern.Reference.Memory} {a : Args}
    (hread : ∀ p, spec.readable m a p → canRead p 1 = true)
    {b : Nat} (hrd : ∀ j < 8, spec.readable m a (Lantern.Reference.addr (b + j))) :
    ∀ j < 8, canRead (Lantern.Reference.addr b + BitVec.ofNat 64 j) 1 = true := by
  intro j hj
  rw [addr_add_always b j]
  exact hread _ (hrd j hj)

private theorem canRead_store_field {canRead : Addr → Nat → Bool} {m : Lantern.Reference.Memory} {a : Args}
    (hread : ∀ p, spec.readable m a p → canRead p 1 = true)
    (hstore : Fits a.store STORE_FIXED) {off : Nat} (hoff : off + 8 ≤ STORE_FIXED) :
    ∀ j < 8, canRead (Lantern.Reference.addr (a.store + off) + BitVec.ofNat 64 j) 1 = true := by
  apply canRead_within hread
  intro j hj
  refine Or.inl ?_
  change Within a.store STORE_FIXED (Lantern.Reference.addr (a.store + off + j))
  dsimp only [Within, Lantern.Reference.addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hstore; omega)]
  omega

private theorem canRead_node_field {canRead : Addr → Nat → Bool} {m : Lantern.Reference.Memory} {a : Args}
    (hread : ∀ p, spec.readable m a p → canRead p 1 = true)
    (hfit_base : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset))
    {idx off : Nat} (hidx : idx < blocksCount m a) (hoff : off + 8 ≤ blockNodeSize a.preset) :
    ∀ j < 8, canRead (Lantern.Reference.addr (blockNodeAddr a.preset m a idx + off) + BitVec.ofNat 64 j) 1 = true := by
  apply canRead_within hread
  intro j hj
  refine Or.inr ?_
  change Within (blocksBase m a) (blocksCount m a * blockNodeSize a.preset)
    (Lantern.Reference.addr (blockNodeAddr a.preset m a idx + off + j))
  have hstride_le : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
    Nat.mul_le_mul_right _ (by omega)
  have hlt_blk : idx * blockNodeSize a.preset + (off + j) <
      blocksCount m a * blockNodeSize a.preset := by
    calc idx * blockNodeSize a.preset + (off + j)
        < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
      _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
      _ ≤ blocksCount m a * blockNodeSize a.preset := hstride_le
  dsimp only [Within, Lantern.Reference.addr, blockNodeAddr] at *
  unfold Fits at hfit_base
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## Expected Trace Shapes -/

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args)
    (targetProposer targetSlot idx : Nat) : Nat → List DataAccess
  | 0 => []
  | k + 1 =>
      [⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX), 8⟩] ++
      (if nodeProposerIndex a.preset m a idx = targetProposer then
         [⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT), 8⟩]
       else []) ++
      loopAccesses m a targetProposer targetSlot (idx + 1) k

private def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
   ⟨false, addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_PROPOSER_INDEX), 8⟩,
   ⟨false, addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_SLOT), 8⟩,
   ⟨false, addr (a.store + STORE_BLOCKS_COUNT), 8⟩,
   ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩] ++
  loopAccesses m a (nodeProposerIndex a.preset m a a.node) (nodeSlot a.preset m a a.node) 0 (blocksCount m a)

private def loopSteps (m : Lantern.Reference.Memory) (a : Args)
    (targetProposer targetSlot idx : Nat) : Nat → Nat
  | 0 => 4
  | k + 1 =>
      (if nodeProposerIndex a.preset m a idx = targetProposer then
         if nodeSlot a.preset m a idx = targetSlot then 9 else 8
       else 6) +
      loopSteps m a targetProposer targetSlot (idx + 1) k

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  11 + loopSteps m a (nodeProposerIndex a.preset m a a.node) (nodeSlot a.preset m a a.node) 0 (blocksCount m a)

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) (tp ts : Nat) :
    ∀ rem idx, loopSteps m a tp ts idx rem ≤ 9 * rem + 4
  | 0, _ => by simp [loopSteps]
  | k + 1, idx => by
    have ih := loopSteps_le m a tp ts k (idx + 1)
    unfold loopSteps
    split
    · split <;> omega
    · omega

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  unfold expectedSteps stepBound
  have h := loopSteps_le m a (nodeProposerIndex a.preset m a a.node) (nodeSlot a.preset m a a.node)
    (blocksCount m a) 0
  omega

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private theorem dataBytes_false_of_all (e : Env) (evs : List Event)
    (hall : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false) :
    dataBytes e false evs =
      ((evs.flatMap Event.accesses).flatMap DataAccess.addresses).filter (pubFilter e) := by
  dsimp only [dataBytes]
  have hf : (evs.flatMap Event.accesses).filter (fun acc => acc.write == false) =
      evs.flatMap Event.accesses := by
    rw [List.filter_eq_self]
    intro acc hacc
    simp [hall acc hacc]
  rw [hf]; rfl

private theorem dataBytes_true_nil_of_all (e : Env) (evs : List Event)
    (hall : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false) :
    dataBytes e true evs = [] := by
  dsimp only [dataBytes]
  have hf : (evs.flatMap Event.accesses).filter (fun acc => acc.write == true) = [] := by
    rw [List.filter_eq_nil_iff]
    intro acc hacc
    simp [hall acc hacc]
  rw [hf]; rfl

private theorem loopAccesses_writes_false (m : Lantern.Reference.Memory) (a : Args) (tp ts : Nat) :
    ∀ rem idx acc, acc ∈ loopAccesses m a tp ts idx rem → acc.write = false
  | 0, _, _, h => by cases h
  | k + 1, idx, acc, h => by
    simp only [loopAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | hmid) | hrest
    · rfl
    · split at hmid
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid; subst hmid; rfl
      · cases hmid
    · exact loopAccesses_writes_false m a tp ts k (idx + 1) acc hrest

private theorem expectedAccesses_writes_false (m : Lantern.Reference.Memory) (a : Args)
    {acc : DataAccess} (h : acc ∈ expectedAccesses m a) : acc.write = false := by
  unfold expectedAccesses at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl) | hloop
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact loopAccesses_writes_false m a _ _ (blocksCount m a) 0 acc hloop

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

/-! ## Opaque Per-Instruction Step Lemmas -/

private theorem step_load64 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff4 : off + 4 ≤ 70) (heven : off % 2 = 0)
    (w : BitVec 32) (hw : lWord p off = w) (hnrvc_w : isRVC (lHalf p off) = false)
    (imm : BitVec 12) (src dst : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_L (.LOAD (imm, .Regidx src, .Regidx dst, false, 8)))
    (hdec : (ext_decode w).run m = .ok inst m)
    (fld : Nat) (hfld_fit : Fits fld 8) (hfld_al : fld % 8 = 0)
    (haddr_eq : s.reg src + imm.signExtend 64 = addr fld)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hperm : ∀ j < 8, canRead (addr fld + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg src + imm.signExtend 64))) := by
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
    (by rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin off 4 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin off 2 (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_72 base himgRead hpad hwin (off + 2) 2 (by omega))
    w hread4 hnrvc inst hdec hm', hb', by rw [haddr_eq]; exact hag'⟩

private theorem step_cld {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff2 : off + 2 ≤ 70) (hoff4 : off + 4 ≤ 72) (heven : off % 2 = 0)
    (hw16 : BitVec 16) (hlh : lHalf p off = hw16) (hrvc_w : isRVC hw16 = true)
    (uimm : BitVec 5) (imm12 : BitVec 12) (himm_eq : zero_extend (m := 12) (uimm +++ 0b000#3) = imm12)
    (hse_eq : imm12.signExtend 64 = BitVec.ofNat 64 imm12.toNat)
    (inst : instruction) (hinst : inst = .Make_instruction_C (.C_LD (uimm, .Cregidx 4#3, .Cregidx 7#3)))
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (fld : Nat) (hfld_fit : Fits fld 8) (hfld_al : fld % 8 = 0)
    (haddr_eq : s.reg 12#5 + BitVec.ofNat 64 imm12.toNat = addr fld)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hperm : ∀ j < 8, canRead (addr fld + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 12#5 + BitVec.ofNat 64 imm12.toNat))) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = hw16 := by rw [hpc, img_read2 himg off hoff2, hlh]
  have hfld_lt : fld < 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have hfld_add8 : fld + 8 ≤ 2 ^ 64 := by unfold Fits at hfld_fit; omega
  have had_lt : (addr fld).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_add8
  have hadd : s.reg 12#5 + imm12.signExtend 64 = addr fld := by rw [hse_eq, haddr_eq]
  have hwin_fld : RAMWindow (s.reg 12#5 + imm12.signExtend 64) 8 := by
    rw [hadd]; exact ramWindow8_of had_lt hrw hperm
  have hal_fld : (s.reg 12#5 + imm12.signExtend 64).toNat % 8 = 0 := by
    rw [hadd, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfld_lt]; exact hfld_al
  have hspan_fld : canReadSpan canRead (s.reg 12#5 + imm12.signExtend 64) 8 = true := by
    rw [hadd]; exact canReadSpan_of 8 hperm
  let exp : instruction := .Make_instruction_L (.LOAD (imm12, .Regidx 12#5, .Regidx 15#5, false, 8))
  have hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    subst hinst
    dsimp only [executeSupported, executeScalar, exp]
    simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
    simpa [zero_extend, Sail.BitVec.zeroExtend] using himm_eq
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 2).pc) 15#5 (read64Mem s.mem (addr fld))) := by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hrg := hagree.regs.next (cpuAdvance s 2).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
    have he := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 2).pc) s 12#5 15#5 imm12
      hbd hrg hrm hwin_fld hal_fld hspan_fld
    simpa [exp, hadd] using he
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp 15#5 (read64Mem s.mem (addr fld)) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff4)
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin off 2 (by omega))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin off 4 hoff4)
    hw16 hread2 hrvc_w inst hdec hm', hb', by rw [haddr_eq]; exact hag'⟩

private theorem step_04 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x04) :
    ∃ m', stepScalar.run m = .ok (some i04) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i04) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x04 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x982a#16 := by rw [hpc, img_read2 himg 0x04 (by decide), lh_04]
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 16#5, .Regidx 16#5, .ADD))
  have hret := retire_gpr_expanded m s hagree hboard 2 i04 exp 16#5 (s.reg 16#5 + s.reg 10#5) rfl (by
    have hrg := hagree.regs.next (cpuAdvance s 2).pc
    simpa [exp] using exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 10#5 16#5 16#5 .ADD)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x04) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x04) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x04 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x04 4 (by decide))
    0x982a#16 hread2 (by decide) i04 (dec_04 m hboard) hm', hb', ?_⟩
  rw [cpuStep_04]; exact hag'

private theorem step_06 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x06) :
    ∃ m', stepScalar.run m = .ok (some (i06 p)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (i06 p)) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x06 (by decide) (by decide)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x06 (by decide), not_rvc_06]
  have hret := retire_gpr m s hagree hboard 4 (i06 p) 17#5
    ((BitVec.ofNat 12 (blockNodeSize p)).signExtend 64) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have he := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s hrg
        (BitVec.ofNat 12 (blockNodeSize p)) 0#5 17#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      simpa [h0] using he)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  cases p
  · have hread4 : readValue s.mem s.pc 4 = 0x24000893#32 := by rw [hpc, img_read4 himg 0x06 (by decide), lw_06_main]
    refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
      (by rw [hpc]; exact hwin.offset (k := 0x06) (size := 4) (by decide))
      (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x06 4 (by decide))
      (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x06 2 (by decide))
      (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_72 base himgRead hpad hwin 0x08 2 (by decide))
      0x24000893#32 hread4 hnrvc (i06 .mainnet) (dec_06_main m hboard) hm', hb', ?_⟩
    rw [cpuStep_06]; exact hag'
  · have hread4 : readValue s.mem s.pc 4 = 0x14800893#32 := by rw [hpc, img_read4 himg 0x06 (by decide), lw_06_min]
    refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
      (by rw [hpc]; exact hwin.offset (k := 0x06) (size := 4) (by decide))
      (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x06 4 (by decide))
      (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x06 2 (by decide))
      (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_72 base himgRead hpad hwin 0x08 2 (by decide))
      0x14800893#32 hread4 hnrvc (i06 .minimal) (dec_06_min m hboard) hm', hb', ?_⟩
    rw [cpuStep_06]; exact hag'

private theorem step_0a {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x0a) :
    ∃ m', stepScalar.run m = .ok (some i0a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i0a) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x0a (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x031588b3#32 := by rw [hpc, img_read4 himg 0x0a (by decide), lw_0a]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x0a (by decide), not_rvc_0a]
  have hret := retire_gpr m s hagree hboard 4 i0a 17#5
    (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 17#5).toNat) % 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have he := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 17#5 11#5 17#5
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
      simpa [i0a, mult_signed_low] using he)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x0a) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x0a 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x0a 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_72 base himgRead hpad hwin 0x0c 2 (by decide))
    0x031588b3#32 hread4 hnrvc i0a (dec_0a m hboard) hm', hb', ?_⟩
  rw [cpuStep_0a]; exact hag'

private theorem step_0e {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x0e) :
    ∃ m', stepScalar.run m = .ok (some i0e) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i0e) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x0e (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x011802b3#32 := by rw [hpc, img_read4 himg 0x0e (by decide), lw_0e]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x0e (by decide), not_rvc_0e]
  have hret := retire_gpr m s hagree hboard 4 i0e 5#5 (s.reg 16#5 + s.reg 17#5) (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    simpa [i0e] using exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s hrg 17#5 16#5 5#5 .ADD)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x0e) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x0e 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x0e 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_72 base himgRead hpad hwin 0x10 2 (by decide))
    0x011802b3#32 hread4 hnrvc i0e (dec_0e m hboard) hm', hb', ?_⟩
  rw [cpuStep_0e]; exact hag'

private theorem step_22 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x22) :
    ∃ m', stepScalar.run m = .ok (some i22) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i22) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x22 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x962a#16 := by rw [hpc, img_read2 himg 0x22 (by decide), lh_22]
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 12#5, .Regidx 12#5, .ADD))
  have hret := retire_gpr_expanded m s hagree hboard 2 i22 exp 12#5 (s.reg 12#5 + s.reg 10#5) rfl (by
    have hrg := hagree.regs.next (cpuAdvance s 2).pc
    simpa [exp] using exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 10#5 12#5 12#5 .ADD)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x22) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x22) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x22 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x22 4 (by decide))
    0x962a#16 hread2 (by decide) i22 (dec_22 m hboard) hm', hb', ?_⟩
  rw [cpuStep_22]; exact hag'

private theorem step_24 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x24) :
    ∃ m', stepScalar.run m = .ok (some i24) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i24) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x24 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4701#16 := by rw [hpc, img_read2 himg 0x24 (by decide), lh_24]
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 14#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i24).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i24, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 14#5 0#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have h0 : s.reg 0#5 = 0#64 := rfl
    have hz : zreg = .Regidx 0#5 := rfl
    dsimp only [exp]; rw [hz]
    simpa [h0] using exec_ITYPE next s hr1 0#12 0#5 14#5 .ADDI
  obtain ⟨m', hm', hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i24 exp 14#5 0#64 hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x24) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x24) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x24 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x24 4 (by decide))
    0x4701#16 hread2 (by decide) i24 (dec_24 m hboard) hm', hb', ?_⟩
  rw [cpuStep_24]; exact hag'

private theorem step_26 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x26) :
    ∃ m', stepScalar.run m = .ok (some i26) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i26) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x26 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xce81#16 := by rw [hpc, img_read2 himg 0x26 (by decide), lh_26]
  let exp : instruction := .Make_instruction_B (.BTYPE (24#13, zreg, .Regidx 13#5, .BEQ))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i26).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i26, exp]
    simp [creg2reg_idx, sign_extend, Sail.BitVec.signExtend]
    rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ())
      (if decide (s.reg 13#5 = 0#64) then setNextPC next (s.pc + 24#64) else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have he := run_BTYPE_BEQ next s hr1 hb1 13#5 0#5 24#13 (by decide) hpc2
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have h24 : (24#13 : BitVec 13).signExtend 64 = 24#64 := by decide
    have hz : zreg = .Regidx 0#5 := rfl
    simp only [exp, hz]; rw [h24] at he
    have heq_cond : (s.reg 13#5 = s.reg 0#5) ↔ (s.reg 13#5 = 0#64) := by rw [h0]
    by_cases hc : s.reg 13#5 = 0#64
    · simp only [hc, decide_true, ↓reduceIte]; simpa [heq_cond.mpr hc] using he
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; simpa [mt heq_cond.mp hc] using he
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_branch_expanded m s hagree hboard 2 i26 exp (decide (s.reg 13#5 = 0#64)) (s.pc + 24#64)
      hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x26) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x26) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x26 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x26 4 (by decide))
    0xce81#16 hread2 (by decide) i26 (dec_26 m hboard) hm', hb', ?_⟩
  rw [cpuStep_26]
  by_cases hc : s.reg 13#5 = 0#64
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'; simp only [hc, ↓reduceIte]; exact hag'

private theorem step_2a {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x2a) :
    ∃ m', stepScalar.run m = .ok (some i2a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i2a) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x2a (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00679663#32 := by rw [hpc, img_read4 himg 0x2a (by decide), lw_2a]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x2a (by decide), not_rvc_2a]
  have himm : ((12#13 : BitVec 13).signExtend 64) = 12#64 := by decide
  have hret := retire_branch m s hagree hboard 4 i2a
    (decide (s.reg 15#5 ≠ s.reg 6#5)) (s.pc + 12#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 15#5 6#5 12#13 (by decide) hpc2
      simpa [i2a, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x2a) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x2a 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x2a 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_72 base himgRead hpad hwin 0x2c 2 (by decide))
    0x00679663#32 hread4 hnrvc i2a (dec_2a m hboard) hm', hb', ?_⟩
  rw [cpuStep_2a]
  by_cases hc : s.reg 15#5 = s.reg 6#5
  · have hne : ¬(s.reg 15#5 ≠ s.reg 6#5) := fun h => h hc
    simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte]; exact hag'
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte]; exact hag'

private theorem step_30 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x30) :
    ∃ m', stepScalar.run m = .ok (some i30) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i30) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x30 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00779363#32 := by rw [hpc, img_read4 himg 0x30 (by decide), lw_30]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x30 (by decide), not_rvc_30]
  have himm : ((6#13 : BitVec 13).signExtend 64) = 6#64 := by decide
  have hret := retire_branch m s hagree hboard 4 i30
    (decide (s.reg 15#5 ≠ s.reg 7#5)) (s.pc + 6#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 15#5 7#5 6#13 (by decide) hpc2
      simpa [i30, himm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x30) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x30 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x30 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_72 base himgRead hpad hwin 0x32 2 (by decide))
    0x00779363#32 hread4 hnrvc i30 (dec_30 m hboard) hm', hb', ?_⟩
  rw [cpuStep_30]
  by_cases hc : s.reg 15#5 = s.reg 7#5
  · have hne : ¬(s.reg 15#5 ≠ s.reg 7#5) := fun h => h hc
    simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte]; exact hag'
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte]; exact hag'

private theorem step_34 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x34) :
    ∃ m', stepScalar.run m = .ok (some i34) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i34) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x34 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x0705#16 := by rw [hpc, img_read2 himg 0x34 (by decide), lh_34]
  let exp : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 14#5, .Regidx 14#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i34).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i34, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 + 1#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hse : (1#12 : BitVec 12).signExtend 64 = 1#64 := by decide
    simpa [exp, hse] using exec_ITYPE next s hr1 1#12 14#5 14#5 .ADDI
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i34 exp 14#5 (s.reg 14#5 + 1#64) hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x34) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x34) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x34 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x34 4 (by decide))
    0x0705#16 hread2 (by decide) i34 (dec_34 m hboard) hm', hb', ?_⟩
  rw [cpuStep_34]; exact hag'

private theorem step_36 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x36) :
    ∃ m', stepScalar.run m = .ok (some (i36 p)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (i36 p)) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x36 (by decide) (by decide)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x36 (by decide), not_rvc_36]
  have hret := retire_gpr m s hagree hboard 4 (i36 p) 12#5
    (s.reg 12#5 + (BitVec.ofNat 12 (blockNodeSize p)).signExtend 64) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      exact exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s hrg
        (BitVec.ofNat 12 (blockNodeSize p)) 12#5 12#5 .ADDI)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  cases p
  · have hread4 : readValue s.mem s.pc 4 = 0x24060613#32 := by rw [hpc, img_read4 himg 0x36 (by decide), lw_36_main]
    refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
      (by rw [hpc]; exact hwin.offset (k := 0x36) (size := 4) (by decide))
      (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x36 4 (by decide))
      (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x36 2 (by decide))
      (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_72 base himgRead hpad hwin 0x38 2 (by decide))
      0x24060613#32 hread4 hnrvc (i36 .mainnet) (dec_36_main m hboard) hm', hb', ?_⟩
    rw [cpuStep_36]; exact hag'
  · have hread4 : readValue s.mem s.pc 4 = 0x14860613#32 := by rw [hpc, img_read4 himg 0x36 (by decide), lw_36_min]
    refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
      (by rw [hpc]; exact hwin.offset (k := 0x36) (size := 4) (by decide))
      (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x36 4 (by decide))
      (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x36 2 (by decide))
      (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_72 base himgRead hpad hwin 0x38 2 (by decide))
      0x14860613#32 hread4 hnrvc (i36 .minimal) (dec_36_min m hboard) hm', hb', ?_⟩
    rw [cpuStep_36]; exact hag'

private theorem step_3a {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x3a) :
    ∃ m', stepScalar.run m = .ok (some i3a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i3a) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x3a (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x16fd#16 := by rw [hpc, img_read2 himg 0x3a (by decide), lh_3a]
  let exp : instruction := .Make_instruction_I (.ITYPE (0xfff#12, .Regidx 13#5, .Regidx 13#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i3a).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i3a, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 + 0xffffffffffffffff#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hse : (0xfff#12 : BitVec 12).signExtend 64 = 0xffffffffffffffff#64 := by decide
    simpa [exp, hse] using exec_ITYPE next s hr1 0xfff#12 13#5 13#5 .ADDI
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i3a exp 13#5 (s.reg 13#5 + 0xffffffffffffffff#64) hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x3a) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x3a) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x3a 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x3a 4 (by decide))
    0x16fd#16 hread2 (by decide) i3a (dec_3a m hboard) hm', hb', ?_⟩
  rw [cpuStep_3a]; exact hag'

private theorem step_3c {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x3c) :
    ∃ m', stepScalar.run m = .ok (some i3c) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i3c) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x3c (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xb7ed#16 := by rw [hpc, img_read2 himg 0x3c (by decide), lh_3c]
  let exp : instruction := .Make_instruction_J (.JAL (-22#21, zreg))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i3c).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i3c, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.pc + 0xffffffffffffffea#64)) 0#5 (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc := lookup_setNextPC m (cpuAdvance s 2).pc
    have hse : (-22#21 : BitVec 21).signExtend 64 = 0xffffffffffffffea#64 := by decide
    have he := run_JAL next s hr1 hb1 0#5 (-22#21) (cpuAdvance s 2).pc hlink (by decide) hpc2
    have hz : zreg = .Regidx 0#5 := rfl
    simpa [exp, hz, hse] using he
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_jump_expanded m s hagree hboard 2 i3c exp (s.pc + 0xffffffffffffffea#64) hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x3c) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x3c) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x3c 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x3c 4 (by decide))
    0xb7ed#16 hread2 (by decide) i3c (dec_3c m hboard) hm', hb', ?_⟩
  rw [cpuStep_3c]; exact hag'

private theorem step_3e {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x3e) :
    ∃ m', stepScalar.run m = .ok (some i3e) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i3e) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x3e (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4785#16 := by rw [hpc, img_read2 himg 0x3e (by decide), lh_3e]
  let exp : instruction := .Make_instruction_I (.ITYPE (1#12, zreg, .Regidx 15#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i3e).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i3e, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 15#5 1#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have h0 : s.reg 0#5 = 0#64 := rfl
    have hz : zreg = .Regidx 0#5 := rfl
    dsimp only [exp]; rw [hz]
    simpa [h0] using exec_ITYPE next s hr1 1#12 0#5 15#5 .ADDI
  obtain ⟨m', hm', hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i3e exp 15#5 1#64 hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x3e) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x3e) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x3e 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x3e 4 (by decide))
    0x4785#16 hread2 (by decide) i3e (dec_3e m hboard) hm', hb', ?_⟩
  rw [cpuStep_3e]; exact hag'

private theorem step_40 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x40) :
    ∃ m', stepScalar.run m = .ok (some i40) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i40) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x40 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00e7b533#32 := by rw [hpc, img_read4 himg 0x40 (by decide), lw_40]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, img_read2 himg 0x40 (by decide), not_rvc_40]
  have hret := retire_gpr m s hagree hboard 4 i40 10#5
    (if (s.reg 15#5).toNat < (s.reg 14#5).toNat then 1#64 else 0#64) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      simpa [i40] using exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s hrg 14#5 15#5 10#5 .SLTU)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x40) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x40 4 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x40 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fetch_map_72 base himgRead hpad hwin 0x42 2 (by decide))
    0x00e7b533#32 hread4 hnrvc i40 (dec_40 m hboard) hm', hb', ?_⟩
  rw [cpuStep_40]; exact hag'

private theorem step_44 {canRead : Addr → Nat → Bool} (p : Preset)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 70, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat 70 q → canRead q 1 = true)
    (hpad : canRead (base + 70#64) 1 = true ∧ canRead (base + 71#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x44)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i44) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i44) := by
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x44 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by rw [hpc, img_read2 himg 0x44 (by decide), lh_44]
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i44).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i44, exp]; rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc := lookup_setNextPC m (cpuAdvance s 2).pc
    have he := run_JALR_zero next s hr1 hb1 1#5 0#5 (cpuAdvance s 2).pc hlink hra
    have hz : zreg = .Regidx 0#5 := rfl
    simpa [exp, hz, BitVec.add_zero] using he
  obtain ⟨m', hm', hb', hag'⟩ :=
    retire_jump_expanded m s hagree hboard 2 i44 exp (s.reg 1#5) hexpand hexec
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0x44) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 0x44) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x44 2 (by decide))
    (fun _ => by rw [hpc]; exact fetch_map_72 base himgRead hpad hwin 0x44 4 (by decide))
    0x8082#16 hread2 (by decide) i44 (dec_44 m hboard) hm', hb', ?_⟩
  rw [cpuStep_44]; exact hag'

/-! ## Epilogue (`0x3e..0x44`) & Loop (`0x26..0x3c`) -/

private theorem eval_epilogue (e : Env) (refMem : Lantern.Reference.Memory) (a : Args)
    (finalAcc : Nat) (hacc_lt : finalAcc < 2 ^ 64)
    (hwin : RAMWindow e.base 72) (hba : e.base.toNat % 4 = 0)
    (himgRead : ∀ q, Within e.base.toNat 70 q → e.canRead q 1 = true)
    (hpad : e.canRead (e.base + 70#64) 1 = true ∧ e.canRead (e.base + 71#64) 1 = true)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (m : SailMachine) (s : CPU)
    (hb : ScalarBoard m) (hag : StateAgrees e.canRead m s)
    (hmem : s.mem = refMem) (himg : ∀ i < 70, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i)
    (hpc : s.pc = e.base + BitVec.ofNat 64 0x3e)
    (hsp : s.reg 2#5 = e.cpu.reg 2#5) (hra : s.reg 1#5 = e.cpu.reg 1#5)
    (hx14 : s.reg 14#5 = BitVec.ofNat 64 finalAcc)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf evs,
      SailWalk e.canRead m s mf sf evs ∧
      (sf.reg 10#5).toNat = (if 1 < finalAcc then 1 else 0) ∧
      sf.mem = refMem ∧
      Returned e ⟨mf, sf⟩ ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 3 ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) := by
  -- 0x3e: c.li a5, 1
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_3e a.preset m s e.base hag hb hwin hba himg himgRead hpad hpc
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s i3e := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x40 := by
    rw [hs1_eq, cpuStep_3e, cpuPut_pc, cpuAdvance_pc, hpc, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = refMem := by rw [hs1_eq, cpuStep_3e, cpuPut_mem, cpuAdvance_mem, hmem]
  have hs1_img : ∀ i < 70, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs1_mem, ← hmem]; exact himg
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuStep_3e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep_3e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra]
  have hs1_x14 : s1.reg 14#5 = BitVec.ofNat 64 finalAcc := by
    rw [hs1_eq, cpuStep_3e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hx14]
  have hs1_x15 : s1.reg 15#5 = 1#64 := by
    rw [hs1_eq, cpuStep_3e, cpuPut_reg_eq _ (by decide)]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    rw [hs1_eq, cpuStep_3e, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_15 hr), cpuAdvance_reg]
    exact hpres r hr
  -- 0x40: sltu a0, a5, a4
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_40 a.preset m1 s1 e.base hag1 hb1 hwin hba hs1_img himgRead hpad hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i40 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x44 := by
    rw [hs2_eq, cpuStep_40, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = refMem := by rw [hs2_eq, cpuStep_40, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_img : ∀ i < 70, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs2_mem, ← hs1_mem]; exact hs1_img
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_eq, cpuStep_40, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_sp]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_eq, cpuStep_40, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_ra]
  have hs2_x10 : s2.reg 10#5 = (if 1 < finalAcc then 1#64 else 0#64) := by
    rw [hs2_eq, cpuStep_40, cpuPut_reg_eq _ (by decide), hs1_x15, hs1_x14]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    rw [hs2_eq, cpuStep_40, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_10 hr), cpuAdvance_reg]
    exact hs1_pres r hr
  -- 0x44: ret (c.jr ra)
  obtain ⟨mf, hm3, hb3, hag3⟩ := step_44 a.preset m2 s2 e.base hag2 hb2 hwin hba hs2_img himgRead hpad hs2_pc
    (hs2_ra ▸ hra_even)
  obtain ⟨sf, hsf_eq⟩ : ∃ sf, sf = cpuStep s2 i44 := ⟨_, rfl⟩
  rw [← hsf_eq] at hag3
  let evs : List Event :=
    [⟨s.pc, s.reg 2#5, dataAccessesAt s i3e, none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i40, none⟩,
     ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i44, none⟩]
  refine ⟨mf, sf, evs,
    .step rfl hm1 hs1_eq hag1 (.step rfl hm2 hs2_eq hag2 (.last rfl hm3 hsf_eq hag3)),
    ?_, ?_, ⟨?_, ?_⟩, ?_, rfl, ?_⟩
  · rw [hsf_eq, cpuStep_44, cpu_with_pc_reg, hs2_x10]
    by_cases h : 1 < finalAcc <;> simp [h]
  · rw [hsf_eq, cpuStep_44]; exact hs2_mem
  · rw [hsf_eq, cpuStep_44, hs2_ra]; rfl
  · intro r hr; rw [hsf_eq, cpuStep_44, cpu_with_pc_reg]; exact hs2_pres r hr
  · simp [evs, dataAccessesAt]
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact ⟨hsp, rfl⟩
    · exact ⟨hs1_sp, rfl⟩
    · exact ⟨hs2_sp, rfl⟩

private theorem eval_loop (e : Env) (refMem : Lantern.Reference.Memory) (a : Args)
    (targetProposer targetSlot : Nat)
    (htp : targetProposer < 2 ^ 64) (hts : targetSlot < 2 ^ 64)
    (hwin : RAMWindow e.base 72) (hba : e.base.toNat % 4 = 0)
    (himgRead : ∀ q, Within e.base.toNat 70 q → e.canRead q 1 = true)
    (hpad : e.canRead (e.base + 70#64) 1 = true ∧ e.canRead (e.base + 71#64) 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hread : ∀ p, spec.readable refMem a p → e.canRead p 1 = true)
    (hstore_al : a.store % 8 = 0) (hbo_al : blocksPartOffset refMem a % 8 = 0)
    (hfit_base : Fits (blocksBase refMem a) (blocksCount refMem a * blockNodeSize a.preset))
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∀ (rem idx acc : Nat) (m : SailMachine) (s : CPU),
      idx + rem = blocksCount refMem a →
      acc ≤ idx →
      ScalarBoard m → StateAgrees e.canRead m s →
      s.mem = refMem →
      (∀ i < 70, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i) →
      s.pc = e.base + BitVec.ofNat 64 0x26 →
      s.reg 2#5 = e.cpu.reg 2#5 → s.reg 1#5 = e.cpu.reg 1#5 →
      s.reg 6#5 = BitVec.ofNat 64 targetProposer →
      s.reg 7#5 = BitVec.ofNat 64 targetSlot →
      s.reg 12#5 = addr (blockNodeAddr a.preset refMem a idx) →
      s.reg 13#5 = BitVec.ofNat 64 rem →
      s.reg 14#5 = BitVec.ofNat 64 acc →
      (∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf sf evs,
        SailWalk e.canRead m s mf sf evs ∧
        (sf.reg 10#5).toNat =
          (if 1 < acc + countMatchingNodes refMem a targetProposer targetSlot idx rem then 1 else 0) ∧
        sf.mem = refMem ∧
        Returned e ⟨mf, sf⟩ ∧
        evs.flatMap Event.accesses = loopAccesses refMem a targetProposer targetSlot idx rem ∧
        evs.length = loopSteps refMem a targetProposer targetSlot idx rem ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none)
  | 0, idx, acc, m, s, hsum, hacc_le, hb, hag, hmem, himg, hpc, hsp, hra, _, _, _, hx13, hx14, hpres => by
    have hcnt_lt := blocksCount_lt refMem a
    have hacc_lt : acc < 2 ^ 64 := by omega
    -- 0x26: c.beqz a3, +24 -> 0x3e
    obtain ⟨m1, hm1, hb1, hag1⟩ := step_26 a.preset m s e.base hag hb hwin hba himg himgRead hpad hpc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s i26 := ⟨_, rfl⟩
    rw [← hs1_eq] at hag1
    have h0 : s.reg 13#5 = 0#64 := hx13
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x3e := by
      rw [hs1_eq, cpuStep_26]; simp [h0, hpc, BitVec.add_assoc]
    have hs1_mem : s1.mem = refMem := by rw [hs1_eq, cpuStep_26, cpu_pc_branch_mem, hmem]
    have hs1_img : ∀ i < 70, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      rw [hs1_mem, ← hmem]; exact himg
    have hs1_reg : ∀ r, s1.reg r = s.reg r := fun r => by rw [hs1_eq, cpuStep_26, cpu_pc_branch_reg]
    obtain ⟨mf, sf, evs_ep, hw_ep, ha0_ep, hmem_ep, hret, hacc_ep, hlen_ep, hlow_ep⟩ :=
      eval_epilogue e refMem a acc hacc_lt hwin hba himgRead hpad hra_even m1 s1 hb1 hag1 hs1_mem hs1_img hs1_pc
        ((hs1_reg _).trans hsp) ((hs1_reg _).trans hra) ((hs1_reg _).trans hx14)
        (fun r hr => (hs1_reg _).trans (hpres r hr))
    refine ⟨mf, sf, ⟨s.pc, s.reg 2#5, dataAccessesAt s i26, none⟩ :: evs_ep,
      .step rfl hm1 hs1_eq hag1 hw_ep, ?_, hmem_ep, hret, ?_, ?_, ?_⟩
    · have hcm0 : countMatchingNodes refMem a targetProposer targetSlot idx 0 = 0 := rfl
      rw [hcm0, Nat.add_zero]; exact ha0_ep
    · simp [dataAccessesAt, hacc_ep, loopAccesses]
    · simp [hlen_ep, loopSteps]
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | hev
      · exact ⟨hsp, rfl⟩
      · exact hlow_ep ev hev
  | k + 1, idx, acc, m, s, hsum, hacc_le, hb, hag, hmem, himg, hpc, hsp, hra, hx6, hx7, hx12, hx13, hx14, hpres => by
    have hcnt_lt := blocksCount_lt refMem a
    have hidx_lt : idx < blocksCount refMem a := by omega
    have hacc_lt : acc < 2 ^ 64 := by omega
    have hacc1_lt : acc + 1 < 2 ^ 64 := by omega
    have hpi_fit := fits_node_pi hfit_base hidx_lt
    have hsl_fit := fits_node_slot hfit_base hidx_lt
    have hnode_al := blockNodeAddr_mod8 (p := a.preset) (m := refMem) (a := a) hstore_al hbo_al idx
    have hpi_al : (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PROPOSER_INDEX) % 8 = 0 := by
      unfold BLOCK_NODE_PROPOSER_INDEX; omega
    have hsl_al : (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT) % 8 = 0 := by
      unfold BLOCK_NODE_SLOT; omega
    have hpi_sz : BLOCK_NODE_PROPOSER_INDEX + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_PROPOSER_INDEX; cases a.preset <;> decide
    have hsl_sz : BLOCK_NODE_SLOT + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_SLOT; cases a.preset <;> decide
    have hperm_pi := canRead_node_field hread hfit_base hidx_lt hpi_sz
    have hperm_sl := canRead_node_field hread hfit_base hidx_lt hsl_sz
    have haddr_pi64 : s.reg 12#5 + 72#64 = addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PROPOSER_INDEX) := by
      rw [hx12, show (72#64 : BitVec 64) = BitVec.ofNat 64 BLOCK_NODE_PROPOSER_INDEX from rfl, addr_add_always]
    have haddr_sl64 : s.reg 12#5 + 64#64 = addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT) := by
      rw [hx12, show (64#64 : BitVec 64) = BitVec.ofNat 64 BLOCK_NODE_SLOT from rfl, addr_add_always]
    have hnext_addr : blockNodeAddr a.preset refMem a idx + blockNodeSize a.preset =
        blockNodeAddr a.preset refMem a (idx + 1) := by
      unfold blockNodeAddr; rw [Nat.succ_mul]; omega
    -- 0x26: c.beqz a3, +24 (not taken)
    obtain ⟨m1, hm1, hb1, hag1⟩ := step_26 a.preset m s e.base hag hb hwin hba himg himgRead hpad hpc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s i26 := ⟨_, rfl⟩
    rw [← hs1_eq] at hag1
    have hne0 : s.reg 13#5 ≠ 0#64 := by
      rw [hx13]; intro heq
      have h0 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at h0
      change k + 1 = 0 at h0; omega
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x28 := by
      rw [hs1_eq, cpuStep_26]; simp [hne0, cpuAdvance_pc, hpc, BitVec.add_assoc]
    have hs1_mem : s1.mem = refMem := by rw [hs1_eq, cpuStep_26, cpu_pc_branch_mem, hmem]
    have hs1_img : ∀ i < 70, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      rw [hs1_mem, ← hmem]; exact himg
    have hs1_reg : ∀ r, s1.reg r = s.reg r := fun r => by rw [hs1_eq, cpuStep_26, cpu_pc_branch_reg]
    -- 0x28: c.ld a5, 72(a2)
    have haddr_28 : s1.reg 12#5 + BitVec.ofNat 64 (72#12 : BitVec 12).toNat =
        addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PROPOSER_INDEX) := by
      rw [hs1_reg, show (72#12 : BitVec 12).toNat = 72 from rfl]
      simpa using haddr_pi64
    obtain ⟨m2, hm2, hb2, hag2⟩ := step_cld a.preset m1 s1 e.base 0x28 (by decide) (by decide) (by decide)
      0x663c#16 (lh_28 a.preset) (by decide) 9#5 72#12 (by decide) (by decide)
      i28 rfl (dec_28 m1 hb1) (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PROPOSER_INDEX)
      hpi_fit hpi_al haddr_28 hag1 hb1 hwin hba hs1_img himgRead hpad hrw hs1_pc hperm_pi
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i28 := ⟨_, rfl⟩
    rw [show BitVec.ofNat 64 (72#12 : BitVec 12).toNat = 72#64 from rfl, ← cpuStep_28, ← hs2_eq] at hag2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x2a := by
      rw [hs2_eq, cpuStep_28, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = refMem := by rw [hs2_eq, cpuStep_28, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    have hs2_img : ∀ i < 70, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      rw [hs2_mem, ← hmem]; exact himg
    have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_eq, cpuStep_28, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hsp]
    have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_eq, cpuStep_28, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hra]
    have hs2_x6 : s2.reg 6#5 = BitVec.ofNat 64 targetProposer := by
      rw [hs2_eq, cpuStep_28, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hx6]
    have hs2_x7 : s2.reg 7#5 = BitVec.ofNat 64 targetSlot := by
      rw [hs2_eq, cpuStep_28, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hx7]
    have hs2_x12 : s2.reg 12#5 = addr (blockNodeAddr a.preset refMem a idx) := by
      rw [hs2_eq, cpuStep_28, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hx12]
    have hs2_x13 : s2.reg 13#5 = BitVec.ofNat 64 (k + 1) := by
      rw [hs2_eq, cpuStep_28, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hx13]
    have hs2_x14 : s2.reg 14#5 = BitVec.ofNat 64 acc := by
      rw [hs2_eq, cpuStep_28, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg, hx14]
    have hs2_x15 : s2.reg 15#5 = BitVec.ofNat 64 (nodeProposerIndex a.preset refMem a idx) := by
      rw [hs2_eq, cpuStep_28, cpuPut_reg_eq _ (by decide), hs1_mem, hs1_reg, haddr_pi64]
      exact read64Mem_eq_ofNat_u64At refMem _ hpi_fit
    have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      rw [hs2_eq, cpuStep_28, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_15 hr),
        cpuAdvance_reg, hs1_reg]
      exact hpres r hr
    -- 0x2a: bne a5, t1, +12
    obtain ⟨m3, hm3, hb3, hag3⟩ := step_2a a.preset m2 s2 e.base hag2 hb2 hwin hba hs2_img himgRead hpad hs2_pc
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i2a := ⟨_, rfl⟩
    rw [← hs3_eq] at hag3
    have hs3_mem : s3.mem = refMem := by rw [hs3_eq, cpuStep_2a, cpu_pc_branch_mem, hs2_mem]
    have hs3_img : ∀ i < 70, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      rw [hs3_mem, ← hmem]; exact himg
    have hs3_reg : ∀ r, s3.reg r = s2.reg r := fun r => by rw [hs3_eq, cpuStep_2a, cpu_pc_branch_reg]
    have hpi_iff : s2.reg 15#5 = s2.reg 6#5 ↔ nodeProposerIndex a.preset refMem a idx = targetProposer := by
      rw [hs2_x15, hs2_x6]
      have h1 := nodeProposerIndex_lt a.preset refMem a idx
      constructor
      · intro heq
        have hn := congrArg BitVec.toNat heq
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt htp] at hn
      · intro h; rw [h]
    have hev28_acc : dataAccessesAt s1 i28 =
        [⟨false, addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PROPOSER_INDEX), 8⟩] := by
      simp only [dataAccessesAt]; rw [hs1_reg, haddr_pi64]
    by_cases hpi_eq : nodeProposerIndex a.preset refMem a idx = targetProposer
    · -- Proposer matched: fall through to 0x2e
      have hpi_reg : s2.reg 15#5 = s2.reg 6#5 := hpi_iff.mpr hpi_eq
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x2e := by
        rw [hs3_eq, cpuStep_2a]; simp [hpi_reg, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]
      -- 0x2e: c.ld a5, 64(a2)
      have haddr_2e : s3.reg 12#5 + BitVec.ofNat 64 (64#12 : BitVec 12).toNat =
          addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT) := by
        rw [hs3_reg, hs2_x12, show (64#12 : BitVec 12).toNat = 64 from rfl]
        simpa [hx12] using haddr_sl64
      obtain ⟨m4, hm4, hb4, hag4⟩ := step_cld a.preset m3 s3 e.base 0x2e (by decide) (by decide) (by decide)
        0x623c#16 (lh_2e a.preset) (by decide) 8#5 64#12 (by decide) (by decide)
        i2e rfl (dec_2e m3 hb3) (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT)
        hsl_fit hsl_al haddr_2e hag3 hb3 hwin hba hs3_img himgRead hpad hrw hs3_pc hperm_sl
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 i2e := ⟨_, rfl⟩
      rw [show BitVec.ofNat 64 (64#12 : BitVec 12).toNat = 64#64 from rfl, ← cpuStep_2e, ← hs4_eq] at hag4
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x30 := by
        rw [hs4_eq, cpuStep_2e, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
      have hs4_mem : s4.mem = refMem := by rw [hs4_eq, cpuStep_2e, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_img : ∀ i < 70, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        rw [hs4_mem, ← hmem]; exact himg
      have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs4_eq, cpuStep_2e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_sp]
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_eq, cpuStep_2e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_ra]
      have hs4_x6 : s4.reg 6#5 = BitVec.ofNat 64 targetProposer := by
        rw [hs4_eq, cpuStep_2e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x6]
      have hs4_x7 : s4.reg 7#5 = BitVec.ofNat 64 targetSlot := by
        rw [hs4_eq, cpuStep_2e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x7]
      have hs4_x12 : s4.reg 12#5 = addr (blockNodeAddr a.preset refMem a idx) := by
        rw [hs4_eq, cpuStep_2e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x12]
      have hs4_x13 : s4.reg 13#5 = BitVec.ofNat 64 (k + 1) := by
        rw [hs4_eq, cpuStep_2e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x13]
      have hs4_x14 : s4.reg 14#5 = BitVec.ofNat 64 acc := by
        rw [hs4_eq, cpuStep_2e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x14]
      have hs4_x15 : s4.reg 15#5 = BitVec.ofNat 64 (nodeSlot a.preset refMem a idx) := by
        rw [hs4_eq, cpuStep_2e, cpuPut_reg_eq _ (by decide), hs3_mem, hs3_reg, hs2_x12]
        have htmp : addr (blockNodeAddr a.preset refMem a idx) + 64#64 =
            addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT) := by
          simpa [hx12] using haddr_sl64
        rw [htmp]; exact read64Mem_eq_ofNat_u64At refMem _ hsl_fit
      have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        rw [hs4_eq, cpuStep_2e, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_15 hr),
          cpuAdvance_reg, hs3_reg]
        exact hs2_pres r hr
      -- 0x30: bne a5, t2, +6
      obtain ⟨m5, hm5, hb5, hag5⟩ := step_30 a.preset m4 s4 e.base hag4 hb4 hwin hba hs4_img himgRead hpad hs4_pc
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 i30 := ⟨_, rfl⟩
      rw [← hs5_eq] at hag5
      have hs5_mem : s5.mem = refMem := by rw [hs5_eq, cpuStep_30, cpu_pc_branch_mem, hs4_mem]
      have hs5_img : ∀ i < 70, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        rw [hs5_mem, ← hmem]; exact himg
      have hs5_reg : ∀ r, s5.reg r = s4.reg r := fun r => by rw [hs5_eq, cpuStep_30, cpu_pc_branch_reg]
      have hsl_iff : s4.reg 15#5 = s4.reg 7#5 ↔ nodeSlot a.preset refMem a idx = targetSlot := by
        rw [hs4_x15, hs4_x7]
        have h1 := nodeSlot_lt a.preset refMem a idx
        constructor
        · intro heq
          have hn := congrArg BitVec.toNat heq
          rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hts] at hn
        · intro h; rw [h]
      have hev2e_acc : dataAccessesAt s3 i2e =
          [⟨false, addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT), 8⟩] := by
        simp only [dataAccessesAt]; rw [hs3_reg, hs2_x12]; rw [← hx12, haddr_sl64]
      by_cases hsl_eq : nodeSlot a.preset refMem a idx = targetSlot
      · -- Both proposer & slot match: fall through to 0x34 (c.addi a4, 1) -> 0x36 -> 0x3a -> 0x3c
        have hsl_reg : s4.reg 15#5 = s4.reg 7#5 := hsl_iff.mpr hsl_eq
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x34 := by
          rw [hs5_eq, cpuStep_30]; simp [hsl_reg, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]
        -- 0x34: c.addi a4, 1
        obtain ⟨m6, hm6, hb6, hag6⟩ := step_34 a.preset m5 s5 e.base hag5 hb5 hwin hba hs5_img himgRead hpad hs5_pc
        obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 i34 := ⟨_, rfl⟩
        rw [← hs6_eq] at hag6
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x36 := by
          rw [hs6_eq, cpuStep_34, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
        have hs6_mem : s6.mem = refMem := by rw [hs6_eq, cpuStep_34, cpuPut_mem, cpuAdvance_mem, hs5_mem]
        have hs6_img : ∀ i < 70, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
          rw [hs6_mem, ← hmem]; exact himg
        have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs6_eq, cpuStep_34, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_sp]
        have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs6_eq, cpuStep_34, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_ra]
        have hs6_x6 : s6.reg 6#5 = BitVec.ofNat 64 targetProposer := by
          rw [hs6_eq, cpuStep_34, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_x6]
        have hs6_x7 : s6.reg 7#5 = BitVec.ofNat 64 targetSlot := by
          rw [hs6_eq, cpuStep_34, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_x7]
        have hs6_x12 : s6.reg 12#5 = addr (blockNodeAddr a.preset refMem a idx) := by
          rw [hs6_eq, cpuStep_34, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_x12]
        have hs6_x13 : s6.reg 13#5 = BitVec.ofNat 64 (k + 1) := by
          rw [hs6_eq, cpuStep_34, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_x13]
        have hs6_x14 : s6.reg 14#5 = BitVec.ofNat 64 (acc + 1) := by
          rw [hs6_eq, cpuStep_34, cpuPut_reg_eq _ (by decide), hs5_reg, hs4_x14,
            show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add]
        have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr
          rw [hs6_eq, cpuStep_34, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_14 hr),
            cpuAdvance_reg, hs5_reg]
          exact hs4_pres r hr
        -- 0x36: addi a2, a2, blockNodeSize
        obtain ⟨m7, hm7, hb7, hag7⟩ := step_36 a.preset m6 s6 e.base hag6 hb6 hwin hba hs6_img himgRead hpad hs6_pc
        obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 (i36 a.preset) := ⟨_, rfl⟩
        rw [← hs7_eq] at hag7
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x3a := by
          rw [hs7_eq, cpuStep_36, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc]; rfl
        have hs7_mem : s7.mem = refMem := by rw [hs7_eq, cpuStep_36, cpuPut_mem, cpuAdvance_mem, hs6_mem]
        have hs7_img : ∀ i < 70, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
          rw [hs7_mem, ← hmem]; exact himg
        have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs7_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_sp]
        have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs7_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_ra]
        have hs7_x6 : s7.reg 6#5 = BitVec.ofNat 64 targetProposer := by
          rw [hs7_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x6]
        have hs7_x7 : s7.reg 7#5 = BitVec.ofNat 64 targetSlot := by
          rw [hs7_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x7]
        have hs7_x12 : s7.reg 12#5 = addr (blockNodeAddr a.preset refMem a (idx + 1)) := by
          rw [hs7_eq, cpuStep_36, cpuPut_reg_eq _ (by decide), hs6_x12]
          have hse : ((BitVec.ofNat 12 (blockNodeSize a.preset)).signExtend 64) =
              BitVec.ofNat 64 (blockNodeSize a.preset) := by cases a.preset <;> decide
          rw [hse, addr_add_always, hnext_addr]
        have hs7_x13 : s7.reg 13#5 = BitVec.ofNat 64 (k + 1) := by
          rw [hs7_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x13]
        have hs7_x14 : s7.reg 14#5 = BitVec.ofNat 64 (acc + 1) := by
          rw [hs7_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x14]
        have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr
          rw [hs7_eq, cpuStep_36, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_12 hr), cpuAdvance_reg]
          exact hs6_pres r hr
        -- 0x3a: c.addi a3, -1
        obtain ⟨m8, hm8, hb8, hag8⟩ := step_3a a.preset m7 s7 e.base hag7 hb7 hwin hba hs7_img himgRead hpad hs7_pc
        obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 i3a := ⟨_, rfl⟩
        rw [← hs8_eq] at hag8
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x3c := by
          rw [hs8_eq, cpuStep_3a, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc]; rfl
        have hs8_mem : s8.mem = refMem := by rw [hs8_eq, cpuStep_3a, cpuPut_mem, cpuAdvance_mem, hs7_mem]
        have hs8_img : ∀ i < 70, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
          rw [hs8_mem, ← hmem]; exact himg
        have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs8_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_sp]
        have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs8_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_ra]
        have hs8_x6 : s8.reg 6#5 = BitVec.ofNat 64 targetProposer := by
          rw [hs8_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_x6]
        have hs8_x7 : s8.reg 7#5 = BitVec.ofNat 64 targetSlot := by
          rw [hs8_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_x7]
        have hs8_x12 : s8.reg 12#5 = addr (blockNodeAddr a.preset refMem a (idx + 1)) := by
          rw [hs8_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_x12]
        have hs8_x13 : s8.reg 13#5 = BitVec.ofNat 64 k := by
          rw [hs8_eq, cpuStep_3a, cpuPut_reg_eq _ (by decide), hs7_x13]
          exact bitvec_succ_add_neg1 k
        have hs8_x14 : s8.reg 14#5 = BitVec.ofNat 64 (acc + 1) := by
          rw [hs8_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_x14]
        have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr
          rw [hs8_eq, cpuStep_3a, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_13 hr), cpuAdvance_reg]
          exact hs7_pres r hr
        -- 0x3c: c.j -22 -> 0x26
        obtain ⟨m9, hm9, hb9, hag9⟩ := step_3c a.preset m8 s8 e.base hag8 hb8 hwin hba hs8_img himgRead hpad hs8_pc
        obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 i3c := ⟨_, rfl⟩
        rw [← hs9_eq] at hag9
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x26 := by
          rw [hs9_eq, cpuStep_3c, hs8_pc, BitVec.add_assoc]; rfl
        have hs9_mem : s9.mem = refMem := by rw [hs9_eq, cpuStep_3c]; exact hs8_mem
        have hs9_img : ∀ i < 70, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
          rw [hs9_mem, ← hmem]; exact himg
        have hs9_reg : ∀ r, s9.reg r = s8.reg r := fun _ => by rw [hs9_eq, cpuStep_3c, cpu_with_pc_reg]
        obtain ⟨mf, sf, evs_tail, hw_tail, ha0_tail, hmem_tail, hret, hacc_tail, hlen_tail, hlow_tail⟩ :=
          eval_loop e refMem a targetProposer targetSlot htp hts hwin hba himgRead hpad hrw hread
            hstore_al hbo_al hfit_base hra_even k (idx + 1) (acc + 1) m9 s9 (by omega) (by omega)
            hb9 hag9 hs9_mem hs9_img hs9_pc
            ((hs9_reg _).trans hs8_sp) ((hs9_reg _).trans hs8_ra)
            ((hs9_reg _).trans hs8_x6) ((hs9_reg _).trans hs8_x7)
            ((hs9_reg _).trans hs8_x12) ((hs9_reg _).trans hs8_x13) ((hs9_reg _).trans hs8_x14)
            (fun r hr => (hs9_reg _).trans (hs8_pres r hr))
        let evs9 : List Event :=
          [⟨s.pc, s.reg 2#5, dataAccessesAt s i26, none⟩,
           ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i28, none⟩,
           ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i2a, none⟩,
           ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i2e, none⟩,
           ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i30, none⟩,
           ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i34, none⟩,
           ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (i36 a.preset), none⟩,
           ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i3a, none⟩,
           ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i3c, none⟩]
        refine ⟨mf, sf, evs9 ++ evs_tail,
          .step rfl hm1 hs1_eq hag1 (.step rfl hm2 hs2_eq hag2
            (.step rfl hm3 hs3_eq hag3 (.step rfl hm4 hs4_eq hag4
              (.step rfl hm5 hs5_eq hag5 (.step rfl hm6 hs6_eq hag6
                (.step rfl hm7 hs7_eq hag7 (.step rfl hm8 hs8_eq hag8
                  (.step rfl hm9 hs9_eq hag9 hw_tail)))))))),
          ?_, hmem_tail, hret, ?_, ?_, ?_⟩
        · rw [ha0_tail]
          congr 1; congr 1
          dsimp only [countMatchingNodes]
          simp [hpi_eq, hsl_eq]
          omega
        · have hevs9_acc : evs9.flatMap Event.accesses =
              [⟨false, addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PROPOSER_INDEX), 8⟩,
               ⟨false, addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT), 8⟩] := by
            dsimp only [evs9]
            rw [hev28_acc, hev2e_acc]
            simp [dataAccessesAt]
          rw [List.flatMap_append, hevs9_acc, hacc_tail, loopAccesses]
          simp [hpi_eq]
        · dsimp only [evs9]
          simp only [List.length_append, List.length_cons, List.length_nil, hlen_tail, loopSteps,
            hpi_eq, hsl_eq, ↓reduceIte]
        · intro ev hev
          rw [List.mem_append] at hev
          rcases hev with h9 | htl
          · simp only [evs9, List.mem_cons, List.not_mem_nil, or_false] at h9
            rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨hsp, rfl⟩
            · exact ⟨(hs1_reg 2#5).trans hsp, rfl⟩
            · exact ⟨hs2_sp, rfl⟩
            · exact ⟨(hs3_reg 2#5).trans hs2_sp, rfl⟩
            · exact ⟨hs4_sp, rfl⟩
            · exact ⟨(hs5_reg 2#5).trans hs4_sp, rfl⟩
            · exact ⟨hs6_sp, rfl⟩
            · exact ⟨hs7_sp, rfl⟩
            · exact ⟨hs8_sp, rfl⟩
          · exact hlow_tail ev htl
      · -- Proposer match, slot mismatch: branch to 0x36 -> 0x3a -> 0x3c
        have hsl_ne : s4.reg 15#5 ≠ s4.reg 7#5 := mt hsl_iff.mp hsl_eq
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x36 := by
          rw [hs5_eq, cpuStep_30]; simp [hsl_ne, hs4_pc, BitVec.add_assoc]
        -- 0x36: addi a2, a2, blockNodeSize
        obtain ⟨m6, hm6, hb6, hag6⟩ := step_36 a.preset m5 s5 e.base hag5 hb5 hwin hba hs5_img himgRead hpad hs5_pc
        obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 (i36 a.preset) := ⟨_, rfl⟩
        rw [← hs6_eq] at hag6
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x3a := by
          rw [hs6_eq, cpuStep_36, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
        have hs6_mem : s6.mem = refMem := by rw [hs6_eq, cpuStep_36, cpuPut_mem, cpuAdvance_mem, hs5_mem]
        have hs6_img : ∀ i < 70, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
          rw [hs6_mem, ← hmem]; exact himg
        have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs6_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_sp]
        have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs6_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_ra]
        have hs6_x6 : s6.reg 6#5 = BitVec.ofNat 64 targetProposer := by
          rw [hs6_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_x6]
        have hs6_x7 : s6.reg 7#5 = BitVec.ofNat 64 targetSlot := by
          rw [hs6_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_x7]
        have hs6_x12 : s6.reg 12#5 = addr (blockNodeAddr a.preset refMem a (idx + 1)) := by
          rw [hs6_eq, cpuStep_36, cpuPut_reg_eq _ (by decide), hs5_reg, hs4_x12]
          have hse : ((BitVec.ofNat 12 (blockNodeSize a.preset)).signExtend 64) =
              BitVec.ofNat 64 (blockNodeSize a.preset) := by cases a.preset <;> decide
          rw [hse, addr_add_always, hnext_addr]
        have hs6_x13 : s6.reg 13#5 = BitVec.ofNat 64 (k + 1) := by
          rw [hs6_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_x13]
        have hs6_x14 : s6.reg 14#5 = BitVec.ofNat 64 acc := by
          rw [hs6_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_x14]
        have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr
          rw [hs6_eq, cpuStep_36, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_12 hr),
            cpuAdvance_reg, hs5_reg]
          exact hs4_pres r hr
        -- 0x3a: c.addi a3, -1
        obtain ⟨m7, hm7, hb7, hag7⟩ := step_3a a.preset m6 s6 e.base hag6 hb6 hwin hba hs6_img himgRead hpad hs6_pc
        obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 i3a := ⟨_, rfl⟩
        rw [← hs7_eq] at hag7
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x3c := by
          rw [hs7_eq, cpuStep_3a, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc]; rfl
        have hs7_mem : s7.mem = refMem := by rw [hs7_eq, cpuStep_3a, cpuPut_mem, cpuAdvance_mem, hs6_mem]
        have hs7_img : ∀ i < 70, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
          rw [hs7_mem, ← hmem]; exact himg
        have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by
          rw [hs7_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_sp]
        have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs7_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_ra]
        have hs7_x6 : s7.reg 6#5 = BitVec.ofNat 64 targetProposer := by
          rw [hs7_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x6]
        have hs7_x7 : s7.reg 7#5 = BitVec.ofNat 64 targetSlot := by
          rw [hs7_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x7]
        have hs7_x12 : s7.reg 12#5 = addr (blockNodeAddr a.preset refMem a (idx + 1)) := by
          rw [hs7_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x12]
        have hs7_x13 : s7.reg 13#5 = BitVec.ofNat 64 k := by
          rw [hs7_eq, cpuStep_3a, cpuPut_reg_eq _ (by decide), hs6_x13]
          exact bitvec_succ_add_neg1 k
        have hs7_x14 : s7.reg 14#5 = BitVec.ofNat 64 acc := by
          rw [hs7_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x14]
        have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          intro r hr
          rw [hs7_eq, cpuStep_3a, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_13 hr), cpuAdvance_reg]
          exact hs6_pres r hr
        -- 0x3c: c.j -22 -> 0x26
        obtain ⟨m8, hm8, hb8, hag8⟩ := step_3c a.preset m7 s7 e.base hag7 hb7 hwin hba hs7_img himgRead hpad hs7_pc
        obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 i3c := ⟨_, rfl⟩
        rw [← hs8_eq] at hag8
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x26 := by
          rw [hs8_eq, cpuStep_3c, hs7_pc, BitVec.add_assoc]; rfl
        have hs8_mem : s8.mem = refMem := by rw [hs8_eq, cpuStep_3c]; exact hs7_mem
        have hs8_img : ∀ i < 70, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
          rw [hs8_mem, ← hmem]; exact himg
        have hs8_reg : ∀ r, s8.reg r = s7.reg r := fun _ => by rw [hs8_eq, cpuStep_3c, cpu_with_pc_reg]
        obtain ⟨mf, sf, evs_tail, hw_tail, ha0_tail, hmem_tail, hret, hacc_tail, hlen_tail, hlow_tail⟩ :=
          eval_loop e refMem a targetProposer targetSlot htp hts hwin hba himgRead hpad hrw hread
            hstore_al hbo_al hfit_base hra_even k (idx + 1) acc m8 s8 (by omega) (by omega)
            hb8 hag8 hs8_mem hs8_img hs8_pc
            ((hs8_reg _).trans hs7_sp) ((hs8_reg _).trans hs7_ra)
            ((hs8_reg _).trans hs7_x6) ((hs8_reg _).trans hs7_x7)
            ((hs8_reg _).trans hs7_x12) ((hs8_reg _).trans hs7_x13) ((hs8_reg _).trans hs7_x14)
            (fun r hr => (hs8_reg _).trans (hs7_pres r hr))
        let evs8 : List Event :=
          [⟨s.pc, s.reg 2#5, dataAccessesAt s i26, none⟩,
           ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i28, none⟩,
           ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i2a, none⟩,
           ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i2e, none⟩,
           ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i30, none⟩,
           ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (i36 a.preset), none⟩,
           ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i3a, none⟩,
           ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i3c, none⟩]
        refine ⟨mf, sf, evs8 ++ evs_tail,
          .step rfl hm1 hs1_eq hag1 (.step rfl hm2 hs2_eq hag2
            (.step rfl hm3 hs3_eq hag3 (.step rfl hm4 hs4_eq hag4
              (.step rfl hm5 hs5_eq hag5 (.step rfl hm6 hs6_eq hag6
                (.step rfl hm7 hs7_eq hag7 (.step rfl hm8 hs8_eq hag8 hw_tail))))))),
          ?_, hmem_tail, hret, ?_, ?_, ?_⟩
        · rw [ha0_tail]
          congr 1; congr 1
          dsimp only [countMatchingNodes]
          simp [hpi_eq, hsl_eq]
        · have hevs8_acc : evs8.flatMap Event.accesses =
              [⟨false, addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PROPOSER_INDEX), 8⟩,
               ⟨false, addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_SLOT), 8⟩] := by
            dsimp only [evs8]
            rw [hev28_acc, hev2e_acc]
            simp [dataAccessesAt]
          rw [List.flatMap_append, hevs8_acc, hacc_tail, loopAccesses]
          simp [hpi_eq]
        · dsimp only [evs8]
          simp only [List.length_append, List.length_cons, List.length_nil, hlen_tail, loopSteps,
            hpi_eq, hsl_eq, ↓reduceIte]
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
    · -- Proposer mismatch: branch to 0x36 -> 0x3a -> 0x3c
      have hpi_ne : s2.reg 15#5 ≠ s2.reg 6#5 := mt hpi_iff.mp hpi_eq
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x36 := by
        rw [hs3_eq, cpuStep_2a]; simp [hpi_ne, hs2_pc, BitVec.add_assoc]
      -- 0x36: addi a2, a2, blockNodeSize
      obtain ⟨m4, hm4, hb4, hag4⟩ := step_36 a.preset m3 s3 e.base hag3 hb3 hwin hba hs3_img himgRead hpad hs3_pc
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 (i36 a.preset) := ⟨_, rfl⟩
      rw [← hs4_eq] at hag4
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x3a := by
        rw [hs4_eq, cpuStep_36, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
      have hs4_mem : s4.mem = refMem := by rw [hs4_eq, cpuStep_36, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_img : ∀ i < 70, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        rw [hs4_mem, ← hmem]; exact himg
      have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs4_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_sp]
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_ra]
      have hs4_x6 : s4.reg 6#5 = BitVec.ofNat 64 targetProposer := by
        rw [hs4_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x6]
      have hs4_x7 : s4.reg 7#5 = BitVec.ofNat 64 targetSlot := by
        rw [hs4_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x7]
      have hs4_x12 : s4.reg 12#5 = addr (blockNodeAddr a.preset refMem a (idx + 1)) := by
        rw [hs4_eq, cpuStep_36, cpuPut_reg_eq _ (by decide), hs3_reg, hs2_x12]
        have hse : ((BitVec.ofNat 12 (blockNodeSize a.preset)).signExtend 64) =
            BitVec.ofNat 64 (blockNodeSize a.preset) := by cases a.preset <;> decide
        rw [hse, addr_add_always, hnext_addr]
      have hs4_x13 : s4.reg 13#5 = BitVec.ofNat 64 (k + 1) := by
        rw [hs4_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x13]
      have hs4_x14 : s4.reg 14#5 = BitVec.ofNat 64 acc := by
        rw [hs4_eq, cpuStep_36, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_reg, hs2_x14]
      have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        rw [hs4_eq, cpuStep_36, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_12 hr),
          cpuAdvance_reg, hs3_reg]
        exact hs2_pres r hr
      -- 0x3a: c.addi a3, -1
      obtain ⟨m5, hm5, hb5, hag5⟩ := step_3a a.preset m4 s4 e.base hag4 hb4 hwin hba hs4_img himgRead hpad hs4_pc
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 i3a := ⟨_, rfl⟩
      rw [← hs5_eq] at hag5
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x3c := by
        rw [hs5_eq, cpuStep_3a, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
      have hs5_mem : s5.mem = refMem := by rw [hs5_eq, cpuStep_3a, cpuPut_mem, cpuAdvance_mem, hs4_mem]
      have hs5_img : ∀ i < 70, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        rw [hs5_mem, ← hmem]; exact himg
      have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs5_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_sp]
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs5_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_ra]
      have hs5_x6 : s5.reg 6#5 = BitVec.ofNat 64 targetProposer := by
        rw [hs5_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_x6]
      have hs5_x7 : s5.reg 7#5 = BitVec.ofNat 64 targetSlot := by
        rw [hs5_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_x7]
      have hs5_x12 : s5.reg 12#5 = addr (blockNodeAddr a.preset refMem a (idx + 1)) := by
        rw [hs5_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_x12]
      have hs5_x13 : s5.reg 13#5 = BitVec.ofNat 64 k := by
        rw [hs5_eq, cpuStep_3a, cpuPut_reg_eq _ (by decide), hs4_x13]
        exact bitvec_succ_add_neg1 k
      have hs5_x14 : s5.reg 14#5 = BitVec.ofNat 64 acc := by
        rw [hs5_eq, cpuStep_3a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_x14]
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr
        rw [hs5_eq, cpuStep_3a, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_13 hr), cpuAdvance_reg]
        exact hs4_pres r hr
      -- 0x3c: c.j -22 -> 0x26
      obtain ⟨m6, hm6, hb6, hag6⟩ := step_3c a.preset m5 s5 e.base hag5 hb5 hwin hba hs5_img himgRead hpad hs5_pc
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 i3c := ⟨_, rfl⟩
      rw [← hs6_eq] at hag6
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x26 := by
        rw [hs6_eq, cpuStep_3c, hs5_pc, BitVec.add_assoc]; rfl
      have hs6_mem : s6.mem = refMem := by rw [hs6_eq, cpuStep_3c]; exact hs5_mem
      have hs6_img : ∀ i < 70, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
        rw [hs6_mem, ← hmem]; exact himg
      have hs6_reg : ∀ r, s6.reg r = s5.reg r := fun _ => by rw [hs6_eq, cpuStep_3c, cpu_with_pc_reg]
      obtain ⟨mf, sf, evs_tail, hw_tail, ha0_tail, hmem_tail, hret, hacc_tail, hlen_tail, hlow_tail⟩ :=
        eval_loop e refMem a targetProposer targetSlot htp hts hwin hba himgRead hpad hrw hread
          hstore_al hbo_al hfit_base hra_even k (idx + 1) acc m6 s6 (by omega) (by omega)
          hb6 hag6 hs6_mem hs6_img hs6_pc
          ((hs6_reg _).trans hs5_sp) ((hs6_reg _).trans hs5_ra)
          ((hs6_reg _).trans hs5_x6) ((hs6_reg _).trans hs5_x7)
          ((hs6_reg _).trans hs5_x12) ((hs6_reg _).trans hs5_x13) ((hs6_reg _).trans hs5_x14)
          (fun r hr => (hs6_reg _).trans (hs5_pres r hr))
      let evs6 : List Event :=
        [⟨s.pc, s.reg 2#5, dataAccessesAt s i26, none⟩,
         ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i28, none⟩,
         ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i2a, none⟩,
         ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (i36 a.preset), none⟩,
         ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i3a, none⟩,
         ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i3c, none⟩]
      refine ⟨mf, sf, evs6 ++ evs_tail,
        .step rfl hm1 hs1_eq hag1 (.step rfl hm2 hs2_eq hag2
          (.step rfl hm3 hs3_eq hag3 (.step rfl hm4 hs4_eq hag4
            (.step rfl hm5 hs5_eq hag5 (.step rfl hm6 hs6_eq hag6 hw_tail))))),
        ?_, hmem_tail, hret, ?_, ?_, ?_⟩
      · rw [ha0_tail]
        congr 1; congr 1
        dsimp only [countMatchingNodes]
        simp [hpi_eq]
      · have hevs6_acc : evs6.flatMap Event.accesses =
            [⟨false, addr (blockNodeAddr a.preset refMem a idx + BLOCK_NODE_PROPOSER_INDEX), 8⟩] := by
          dsimp only [evs6]
          rw [hev28_acc]
          simp [dataAccessesAt]
        rw [List.flatMap_append, hevs6_acc, hacc_tail, loopAccesses]
        simp [hpi_eq]
      · dsimp only [evs6]
        simp only [List.length_append, List.length_cons, List.length_nil, hlen_tail, loopSteps,
          hpi_eq, ↓reduceIte]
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

/-! ## Preamble & `eval_fn` -/

private theorem eval_fn (e : Env) (refMem : Lantern.Reference.Memory) (a : Args)
    (ent : spec.entry refMem a) (hvMatch : VariantMatch e a.preset)
    (adm : Admissible (argsList a) (spec.stackBound .riscv64 refMem a)
      (spec.readable refMem a) (spec.writable refMem a) e refMem) :
    ∃ mf sf evs,
      SailWalk e.canRead e.sail e.cpu mf sf evs ∧
      (sf.reg 10#5).toNat = (if expectedBool refMem a then 1 else 0) ∧
      sf.mem = refMem ∧
      Returned e ⟨mf, sf⟩ ∧
      evs.flatMap Event.accesses = expectedAccesses refMem a ∧
      evs.length = expectedSteps refMem a ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) := by
  rcases hvMatch with ⟨v, _hv, hvp, htb, hent0, hbd_eq, hvw_eq, hpl_eq, himgRead_eq, hrw, _⟩
  have hbd : ScalarBoard e.sail := hbd_eq ▸ adm.board
  have hvw : StateAgrees e.canRead e.sail e.cpu := hvw_eq ▸ adm.view
  have hpl' : RAMWindow e.base 72 ∧ e.base.toNat % 4 = 0 ∧
      (∀ i < 70, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte v.preset i) ∧
      e.canRead (e.base + 70#64) 1 = true ∧ e.canRead (e.base + 71#64) 1 = true := hpl_eq ▸ adm.placed
  obtain ⟨hwin, hba, himg_mem, hpad⟩ := hpl'
  have himgRead : ∀ q, Within e.base.toNat 70 q → e.canRead q 1 = true := himgRead_eq ▸ adm.imageRead
  rw [hvp] at himg_mem
  rcases ent with ⟨hstore_al, hstore_fit, hbo_al, _hbo_ge, hfit_base, hnode_lt_cnt, _⟩
  have hcnt_lt := blocksCount_lt refMem a
  have hbo_lt := blocksPartOffset_lt refMem a
  have hstore_lt : a.store < 2 ^ 64 := adm.argFit a.store (by simp [argsList, IsProposerEquivocation.argsList])
  have hnode_lt : a.node < 2 ^ 64 := adm.argFit a.node (by simp [argsList, IsProposerEquivocation.argsList])
  have hcpu_mem : ∀ p, e.cpu.mem p = refMem p := adm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [adm.pc, hent0]
  have hx10 : e.cpu.reg 10#5 = addr a.store := by
    simpa [argsList, IsProposerEquivocation.argsList] using
      adm.argRegs 0 (by simp [argsList, IsProposerEquivocation.argsList])
  have hx11 : e.cpu.reg 11#5 = addr a.node := by
    simpa [argsList, IsProposerEquivocation.argsList] using
      adm.argRegs 1 (by simp [argsList, IsProposerEquivocation.argsList])
  have hbo_fit := fits_bo hstore_fit
  have hbc_fit := fits_bc hstore_fit
  have hperm_bo := canRead_store_field (off := STORE_BLOCKS_OFFSET) adm.readPerm hstore_fit
    (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; decide)
  have hperm_bc := canRead_store_field (off := STORE_BLOCKS_COUNT) adm.readPerm hstore_fit
    (by unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; decide)
  have hnode_pi_fit := fits_node_pi hfit_base hnode_lt_cnt
  have hnode_sl_fit := fits_node_slot hfit_base hnode_lt_cnt
  have hnode_pi_al : (blockNodeAddr a.preset refMem a a.node + BLOCK_NODE_PROPOSER_INDEX) % 8 = 0 := by
    have := blockNodeAddr_mod8 (p := a.preset) (m := refMem) (a := a) hstore_al hbo_al a.node
    unfold BLOCK_NODE_PROPOSER_INDEX; omega
  have hnode_sl_al : (blockNodeAddr a.preset refMem a a.node + BLOCK_NODE_SLOT) % 8 = 0 := by
    have := blockNodeAddr_mod8 (p := a.preset) (m := refMem) (a := a) hstore_al hbo_al a.node
    unfold BLOCK_NODE_SLOT; omega
  have hperm_node_pi := canRead_node_field (off := BLOCK_NODE_PROPOSER_INDEX) adm.readPerm hfit_base hnode_lt_cnt
    (by unfold BLOCK_NODE_PROPOSER_INDEX; cases a.preset <;> decide)
  have hperm_node_sl := canRead_node_field (off := BLOCK_NODE_SLOT) adm.readPerm hfit_base hnode_lt_cnt
    (by unfold BLOCK_NODE_SLOT; cases a.preset <;> decide)
  have haddr_bo64 : addr a.store + 264#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
    simpa [STORE_BLOCKS_OFFSET] using addr_add_always a.store 264
  have haddr_bc64 : addr a.store + 272#64 = addr (a.store + STORE_BLOCKS_COUNT) := by
    simpa [STORE_BLOCKS_COUNT] using addr_add_always a.store 272
  have haddr_node_pi64 : addr (blockNodeAddr a.preset refMem a a.node) + 72#64 =
      addr (blockNodeAddr a.preset refMem a a.node + BLOCK_NODE_PROPOSER_INDEX) := by
    simpa [BLOCK_NODE_PROPOSER_INDEX] using addr_add_always (blockNodeAddr a.preset refMem a a.node) 72
  have haddr_node_sl64 : addr (blockNodeAddr a.preset refMem a a.node) + 64#64 =
      addr (blockNodeAddr a.preset refMem a a.node + BLOCK_NODE_SLOT) := by
    simpa [BLOCK_NODE_SLOT] using addr_add_always (blockNodeAddr a.preset refMem a a.node) 64
  have himg0 : ∀ i < 70, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := himg_mem
  have himg_ref : ∀ i < 70, refMem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := fun i hi => by
    rw [← hcpu_mem]; exact himg0 i hi
  -- 0x00: ld a6, 264(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_load64 a.preset e.sail e.cpu e.base 0x00 (by decide) (by decide)
    0x10853803#32 (lw_00 a.preset) (not_rvc_00 a.preset) 264#12 10#5 16#5 i00 rfl (dec_00 e.sail hbd)
    (a.store + STORE_BLOCKS_OFFSET) hbo_fit (by unfold STORE_BLOCKS_OFFSET; omega)
    (by rw [hx10]; exact haddr_bo64) hvw hbd hwin hba himg0 himgRead hpad hrw hpc0 hperm_bo
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [show (264#12 : BitVec 12).signExtend 64 = 264#64 from rfl, ← cpuStep_00, ← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x04 := by
    rw [hs1_eq, cpuStep_00, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = refMem := by rw [hs1_eq, cpuStep_00, cpuPut_mem, cpuAdvance_mem]; funext p; exact hcpu_mem p
  have hs1_img : ∀ i < 70, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs1_mem]; exact himg_ref
  have hs1_x10 : s1.reg 10#5 = addr a.store := by
    rw [hs1_eq, cpuStep_00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hx10]
  have hs1_x11 : s1.reg 11#5 = addr a.node := by
    rw [hs1_eq, cpuStep_00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hx11]
  have hs1_x16 : s1.reg 16#5 = addr (blocksPartOffset refMem a) := by
    rw [hs1_eq, cpuStep_00, cpuPut_reg_eq _ (by decide), hx10, haddr_bo64]
    have h := read64Mem_eq_ofNat_u64At e.cpu.mem (a.store + STORE_BLOCKS_OFFSET) hbo_fit
    have hrw_m : u64At e.cpu.mem (a.store + STORE_BLOCKS_OFFSET) = blocksPartOffset refMem a := by
      unfold blocksPartOffset u64At; exact readLE_congr _ _ _ _ fun j _ => hcpu_mem _
    rw [h, hrw_m]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_eq, cpuStep_00, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_16 hr), cpuAdvance_reg]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuStep_00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep_00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  -- 0x04: c.add a6, a0
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_04 a.preset m1 s1 e.base hag1 hb1 hwin hba hs1_img himgRead hpad hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i04 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x06 := by
    rw [hs2_eq, cpuStep_04, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = refMem := by rw [hs2_eq, cpuStep_04, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_img : ∀ i < 70, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs2_mem]; exact himg_ref
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_eq, cpuStep_04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_sp]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_eq, cpuStep_04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_ra]
  have hs2_x10 : s2.reg 10#5 = addr a.store := by
    rw [hs2_eq, cpuStep_04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_x10]
  have hs2_x11 : s2.reg 11#5 = addr a.node := by
    rw [hs2_eq, cpuStep_04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_x11]
  have hs2_x16 : s2.reg 16#5 = addr (blocksBase refMem a) := by
    rw [hs2_eq, cpuStep_04, cpuPut_reg_eq _ (by decide), hs1_x16, hs1_x10]
    unfold addr; rw [← BitVec.ofNat_add]; congr 1; unfold blocksBase; omega
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_eq, cpuStep_04, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_16 hr), cpuAdvance_reg]; exact hs1_pres r hr
  -- 0x06: addi a7, zero, blockNodeSize
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_06 a.preset m2 s2 e.base hag2 hb2 hwin hba hs2_img himgRead hpad hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 (i06 a.preset) := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0a := by
    rw [hs3_eq, cpuStep_06, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_mem : s3.mem = refMem := by rw [hs3_eq, cpuStep_06, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_img : ∀ i < 70, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs3_mem]; exact himg_ref
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3_eq, cpuStep_06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_sp]
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_eq, cpuStep_06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_ra]
  have hs3_x10 : s3.reg 10#5 = addr a.store := by
    rw [hs3_eq, cpuStep_06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_x10]
  have hs3_x11 : s3.reg 11#5 = addr a.node := by
    rw [hs3_eq, cpuStep_06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_x11]
  have hs3_x16 : s3.reg 16#5 = addr (blocksBase refMem a) := by
    rw [hs3_eq, cpuStep_06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_x16]
  have hs3_x17 : s3.reg 17#5 = BitVec.ofNat 64 (blockNodeSize a.preset) := by
    rw [hs3_eq, cpuStep_06, cpuPut_reg_eq _ (by decide)]
    cases a.preset <;> decide
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_eq, cpuStep_06, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_17 hr), cpuAdvance_reg]; exact hs2_pres r hr
  -- 0x0a: mul a7, a1, a7
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_0a a.preset m3 s3 e.base hag3 hb3 hwin hba hs3_img himgRead hpad hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 i0a := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0e := by
    rw [hs4_eq, cpuStep_0a, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
  have hs4_mem : s4.mem = refMem := by rw [hs4_eq, cpuStep_0a, cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_img : ∀ i < 70, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs4_mem]; exact himg_ref
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs4_eq, cpuStep_0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_sp]
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_eq, cpuStep_0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_ra]
  have hs4_x10 : s4.reg 10#5 = addr a.store := by
    rw [hs4_eq, cpuStep_0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_x10]
  have hs4_x16 : s4.reg 16#5 = addr (blocksBase refMem a) := by
    rw [hs4_eq, cpuStep_0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_x16]
  have hs4_x17 : s4.reg 17#5 = BitVec.ofNat 64 (a.node * blockNodeSize a.preset) := by
    rw [hs4_eq, cpuStep_0a, cpuPut_reg_eq _ (by decide), hs3_x11, hs3_x17]
    have hnsz_pos : 0 < blockNodeSize a.preset := by cases a.preset <;> decide
    have hnsz_lt : blockNodeSize a.preset < 2 ^ 64 := by cases a.preset <;> decide
    have hmul_lt : a.node * blockNodeSize a.preset < 2 ^ 64 := by
      unfold Fits at hfit_base
      have h3 : (a.node + 1) * blockNodeSize a.preset ≤ blocksCount refMem a * blockNodeSize a.preset :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at h3
      omega
    unfold addr
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnode_lt, Nat.mod_eq_of_lt hnsz_lt,
      Nat.mod_eq_of_lt hmul_lt]
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs4_eq, cpuStep_0a, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_17 hr), cpuAdvance_reg]; exact hs3_pres r hr
  -- 0x0e: add t0, a6, a7
  obtain ⟨m5, hm5, hb5, hag5⟩ := step_0e a.preset m4 s4 e.base hag4 hb4 hwin hba hs4_img himgRead hpad hs4_pc
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 i0e := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x12 := by
    rw [hs5_eq, cpuStep_0e, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
  have hs5_mem : s5.mem = refMem := by rw [hs5_eq, cpuStep_0e, cpuPut_mem, cpuAdvance_mem, hs4_mem]
  have hs5_img : ∀ i < 70, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs5_mem]; exact himg_ref
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs5_eq, cpuStep_0e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_sp]
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_eq, cpuStep_0e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_ra]
  have hs5_x10 : s5.reg 10#5 = addr a.store := by
    rw [hs5_eq, cpuStep_0e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_x10]
  have hs5_x5 : s5.reg 5#5 = addr (blockNodeAddr a.preset refMem a a.node) := by
    rw [hs5_eq, cpuStep_0e, cpuPut_reg_eq _ (by decide), hs4_x16, hs4_x17]
    unfold addr blockNodeAddr; rw [← BitVec.ofNat_add]
  have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs5_eq, cpuStep_0e, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_5 hr), cpuAdvance_reg]; exact hs4_pres r hr
  -- 0x12: ld t1, 72(t0)
  obtain ⟨m6, hm6, hb6, hag6⟩ := step_load64 a.preset m5 s5 e.base 0x12 (by decide) (by decide)
    0x0482b303#32 (lw_12 a.preset) (not_rvc_12 a.preset) 72#12 5#5 6#5 i12 rfl (dec_12 m5 hb5)
    (blockNodeAddr a.preset refMem a a.node + BLOCK_NODE_PROPOSER_INDEX) hnode_pi_fit hnode_pi_al
    (by rw [hs5_x5]; exact haddr_node_pi64) hag5 hb5 hwin hba hs5_img himgRead hpad hrw hs5_pc hperm_node_pi
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 i12 := ⟨_, rfl⟩
  rw [show (72#12 : BitVec 12).signExtend 64 = 72#64 from rfl, ← cpuStep_12, ← hs6_eq] at hag6
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x16 := by
    rw [hs6_eq, cpuStep_12, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
  have hs6_mem : s6.mem = refMem := by rw [hs6_eq, cpuStep_12, cpuPut_mem, cpuAdvance_mem, hs5_mem]
  have hs6_img : ∀ i < 70, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs6_mem]; exact himg_ref
  have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs6_eq, cpuStep_12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_sp]
  have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6_eq, cpuStep_12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_ra]
  have hs6_x10 : s6.reg 10#5 = addr a.store := by
    rw [hs6_eq, cpuStep_12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_x10]
  have hs6_x5 : s6.reg 5#5 = addr (blockNodeAddr a.preset refMem a a.node) := by
    rw [hs6_eq, cpuStep_12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_x5]
  have hs6_x6 : s6.reg 6#5 = BitVec.ofNat 64 (nodeProposerIndex a.preset refMem a a.node) := by
    rw [hs6_eq, cpuStep_12, cpuPut_reg_eq _ (by decide), hs5_mem, hs5_x5, haddr_node_pi64]
    exact read64Mem_eq_ofNat_u64At refMem _ hnode_pi_fit
  have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs6_eq, cpuStep_12, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_6 hr), cpuAdvance_reg]; exact hs5_pres r hr
  -- 0x16: ld t2, 64(t0)
  obtain ⟨m7, hm7, hb7, hag7⟩ := step_load64 a.preset m6 s6 e.base 0x16 (by decide) (by decide)
    0x0402b383#32 (lw_16 a.preset) (not_rvc_16 a.preset) 64#12 5#5 7#5 i16 rfl (dec_16 m6 hb6)
    (blockNodeAddr a.preset refMem a a.node + BLOCK_NODE_SLOT) hnode_sl_fit hnode_sl_al
    (by rw [hs6_x5]; exact haddr_node_sl64) hag6 hb6 hwin hba hs6_img himgRead hpad hrw hs6_pc hperm_node_sl
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 i16 := ⟨_, rfl⟩
  rw [show (64#12 : BitVec 12).signExtend 64 = 64#64 from rfl, ← cpuStep_16, ← hs7_eq] at hag7
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x1a := by
    rw [hs7_eq, cpuStep_16, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc]; rfl
  have hs7_mem : s7.mem = refMem := by rw [hs7_eq, cpuStep_16, cpuPut_mem, cpuAdvance_mem, hs6_mem]
  have hs7_img : ∀ i < 70, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs7_mem]; exact himg_ref
  have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs7_eq, cpuStep_16, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_sp]
  have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs7_eq, cpuStep_16, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_ra]
  have hs7_x10 : s7.reg 10#5 = addr a.store := by
    rw [hs7_eq, cpuStep_16, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x10]
  have hs7_x6 : s7.reg 6#5 = BitVec.ofNat 64 (nodeProposerIndex a.preset refMem a a.node) := by
    rw [hs7_eq, cpuStep_16, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_x6]
  have hs7_x7 : s7.reg 7#5 = BitVec.ofNat 64 (nodeSlot a.preset refMem a a.node) := by
    rw [hs7_eq, cpuStep_16, cpuPut_reg_eq _ (by decide), hs6_mem, hs6_x5, haddr_node_sl64]
    exact read64Mem_eq_ofNat_u64At refMem _ hnode_sl_fit
  have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs7_eq, cpuStep_16, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_7 hr), cpuAdvance_reg]; exact hs6_pres r hr
  -- 0x1a: ld a3, 272(a0)
  obtain ⟨m8, hm8, hb8, hag8⟩ := step_load64 a.preset m7 s7 e.base 0x1a (by decide) (by decide)
    0x11053683#32 (lw_1a a.preset) (not_rvc_1a a.preset) 272#12 10#5 13#5 i1a rfl (dec_1a m7 hb7)
    (a.store + STORE_BLOCKS_COUNT) hbc_fit (by unfold STORE_BLOCKS_COUNT; omega)
    (by rw [hs7_x10]; exact haddr_bc64) hag7 hb7 hwin hba hs7_img himgRead hpad hrw hs7_pc hperm_bc
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 i1a := ⟨_, rfl⟩
  rw [show (272#12 : BitVec 12).signExtend 64 = 272#64 from rfl, ← cpuStep_1a, ← hs8_eq] at hag8
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1e := by
    rw [hs8_eq, cpuStep_1a, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc]; rfl
  have hs8_mem : s8.mem = refMem := by rw [hs8_eq, cpuStep_1a, cpuPut_mem, cpuAdvance_mem, hs7_mem]
  have hs8_img : ∀ i < 70, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs8_mem]; exact himg_ref
  have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs8_eq, cpuStep_1a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_sp]
  have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs8_eq, cpuStep_1a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_ra]
  have hs8_x10 : s8.reg 10#5 = addr a.store := by
    rw [hs8_eq, cpuStep_1a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_x10]
  have hs8_x6 : s8.reg 6#5 = BitVec.ofNat 64 (nodeProposerIndex a.preset refMem a a.node) := by
    rw [hs8_eq, cpuStep_1a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_x6]
  have hs8_x7 : s8.reg 7#5 = BitVec.ofNat 64 (nodeSlot a.preset refMem a a.node) := by
    rw [hs8_eq, cpuStep_1a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_x7]
  have hs8_x13 : s8.reg 13#5 = BitVec.ofNat 64 (blocksCount refMem a) := by
    rw [hs8_eq, cpuStep_1a, cpuPut_reg_eq _ (by decide), hs7_mem, hs7_x10, haddr_bc64]
    exact read64Mem_eq_ofNat_u64At refMem _ hbc_fit
  have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs8_eq, cpuStep_1a, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_13 hr), cpuAdvance_reg]; exact hs7_pres r hr
  -- 0x1e: ld a2, 264(a0)
  obtain ⟨m9, hm9, hb9, hag9⟩ := step_load64 a.preset m8 s8 e.base 0x1e (by decide) (by decide)
    0x10853603#32 (lw_1e a.preset) (not_rvc_1e a.preset) 264#12 10#5 12#5 i1e rfl (dec_1e m8 hb8)
    (a.store + STORE_BLOCKS_OFFSET) hbo_fit (by unfold STORE_BLOCKS_OFFSET; omega)
    (by rw [hs8_x10]; exact haddr_bo64) hag8 hb8 hwin hba hs8_img himgRead hpad hrw hs8_pc hperm_bo
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 i1e := ⟨_, rfl⟩
  rw [show (264#12 : BitVec 12).signExtend 64 = 264#64 from rfl, ← cpuStep_1e, ← hs9_eq] at hag9
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x22 := by
    rw [hs9_eq, cpuStep_1e, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc]; rfl
  have hs9_mem : s9.mem = refMem := by rw [hs9_eq, cpuStep_1e, cpuPut_mem, cpuAdvance_mem, hs8_mem]
  have hs9_img : ∀ i < 70, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs9_mem]; exact himg_ref
  have hs9_sp : s9.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs9_eq, cpuStep_1e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_sp]
  have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs9_eq, cpuStep_1e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_ra]
  have hs9_x10 : s9.reg 10#5 = addr a.store := by
    rw [hs9_eq, cpuStep_1e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_x10]
  have hs9_x6 : s9.reg 6#5 = BitVec.ofNat 64 (nodeProposerIndex a.preset refMem a a.node) := by
    rw [hs9_eq, cpuStep_1e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_x6]
  have hs9_x7 : s9.reg 7#5 = BitVec.ofNat 64 (nodeSlot a.preset refMem a a.node) := by
    rw [hs9_eq, cpuStep_1e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_x7]
  have hs9_x12 : s9.reg 12#5 = addr (blocksPartOffset refMem a) := by
    rw [hs9_eq, cpuStep_1e, cpuPut_reg_eq _ (by decide), hs8_mem, hs8_x10, haddr_bo64]
    exact read64Mem_eq_ofNat_u64At refMem _ hbo_fit
  have hs9_x13 : s9.reg 13#5 = BitVec.ofNat 64 (blocksCount refMem a) := by
    rw [hs9_eq, cpuStep_1e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_x13]
  have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs9_eq, cpuStep_1e, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_12 hr), cpuAdvance_reg]; exact hs8_pres r hr
  -- 0x22: c.add a2, a0
  obtain ⟨m10, hm10, hb10, hag10⟩ := step_22 a.preset m9 s9 e.base hag9 hb9 hwin hba hs9_img himgRead hpad hs9_pc
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = cpuStep s9 i22 := ⟨_, rfl⟩
  rw [← hs10_eq] at hag10
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x24 := by
    rw [hs10_eq, cpuStep_22, cpuPut_pc, cpuAdvance_pc, hs9_pc, BitVec.add_assoc]; rfl
  have hs10_mem : s10.mem = refMem := by rw [hs10_eq, cpuStep_22, cpuPut_mem, cpuAdvance_mem, hs9_mem]
  have hs10_img : ∀ i < 70, s10.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs10_mem]; exact himg_ref
  have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs10_eq, cpuStep_22, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_sp]
  have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs10_eq, cpuStep_22, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_ra]
  have hs10_x6 : s10.reg 6#5 = BitVec.ofNat 64 (nodeProposerIndex a.preset refMem a a.node) := by
    rw [hs10_eq, cpuStep_22, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_x6]
  have hs10_x7 : s10.reg 7#5 = BitVec.ofNat 64 (nodeSlot a.preset refMem a a.node) := by
    rw [hs10_eq, cpuStep_22, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_x7]
  have hs10_x12 : s10.reg 12#5 = addr (blockNodeAddr a.preset refMem a 0) := by
    rw [hs10_eq, cpuStep_22, cpuPut_reg_eq _ (by decide), hs9_x12, hs9_x10]
    unfold addr; rw [← BitVec.ofNat_add]; congr 1; unfold blockNodeAddr blocksBase; omega
  have hs10_x13 : s10.reg 13#5 = BitVec.ofNat 64 (blocksCount refMem a) := by
    rw [hs10_eq, cpuStep_22, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_x13]
  have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs10_eq, cpuStep_22, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_12 hr), cpuAdvance_reg]; exact hs9_pres r hr
  -- 0x24: c.li a4, 0
  obtain ⟨m11, hm11, hb11, hag11⟩ := step_24 a.preset m10 s10 e.base hag10 hb10 hwin hba hs10_img himgRead hpad hs10_pc
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = cpuStep s10 i24 := ⟨_, rfl⟩
  rw [← hs11_eq] at hag11
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x26 := by
    rw [hs11_eq, cpuStep_24, cpuPut_pc, cpuAdvance_pc, hs10_pc, BitVec.add_assoc]; rfl
  have hs11_mem : s11.mem = refMem := by rw [hs11_eq, cpuStep_24, cpuPut_mem, cpuAdvance_mem, hs10_mem]
  have hs11_img : ∀ i < 70, s11.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
    rw [hs11_mem]; exact himg_ref
  have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs11_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_sp]
  have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs11_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_ra]
  have hs11_x6 : s11.reg 6#5 = BitVec.ofNat 64 (nodeProposerIndex a.preset refMem a a.node) := by
    rw [hs11_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_x6]
  have hs11_x7 : s11.reg 7#5 = BitVec.ofNat 64 (nodeSlot a.preset refMem a a.node) := by
    rw [hs11_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_x7]
  have hs11_x12 : s11.reg 12#5 = addr (blockNodeAddr a.preset refMem a 0) := by
    rw [hs11_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_x12]
  have hs11_x13 : s11.reg 13#5 = BitVec.ofNat 64 (blocksCount refMem a) := by
    rw [hs11_eq, cpuStep_24, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_x13]
  have hs11_x14 : s11.reg 14#5 = BitVec.ofNat 64 0 := by
    rw [hs11_eq, cpuStep_24, cpuPut_reg_eq _ (by decide)]
  have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs11_eq, cpuStep_24, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (lp64dPreserved_ne_14 hr), cpuAdvance_reg]; exact hs10_pres r hr
  -- Run loop from 0x26
  have htp_lt := nodeProposerIndex_lt a.preset refMem a a.node
  have hts_lt := nodeSlot_lt a.preset refMem a a.node
  obtain ⟨mf, sf, evs_loop, hw_loop, ha0_loop, hmem_loop, hret, hacc_loop, hlen_loop, hlow_loop⟩ :=
    eval_loop e refMem a (nodeProposerIndex a.preset refMem a a.node) (nodeSlot a.preset refMem a a.node)
      htp_lt hts_lt hwin hba himgRead hpad hrw adm.readPerm hstore_al hbo_al hfit_base adm.raEven
      (blocksCount refMem a) 0 0 m11 s11 (Nat.zero_add _) (Nat.le_refl _)
      hb11 hag11 hs11_mem hs11_img hs11_pc hs11_sp hs11_ra
      hs11_x6 hs11_x7 hs11_x12 hs11_x13 hs11_x14 hs11_pres
  let evs11 : List Event :=
    [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i04, none⟩,
     ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (i06 a.preset), none⟩,
     ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i0a, none⟩,
     ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i0e, none⟩,
     ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i12, none⟩,
     ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i16, none⟩,
     ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i1a, none⟩,
     ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i1e, none⟩,
     ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i22, none⟩,
     ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i24, none⟩]
  have hevs11_acc : evs11.flatMap Event.accesses =
      [⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
       ⟨false, addr (blockNodeAddr a.preset refMem a a.node + BLOCK_NODE_PROPOSER_INDEX), 8⟩,
       ⟨false, addr (blockNodeAddr a.preset refMem a a.node + BLOCK_NODE_SLOT), 8⟩,
       ⟨false, addr (a.store + STORE_BLOCKS_COUNT), 8⟩,
       ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩] := by
    simp only [evs11, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      dataAccessesAt, hx10, haddr_bo64, hs5_x5, haddr_node_pi64, hs6_x5, haddr_node_sl64,
      hs7_x10, haddr_bc64, hs8_x10]
    cases a.preset <;> rfl
  refine ⟨mf, sf, evs11 ++ evs_loop,
    .step rfl hm1 hs1_eq hag1 (.step rfl hm2 hs2_eq hag2
      (.step rfl hm3 hs3_eq hag3 (.step rfl hm4 hs4_eq hag4
        (.step rfl hm5 hs5_eq hag5 (.step rfl hm6 hs6_eq hag6
          (.step rfl hm7 hs7_eq hag7 (.step rfl hm8 hs8_eq hag8
            (.step rfl hm9 hs9_eq hag9 (.step rfl hm10 hs10_eq hag10
              (.step rfl hm11 hs11_eq hag11 hw_loop)))))))))),
    ?_, hmem_loop, hret, ?_, ?_, ?_⟩
  · rw [ha0_loop, Nat.zero_add]; unfold expectedBool
    by_cases h : 1 < countMatchingNodes refMem a (nodeProposerIndex a.preset refMem a a.node)
        (nodeSlot a.preset refMem a a.node) 0 (blocksCount refMem a) <;> simp [h]
  · rw [List.flatMap_append, hevs11_acc, hacc_loop]; rfl
  · simp only [evs11, List.length_append, List.length_cons, List.length_nil, hlen_loop, expectedSteps]
  · intro ev hev
    rw [List.mem_append] at hev
    rcases hev with h11 | htl
    · simp only [evs11, List.mem_cons, List.not_mem_nil, or_false] at h11
      rcases h11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨hs1_sp, rfl⟩
      · exact ⟨hs2_sp, rfl⟩
      · exact ⟨hs3_sp, rfl⟩
      · exact ⟨hs4_sp, rfl⟩
      · exact ⟨hs5_sp, rfl⟩
      · exact ⟨hs6_sp, rfl⟩
      · exact ⟨hs7_sp, rfl⟩
      · exact ⟨hs8_sp, rfl⟩
      · exact ⟨hs9_sp, rfl⟩
      · exact ⟨hs10_sp, rfl⟩
    · exact hlow_loop ev htl

/-! ## `equal` and `publicTrace` -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent ⟨⟨_hfix, hadm⟩, hvMatch⟩
  have hexec_prop : e.execRun = SailWalk e.canRead := by
    rcases hvMatch with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  obtain ⟨mf, sf, evs, hwalk, hstatus, hf_mem, hret, hacc, hlen, hlow⟩ := eval_fn e m a ent hvMatch hadm
  have hall_w : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false := by
    intro acc hacc_m; rw [hacc] at hacc_m
    exact expectedAccesses_writes_false m a hacc_m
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
          rcases ent with ⟨_hsa, hstore_fit, _hboa, _hbog, hfit_base, hnode_lt_cnt, _⟩
          have hbo_fit := fits_bo hstore_fit
          have hbc_fit := fits_bc hstore_fit
          unfold expectedAccesses at hmem_raw
          rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
            List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmem_raw
          simp only [List.mem_append] at hmem_raw
          have hin_bo : ∀ q ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
              spec.readable m a q := fun q hq => by
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
            obtain ⟨j, hj, rfl⟩ := hq
            refine Or.inl ?_
            have hw := within_of_add hstore_fit (off := STORE_BLOCKS_OFFSET)
              (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; decide) hj
            simpa [addr_add_always, Nat.add_assoc] using hw
          have hin_bc : ∀ q ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_BLOCKS_COUNT), 8⟩,
              spec.readable m a q := fun q hq => by
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
            obtain ⟨j, hj, rfl⟩ := hq
            refine Or.inl ?_
            have hw := within_of_add hstore_fit (off := STORE_BLOCKS_COUNT)
              (by unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; decide) hj
            simpa [addr_add_always, Nat.add_assoc] using hw
          have hin_node_pi : ∀ idx, idx < blocksCount m a →
              ∀ q ∈ DataAccess.addresses ⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX), 8⟩,
              spec.readable m a q := fun idx hidx q hq => by
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
            obtain ⟨j, hj, rfl⟩ := hq
            refine Or.inr ?_
            have hsz : BLOCK_NODE_PROPOSER_INDEX + 8 ≤ blockNodeSize a.preset := by
              unfold BLOCK_NODE_PROPOSER_INDEX; cases a.preset <;> decide
            have hoff : idx * blockNodeSize a.preset + BLOCK_NODE_PROPOSER_INDEX + 8 ≤
                blocksCount m a * blockNodeSize a.preset := by
              have h1 : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : idx * blockNodeSize a.preset + blockNodeSize a.preset =
                  (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
              omega
            have hw := within_of_add hfit_base (off := idx * blockNodeSize a.preset + BLOCK_NODE_PROPOSER_INDEX)
              hoff hj
            have hadd : addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX) + BitVec.ofNat 64 j =
                addr (blocksBase m a + (idx * blockNodeSize a.preset + BLOCK_NODE_PROPOSER_INDEX)) + BitVec.ofNat 64 j := by
              rw [blockNodeAddr, Nat.add_assoc]
            rw [hadd]; exact hw
          have hin_node_sl : ∀ idx, idx < blocksCount m a →
              ∀ q ∈ DataAccess.addresses ⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT), 8⟩,
              spec.readable m a q := fun idx hidx q hq => by
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
            obtain ⟨j, hj, rfl⟩ := hq
            refine Or.inr ?_
            have hsz : BLOCK_NODE_SLOT + 8 ≤ blockNodeSize a.preset := by
              unfold BLOCK_NODE_SLOT; cases a.preset <;> decide
            have hoff : idx * blockNodeSize a.preset + BLOCK_NODE_SLOT + 8 ≤
                blocksCount m a * blockNodeSize a.preset := by
              have h1 : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : idx * blockNodeSize a.preset + blockNodeSize a.preset =
                  (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
              omega
            have hw := within_of_add hfit_base (off := idx * blockNodeSize a.preset + BLOCK_NODE_SLOT)
              hoff hj
            have hadd : addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) + BitVec.ofNat 64 j =
                addr (blocksBase m a + (idx * blockNodeSize a.preset + BLOCK_NODE_SLOT)) + BitVec.ofNat 64 j := by
              rw [blockNodeAddr, Nat.add_assoc]
            rw [hadd]; exact hw
          have hin_loop : ∀ rem idx, idx + rem ≤ blocksCount m a →
              ∀ q ∈ (loopAccesses m a (nodeProposerIndex a.preset m a a.node) (nodeSlot a.preset m a a.node) idx rem).flatMap
                DataAccess.addresses, spec.readable m a q := by
            intro rem
            induction rem with
            | zero => intro idx _ q hq; cases hq
            | succ k ih =>
              intro idx hsum q hq
              rw [loopAccesses, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil] at hq
              simp only [List.mem_append] at hq
              rcases hq with (hq | hq) | hq
              · exact hin_node_pi idx (by omega) q hq
              · split at hq
                · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
                  exact hin_node_sl idx (by omega) q hq
                · cases hq
              · exact ih (idx + 1) (by omega) q hq
          rcases hmem_raw with (hq | hq | hq | hq | hq) | hq
          · exact Or.inl (hin_bo p hq)
          · exact Or.inl (hin_node_pi a.node hnode_lt_cnt p hq)
          · exact Or.inl (hin_node_sl a.node hnode_lt_cnt p hq)
          · exact Or.inl (hin_bc p hq)
          · exact Or.inl (hin_bo p hq)
          · exact Or.inl (hin_loop (blocksCount m a) 0 (Nat.le_of_eq (Nat.zero_add _)) p hq)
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
  · intro f' run' ⟨evs', hw', hproj⟩
    change e.execRun e.sail e.cpu f'.sail f'.cpu evs' at hw'
    rw [hexec_prop] at hw'
    obtain ⟨hm_eq, hs_eq, hevs_eq⟩ := SailWalk.unique hwalk hw'
    subst hm_eq hs_eq hevs_eq
    rw [hproj]
    exact ⟨hguar, hret⟩


private theorem readable_congr_params {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    blocksPartOffset m₁ a = blocksPartOffset m₂ a ∧
    blocksCount m₁ a = blocksCount m₂ a := by
  have hfit : Fits a.store STORE_FIXED := hent1.2.1
  constructor
  · apply u64At_congr rfl; intro j hj
    apply hagree; refine Or.inl ?_
    have hw := within_of_add hfit (off := STORE_BLOCKS_OFFSET)
      (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; decide) hj
    simpa [addr_add_always, Nat.add_assoc] using hw
  · apply u64At_congr rfl; intro j hj
    apply hagree; refine Or.inl ?_
    have hw := within_of_add hfit (off := STORE_BLOCKS_COUNT)
      (by unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; decide) hj
    simpa [addr_add_always, Nat.add_assoc] using hw

private theorem nodeFields_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hbo : blocksPartOffset m₁ a = blocksPartOffset m₂ a)
    {idx : Nat} (hidx : idx < blocksCount m₁ a) :
    blockNodeAddr a.preset m₁ a idx = blockNodeAddr a.preset m₂ a idx ∧
    nodeProposerIndex a.preset m₁ a idx = nodeProposerIndex a.preset m₂ a idx ∧
    nodeSlot a.preset m₁ a idx = nodeSlot a.preset m₂ a idx := by
  have hfit_base : Fits (blocksBase m₁ a) (blocksCount m₁ a * blockNodeSize a.preset) :=
    hent1.2.2.2.2.1
  have hstride_le : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m₁ a * blockNodeSize a.preset :=
    Nat.mul_le_mul_right _ (by omega)
  have haddr : blockNodeAddr a.preset m₁ a idx = blockNodeAddr a.preset m₂ a idx := by
    simp [blockNodeAddr, blocksBase, hbo]
  refine ⟨haddr, ?_, ?_⟩
  · apply u64At_congr (by rw [haddr])
    intro j hj
    rw [← haddr]
    apply hagree; refine Or.inr ?_
    have hsz : BLOCK_NODE_PROPOSER_INDEX + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_PROPOSER_INDEX; cases a.preset <;> decide
    have hoff : idx * blockNodeSize a.preset + BLOCK_NODE_PROPOSER_INDEX + 8 ≤
        blocksCount m₁ a * blockNodeSize a.preset := by
      calc idx * blockNodeSize a.preset + BLOCK_NODE_PROPOSER_INDEX + 8
          ≤ idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
        _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
        _ ≤ blocksCount m₁ a * blockNodeSize a.preset := hstride_le
    have hw := within_of_add hfit_base (off := idx * blockNodeSize a.preset + BLOCK_NODE_PROPOSER_INDEX)
      hoff hj
    have hadd : addr (blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_PROPOSER_INDEX + j) =
        addr (blocksBase m₁ a + (idx * blockNodeSize a.preset + BLOCK_NODE_PROPOSER_INDEX)) + BitVec.ofNat 64 j := by
      rw [addr_add_always, blockNodeAddr]; simp only [Nat.add_assoc]
    rw [hadd]; exact hw
  · apply u64At_congr (by rw [haddr])
    intro j hj
    rw [← haddr]
    apply hagree; refine Or.inr ?_
    have hsz : BLOCK_NODE_SLOT + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_SLOT; cases a.preset <;> decide
    have hoff : idx * blockNodeSize a.preset + BLOCK_NODE_SLOT + 8 ≤
        blocksCount m₁ a * blockNodeSize a.preset := by
      calc idx * blockNodeSize a.preset + BLOCK_NODE_SLOT + 8
          ≤ idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
        _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
        _ ≤ blocksCount m₁ a * blockNodeSize a.preset := hstride_le
    have hw := within_of_add hfit_base (off := idx * blockNodeSize a.preset + BLOCK_NODE_SLOT)
      hoff hj
    have hadd : addr (blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_SLOT + j) =
        addr (blocksBase m₁ a + (idx * blockNodeSize a.preset + BLOCK_NODE_SLOT)) + BitVec.ofNat 64 j := by
      rw [addr_add_always, blockNodeAddr]; simp only [Nat.add_assoc]
    rw [hadd]; exact hw

private theorem loop_congr (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hent1 : spec.entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hbo : blocksPartOffset m₁ a = blocksPartOffset m₂ a)
    (tp ts : Nat) :
    ∀ rem idx, idx + rem ≤ blocksCount m₁ a →
      loopAccesses m₁ a tp ts idx rem = loopAccesses m₂ a tp ts idx rem ∧
      loopSteps m₁ a tp ts idx rem = loopSteps m₂ a tp ts idx rem
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, idx, hsum => by
    obtain ⟨haddr, hpi, hsl⟩ := nodeFields_congr hent1 hagree hbo (by omega : idx < blocksCount m₁ a)
    have ih := loop_congr m₁ m₂ a hent1 hagree hbo tp ts k (idx + 1) (by omega)
    constructor
    · unfold loopAccesses; rw [haddr, hpi, ih.1]
    · unfold loopSteps; rw [hpi, hsl, ih.2]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨_, hadm1⟩, hvar1⟩ ⟨⟨_, hadm2⟩, hvar2⟩
    hsame hpub hex1 hex2
  change Env at e₁ e₂
  obtain ⟨hbase_eq, htb_eq, _, hsb_eq, _, _, hsp_eq, _⟩ := hsame
  have hfilt_eq : pubFilter e₁ = pubFilter e₂ := by
    funext p
    have hsp_eq' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hsp_eq
    have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
      decide_eq_decide.mpr (by simp [stack, hsp_eq', hsb_eq])
    have himg : decide (image e₁ p) = decide (image e₂ p) :=
      decide_eq_decide.mpr (by simp [image, hbase_eq, htb_eq])
    rw [pubFilter, pubFilter, hstk, himg]
  have hcan1 : e₁.execRun = SailWalk e₁.canRead := by
    rcases hvar1 with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  have hcan2 : e₂.execRun = SailWalk e₂.canRead := by
    rcases hvar2 with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  rcases hex1 with ⟨evs₁, hsw₁, hr₁⟩
  rcases hex2 with ⟨evs₂, hsw₂, hr₂⟩
  change e₁.execRun e₁.sail e₁.cpu f₁.sail f₁.cpu evs₁ at hsw₁
  change e₂.execRun e₂.sail e₂.cpu f₂.sail f₂.cpu evs₂ at hsw₂
  rw [hcan1] at hsw₁
  rw [hcan2] at hsw₂
  obtain ⟨mf1, sf1, evs1', hsw1', _, _, _, hacc1, hlen1, hlow1⟩ := eval_fn e₁ m₁ a hent1 hvar1 hadm1
  obtain ⟨mf2, sf2, evs2', hsw2', _, _, _, hacc2, hlen2, hlow2⟩ := eval_fn e₂ m₂ a hent2 hvar2 hadm2
  have hcu1 := SailWalk.unique hsw₁ hsw1'
  have hcu2 := SailWalk.unique hsw₂ hsw2'
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hpub p hp id
  obtain ⟨hbo, hbc⟩ := readable_congr_params hent1 hagree
  obtain ⟨hnode_addr, hnode_pi, hnode_sl⟩ := nodeFields_congr hent1 hagree hbo hent1.2.2.2.2.2.1
  obtain ⟨hla, hls⟩ := loop_congr m₁ m₂ a hent1 hagree hbo
    (nodeProposerIndex a.preset m₁ a a.node) (nodeSlot a.preset m₁ a a.node)
    (blocksCount m₁ a) 0 (Nat.le_of_eq (Nat.zero_add _))
  have hall1 : ∀ acc ∈ evs₁.flatMap Event.accesses, acc.write = false := by
    intro acc ha; rw [hcu1.2.2, hacc1] at ha; exact expectedAccesses_writes_false m₁ a ha
  have hall2 : ∀ acc ∈ evs₂.flatMap Event.accesses, acc.write = false := by
    intro acc ha; rw [hcu2.2.2, hacc2] at ha; exact expectedAccesses_writes_false m₂ a ha
  have hc1 : calls e₁ evs₁ = [] := by
    rw [hcu1.2.2]; exact calls_eq_nil_of_all e₁ evs1' (fun ev hev => (hlow1 ev hev).2)
  have hc2 : calls e₂ evs₂ = [] := by
    rw [hcu2.2.2]; exact calls_eq_nil_of_all e₂ evs2' (fun ev hev => (hlow2 ev hev).2)
  rw [hr₁, hr₂]
  dsimp only [project]
  refine ⟨?_, ?_, hc1.trans hc2.symm, rfl, ?_⟩
  · rw [dataBytes_false_of_all e₁ evs₁ hall1, dataBytes_false_of_all e₂ evs₂ hall2,
      hcu1.2.2, hcu2.2.2, hacc1, hacc2, hfilt_eq]
    unfold expectedAccesses
    rw [hla, hnode_addr, hnode_pi, hnode_sl, ← hbc]
  · rw [dataBytes_true_nil_of_all e₁ evs₁ hall1, dataBytes_true_nil_of_all e₂ evs₂ hall2]
  · rw [hcu1.2.2, hcu2.2.2, hlen1, hlen2]
    unfold expectedSteps
    rw [hls, hnode_pi, hnode_sl, ← hbc]

/-! ## Non-Vacuity Witness -/

private abbrev nvBase : Addr := 0x80001000#64
private abbrev nvStore : Nat := 0x80002000
private abbrev nvSp : Addr := 0x80010000#64
private abbrev nvRa : Addr := 0x80004000#64
private abbrev nvArgs : Args := ⟨.mainnet, nvStore, 0⟩

private def nvMem0 : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001046 then
    linkedByte .mainnet (p.toNat - 0x80001000)
  else 0#8

private def nvMem1 : Lantern.Reference.Memory :=
  store64Mem nvMem0 (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED)

private def nvMem2 : Lantern.Reference.Memory :=
  store64Mem nvMem1 (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64

private def nvMem3 : Lantern.Reference.Memory :=
  store64Mem nvMem2 (addr (nvStore + STORE_FIXED + BLOCK_NODE_ROOT)) 1#64

private def nvMem4 : Lantern.Reference.Memory :=
  store64Mem nvMem3 (addr (nvStore + STORE_FIXED + BLOCK_NODE_SLOT)) 7#64

private def nvMem : Lantern.Reference.Memory :=
  store64Mem nvMem4 (addr (nvStore + STORE_FIXED + BLOCK_NODE_PROPOSER_INDEX)) 42#64

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    (0x80001000 ≤ q && q < 0x80001048) ||
    (0x80002000 ≤ q && q < 0x80002000 + STORE_FIXED + blockNodeSize .mainnet)

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 10#5 then addr nvArgs.store
      else if r = 11#5 then addr nvArgs.node
      else if r = 2#5 then nvSp
      else if r = 1#5 then nvRa
      else 0#64
    mem := nvMem }

private theorem pairwise_range_map (base len : Nat) :
    ((List.range len).map (base + ·)).Pairwise (fun x y => (x == y) = false) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} hab => by simp; omega) List.pairwise_lt_range

private def nvAddrs : List Nat :=
  (List.range 72).map (0x80001000 + ·) ++
  (List.range (STORE_FIXED + blockNodeSize .mainnet)).map (0x80002000 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine := scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

private theorem nvBo : blocksPartOffset nvMem nvArgs = STORE_FIXED := by
  have hu : ∀ j < 8,
      nvMem (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
      nvMem1 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
    intro j hj
    have hsum : nvStore + STORE_BLOCKS_OFFSET + j < 2 ^ 64 := by
      unfold STORE_BLOCKS_OFFSET nvStore; omega
    have h5 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PROPOSER_INDEX) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PROPOSER_INDEX STORE_BLOCKS_OFFSET nvStore; omega
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_SLOT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_SLOT STORE_BLOCKS_OFFSET nvStore; omega
    have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_ROOT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT STORE_BLOCKS_OFFSET nvStore; omega
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_BLOCKS_COUNT STORE_BLOCKS_OFFSET nvStore; omega
    unfold nvMem nvMem4 nvMem3 nvMem2
    rw [store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PROPOSER_INDEX nvStore; decide) _ h5,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_SLOT nvStore; decide) _ h4,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT nvStore; decide) _ h3,
        store64Mem_outside _ _ _ (by unfold Fits STORE_BLOCKS_COUNT nvStore; decide) _ h2]
  have heq : u64At nvMem (nvStore + STORE_BLOCKS_OFFSET) = u64At nvMem1 (nvStore + STORE_BLOCKS_OFFSET) :=
    u64At_congr rfl hu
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
    have h5 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PROPOSER_INDEX) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PROPOSER_INDEX STORE_BLOCKS_COUNT nvStore; omega
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_SLOT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_SLOT STORE_BLOCKS_COUNT nvStore; omega
    have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_ROOT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT STORE_BLOCKS_COUNT nvStore; omega
    unfold nvMem nvMem4 nvMem3
    rw [store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PROPOSER_INDEX nvStore; decide) _ h5,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_SLOT nvStore; decide) _ h4,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT nvStore; decide) _ h3]
  have heq : u64At nvMem (nvStore + STORE_BLOCKS_COUNT) = u64At nvMem2 (nvStore + STORE_BLOCKS_COUNT) :=
    u64At_congr rfl hu
  unfold blocksCount nvArgs
  change u64At nvMem (nvStore + STORE_BLOCKS_COUNT) = 1
  rw [heq]
  unfold nvMem2
  rw [u64At_store64Mem nvMem1 (nvStore + STORE_BLOCKS_COUNT) 1#64
    (by unfold Fits STORE_BLOCKS_COUNT nvStore; decide)]
  rfl

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by
    dsimp only [nvAddrs]
    rw [List.pairwise_append]
    refine ⟨pairwise_range_map 0x80001000 72,
      pairwise_range_map 0x80002000 (STORE_FIXED + blockNodeSize .mainnet), fun x hx y hy => ?_⟩
    simp only [List.mem_map, List.mem_range] at hx hy
    rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
    simp; omega
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001048) ∨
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
      textBytes := 70
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase 72 ∧ nvBase.toNat % 4 = 0 ∧
        (∀ i < 70, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte .mainnet i) ∧
        nvCanRead (nvBase + 70#64) 1 = true ∧ nvCanRead (nvBase + 71#64) 1 = true
      imageRead := ∀ q, Within nvBase.toNat 70 q → nvCanRead q 1 = true
      canRead := nvCanRead
      canWrite := fun _ _ => false
      execRun := SailWalk nvCanRead }
  have hplaced : e.placed := by
    refine ⟨by decide, by decide, ?_, by decide, by decide⟩
    intro i hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      change (0x80001000#64 + BitVec.ofNat 64 i).toNat = 0x80001000 + i
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have h5 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PROPOSER_INDEX) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PROPOSER_INDEX nvStore; omega
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_SLOT) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_SLOT nvStore; omega
    have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_ROOT) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT nvStore; omega
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_BLOCKS_COUNT nvStore; omega
    have h1 : ¬Within (nvStore + STORE_BLOCKS_OFFSET) 8 (nvBase + BitVec.ofNat 64 i) := by
      unfold Within; rw [hnat]; unfold STORE_BLOCKS_OFFSET nvStore; omega
    change nvMem (nvBase + BitVec.ofNat 64 i) = linkedByte .mainnet i
    unfold nvMem nvMem4 nvMem3 nvMem2 nvMem1
    rw [store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PROPOSER_INDEX nvStore; decide) _ h5,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_SLOT nvStore; decide) _ h4,
        store64Mem_outside _ _ _ (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT nvStore; decide) _ h3,
        store64Mem_outside _ _ _ (by unfold Fits STORE_BLOCKS_COUNT nvStore; decide) _ h2,
        store64Mem_outside _ _ _ (by unfold Fits STORE_BLOCKS_OFFSET nvStore; decide) _ h1]
    have hin1 : 0x80001000 ≤ 0x80001000 + i := by omega
    have hin2 : 0x80001000 + i < 0x80001046 := by omega
    simp only [nvMem0, hnat, hin1, hin2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hv : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by simp [variants]
  have hImg : HasImage e .mainnet :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001048) ∨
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
      ?_, ?_, ?_, ?_, ?_⟩
    · change blocksPartOffset nvMem nvArgs % 8 = 0
      rw [hbo']; unfold STORE_FIXED CONFIG_SIZE; decide
    · change STORE_FIXED ≤ blocksPartOffset nvMem nvArgs
      rw [hbo']; exact Nat.le_refl _
    · change Fits (nvArgs.store + blocksPartOffset nvMem nvArgs) (blocksCount nvMem nvArgs * blockNodeSize .mainnet)
      rw [hbo', hbc']
      unfold Fits STORE_FIXED CONFIG_SIZE nvArgs nvStore; dsimp [blockNodeSize]; decide
    · change nvArgs.node < blocksCount nvMem nvArgs
      rw [hbc']; unfold nvArgs; decide
    · intro i j hi hj hne
      have hi' : i < blocksCount nvMem nvArgs := hi
      have hj' : j < blocksCount nvMem nvArgs := hj
      rw [hbc'] at hi' hj'; omega
  refine ⟨e, nvMem, nvArgs, hent, ⟨⟨_, hv, hImg⟩, ?_⟩, hvm⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase] at hp
        have hp1 : 0x80001000 ≤ p.toNat := by
          rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
        have hp2 : p.toNat < 0x80001048 := by
          rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
        simp [nvCanRead, Nat.mod_eq_of_lt p.isLt, hp1, hp2]
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 =>
          have hlen : (argsList nvArgs).length = 2 := rfl
          rw [hlen] at hi; omega
      argFit := fun x hx => by
        have hx' : x = 0x80002000 ∨ x = 0 := by
          change x ∈ [0x80002000, 0] at hx
          simpa using hx
        rcases hx' with rfl | rfl <;> decide
      spAligned := by simp [e, nvCpu, CPU.reg, nvSp]
      stackBound := rfl
      stackRAM := by dsimp only [spec, IsProposerEquivocation.spec, stackBytes]; simp [e, nvCpu, CPU.reg, nvSp]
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
        change nvCanRead p 1 = true
        simp [nvCanRead, Nat.mod_eq_of_lt p.isLt, hp1, hp2]
      writePerm := fun _ hp => False.elim hp }

end Lantern.RISCV64.lantern_is_proposer_equivocation
end
