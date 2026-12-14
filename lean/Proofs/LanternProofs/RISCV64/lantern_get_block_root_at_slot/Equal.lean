import LanternReference.GetBlockRootAtSlot
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_block_root_at_slotImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RV64GC / LP64D formal equivalence, public-trace non-interference, and non-vacuity proofs
for `lantern_get_block_root_at_slot` (`<fork>.o`, phase0..gloas × 2 presets)
over the pinned `LeanRV64D` Sail model, reusing `LanternProofs.RISCV64.Helpers` and
`LanternProofs.RISCV64.SailDataHelpers` and covering all 7 `ARCHITECTURE.md` §8 guarantee groups.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_get_block_root_at_slot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_block_root_at_slot
open Lantern.Reference
open Lantern.Reference.GetBlockRootAtSlot
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetBlockRootAtSlot.spec

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  match a.preset with
  | .mainnet => 22
  | .minimal => 21

/-! ## Linked Built-Code Image (`bytes0`/`bytes1` + `R_RISCV_BRANCH` relocations) & Concrete Decodes -/

private def linkedBytes : Preset → ByteArray
  | .mainnet =>
    if relocations0 == [
      ⟨0x4, ".local+0x44", "R_RISCV_BRANCH"⟩,
      ⟨0xe, ".local+0x44", "R_RISCV_BRANCH"⟩
    ] then
      let b1 := bytes0.data.set! 7 (0x04 : UInt8)
      let b2 := b1.set! 15 (0xeb : UInt8)
      let b3 := b2.set! 17 (0x03 : UInt8)
      ByteArray.mk b3
    else
      bytes0
  | .minimal =>
    if relocations1 == [
      ⟨0x4, ".local+0x46", "R_RISCV_BRANCH"⟩,
      ⟨0x10, ".local+0x46", "R_RISCV_BRANCH"⟩
    ] then
      let b1 := bytes1.data.set! 5 (0x71 : UInt8)
      let b2 := b1.set! 7 (0x04 : UInt8)
      let b3 := b2.set! 17 (0xeb : UInt8)
      let b4 := b3.set! 19 (0x03 : UInt8)
      ByteArray.mk b4
    else
      bytes1

def presetTextBytes : Preset → Nat
  | .mainnet => 72
  | .minimal => 74

/-- Fetch-aligned text span for Sail's 4-byte `Ext_Ziccif` fetch at `0x46`/`0x48` (`minimal` ends at 74). -/
def fetchTextBytes (_ : Preset) : Nat := 76

def tailOff : Preset → Nat
  | .mainnet => 32
  | .minimal => 34

def errOff (p : Preset) : Nat := tailOff p + 36

def rawByte (p : Preset) (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (linkedBytes p)[i]!.toNat

private abbrev rawHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (rawByte p (off + 1)).append (rawByte p off)

private abbrev rawWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((rawByte p (off + 3)).append (rawByte p (off + 2))).append
    (rawByte p (off + 1))).append (rawByte p off)

private theorem reloc_and_sizes :
    (linkedBytes .mainnet).size = 72 ∧ (linkedBytes .minimal).size = 74 := by
  exact ⟨by decide, by decide⟩

private theorem th_00 (p : Preset) : rawHalf p 0 = 0x6198#16 := by cases p <;> decide
private theorem th_02 (p : Preset) : rawHalf p 2 = 0x791c#16 := by cases p <;> decide
private theorem mw_04 : rawWord .mainnet 4 = 0x04f77063#32 := by decide
private theorem nw_04 : rawWord .minimal 4 = 0x04f77163#32 := by decide
private theorem tw_08_sub (p : Preset) : rawWord p 8 = 0x40e78833#32 := by cases p <;> decide

private theorem mh_0c : rawHalf .mainnet 0x0c = 0x6689#16 := by decide
private theorem mw_0e : rawWord .mainnet 0x0e = 0x0306eb63#32 := by decide
private theorem mh_12 : rawHalf .mainnet 0x12 = 0x6689#16 := by decide
private theorem mh_14 : rawHalf .mainnet 0x14 = 0x16fd#16 := by decide
private theorem mh_16 : rawHalf .mainnet 0x16 = 0x8f75#16 := by decide
private theorem mw_18 : rawWord .mainnet 0x18 = 0x0b850793#32 := by decide
private theorem mh_1c : rawHalf .mainnet 0x1c = 0x0716#16 := by decide
private theorem mh_1e : rawHalf .mainnet 0x1e = 0x97ba#16 := by decide

private theorem nw_0c : rawWord .minimal 0x0c = 0x04000693#32 := by decide
private theorem nw_10 : rawWord .minimal 0x10 = 0x0306eb63#32 := by decide
private theorem nw_14 : rawWord .minimal 0x14 = 0x03f00693#32 := by decide
private theorem nh_18 : rawHalf .minimal 0x18 = 0x8f75#16 := by decide
private theorem nw_1a : rawWord .minimal 0x1a = 0x0b850793#32 := by decide
private theorem nh_1e : rawHalf .minimal 0x1e = 0x0716#16 := by decide
private theorem nh_20 : rawHalf .minimal 0x20 = 0x97ba#16 := by decide

private theorem tw_00 (p : Preset) : rawWord p (tailOff p + 0)  = 0x0007b803#32 := by cases p <;> decide
private theorem tw_04 (p : Preset) : rawWord p (tailOff p + 4)  = 0x0087b883#32 := by cases p <;> decide
private theorem tw_08 (p : Preset) : rawWord p (tailOff p + 8)  = 0x01063023#32 := by cases p <;> decide
private theorem tw_0c (p : Preset) : rawWord p (tailOff p + 12) = 0x01163423#32 := by cases p <;> decide
private theorem tw_10 (p : Preset) : rawWord p (tailOff p + 16) = 0x0107b803#32 := by cases p <;> decide
private theorem tw_14 (p : Preset) : rawWord p (tailOff p + 20) = 0x0187b883#32 := by cases p <;> decide
private theorem tw_18 (p : Preset) : rawWord p (tailOff p + 24) = 0x01063823#32 := by cases p <;> decide
private theorem tw_1c (p : Preset) : rawWord p (tailOff p + 28) = 0x01163c23#32 := by cases p <;> decide
private theorem th_20 (p : Preset) : rawHalf p (tailOff p + 32) = 0x4501#16 := by cases p <;> decide
private theorem th_22 (p : Preset) : rawHalf p (tailOff p + 34) = 0x8082#16 := by cases p <;> decide
private theorem th_err0 (p : Preset) : rawHalf p (errOff p)     = 0x4509#16 := by cases p <;> decide
private theorem th_err2 (p : Preset) : rawHalf p (errOff p + 2) = 0x8082#16 := by cases p <;> decide

private abbrev iCldSlot   : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3))
private abbrev iCldSSlot  : instruction := .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 7#3))
private abbrev imBgeu     : instruction := .Make_instruction_B (.BTYPE (64#13, .Regidx 15#5, .Regidx 14#5, .BGEU))
private abbrev inBgeu     : instruction := .Make_instruction_B (.BTYPE (66#13, .Regidx 15#5, .Regidx 14#5, .BGEU))
private abbrev iSub       : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 15#5, .Regidx 16#5, .SUB))
private abbrev imClui2    : instruction := .Make_instruction_C (.C_LUI (2#6, .Regidx 13#5))
private abbrev inAddi40   : instruction := .Make_instruction_I (.ITYPE (0x040#12, .Regidx 0#5, .Regidx 13#5, .ADDI))
private abbrev iBltu      : instruction := .Make_instruction_B (.BTYPE (54#13, .Regidx 16#5, .Regidx 13#5, .BLTU))
private abbrev imCaddiM1  : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 13#5))
private abbrev inAddi3f   : instruction := .Make_instruction_I (.ITYPE (0x03f#12, .Regidx 0#5, .Regidx 13#5, .ADDI))
private abbrev iCand      : instruction := .Make_instruction_C (.C_AND (.Cregidx 6#3, .Cregidx 5#3))
private abbrev iAddiB8    : instruction := .Make_instruction_I (.ITYPE (0x0b8#12, .Regidx 10#5, .Regidx 15#5, .ADDI))
private abbrev iCslli5    : instruction := .Make_instruction_C (.C_SLLI (5#6, .Regidx 14#5))
private abbrev iCaddSrc   : instruction := .Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 14#5))

private abbrev it0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 16#5, false, 8))
private abbrev it1 : instruction := .Make_instruction_L (.LOAD (8#12, .Regidx 15#5, .Regidx 17#5, false, 8))
private abbrev it2 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8))
private abbrev it3 : instruction := .Make_instruction_S (.STORE (8#12, .Regidx 17#5, .Regidx 12#5, 8))
private abbrev it4 : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 15#5, .Regidx 16#5, false, 8))
private abbrev it5 : instruction := .Make_instruction_L (.LOAD (24#12, .Regidx 15#5, .Regidx 17#5, false, 8))
private abbrev it6 : instruction := .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 12#5, 8))
private abbrev it7 : instruction := .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 12#5, 8))
private abbrev it8 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev it9 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev iErrLi : instruction := .Make_instruction_C (.C_LI (2#6, .Regidx 10#5))

private theorem dec_CldSlot (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x6198#16).run m = .ok iCldSlot m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_CldSSlot (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x791c#16).run m = .ok iCldSSlot m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_imBgeu (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x04f77063#32).run m = .ok imBgeu m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_inBgeu (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x04f77163#32).run m = .ok inBgeu m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iSub (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x40e78833#32).run m = .ok iSub m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_imClui2 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x6689#16).run m = .ok imClui2 m := by
  have hne : (regidx.Regidx 13#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_inAddi40 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x04000693#32).run m = .ok inAddi40 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iBltu (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0306eb63#32).run m = .ok iBltu m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_imCaddiM1 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x16fd#16).run m = .ok imCaddiM1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_inAddi3f (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x03f00693#32).run m = .ok inAddi3f m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_iCand (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8f75#16).run m = .ok iCand m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iAddiB8 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0b850793#32).run m = .ok iAddiB8 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_iCslli5 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x0716#16).run m = .ok iCslli5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iCaddSrc (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x97ba#16).run m = .ok iCaddSrc m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it0 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0007b803#32).run m = .ok it0 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it1 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0087b883#32).run m = .ok it1 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it2 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01063023#32).run m = .ok it2 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it3 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01163423#32).run m = .ok it3 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it4 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0107b803#32).run m = .ok it4 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it5 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0187b883#32).run m = .ok it5 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it6 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01063823#32).run m = .ok it6 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it7 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01163c23#32).run m = .ok it7 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_it8 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4501#16).run m = .ok it8 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_it9 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8082#16).run m = .ok it9 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_iErrLi (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4509#16).run m = .ok iErrLi m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

/-! ## Symbolic Transitions & `GenericSailWalk` -/

def CodePlaced (p : Preset) (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base (fetchTextBytes p) ∧ base.toNat % 4 = 0 ∧
  ∀ i < presetTextBytes p, mem (base + BitVec.ofNat 64 i) = rawByte p i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 7#3)) =>
      [⟨false, s.reg 10#5 + 48#64, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 15#5, 8⟩]
  | .Make_instruction_L (.LOAD (8#12, .Regidx 15#5, .Regidx 17#5, false, 8)) =>
      [⟨false, s.reg 15#5 + 8#64, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8)) =>
      [⟨true, s.reg 12#5, 8⟩]
  | .Make_instruction_S (.STORE (8#12, .Regidx 17#5, .Regidx 12#5, 8)) =>
      [⟨true, s.reg 12#5 + 8#64, 8⟩]
  | .Make_instruction_L (.LOAD (16#12, .Regidx 15#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 15#5 + 16#64, 8⟩]
  | .Make_instruction_L (.LOAD (24#12, .Regidx 15#5, .Regidx 17#5, false, 8)) =>
      [⟨false, s.reg 15#5 + 24#64, 8⟩]
  | .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 12#5, 8)) =>
      [⟨true, s.reg 12#5 + 16#64, 8⟩]
  | .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 12#5, 8)) =>
      [⟨true, s.reg 12#5 + 24#64, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 10#5 + 48#64))
  | .Make_instruction_B (.BTYPE (64#13, .Regidx 15#5, .Regidx 14#5, .BGEU)) =>
      if (s.reg 15#5).toNat ≤ (s.reg 14#5).toNat then { s with pc := s.pc + 64#64 } else cpuAdvance s 4
  | .Make_instruction_B (.BTYPE (66#13, .Regidx 15#5, .Regidx 14#5, .BGEU)) =>
      if (s.reg 15#5).toNat ≤ (s.reg 14#5).toNat then { s with pc := s.pc + 66#64 } else cpuAdvance s 4
  | .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 15#5, .Regidx 16#5, .SUB)) =>
      cpuPut (cpuAdvance s 4) 16#5 (s.reg 15#5 - s.reg 14#5)
  | .Make_instruction_C (.C_LUI (2#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 0x2000#64
  | .Make_instruction_I (.ITYPE (0x040#12, .Regidx 0#5, .Regidx 13#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 13#5 (s.reg 0#5 + 0x40#64)
  | .Make_instruction_B (.BTYPE (54#13, .Regidx 16#5, .Regidx 13#5, .BLTU)) =>
      if (s.reg 13#5).toNat < (s.reg 16#5).toNat then { s with pc := s.pc + 54#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + 0xffffffffffffffff#64)
  | .Make_instruction_I (.ITYPE (0x03f#12, .Regidx 0#5, .Regidx 13#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 13#5 (s.reg 0#5 + 0x3f#64)
  | .Make_instruction_C (.C_AND (.Cregidx 6#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 &&& s.reg 13#5)
  | .Make_instruction_I (.ITYPE (0x0b8#12, .Regidx 10#5, .Regidx 15#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 15#5 (s.reg 10#5 + 0xb8#64)
  | .Make_instruction_C (.C_SLLI (5#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 <<< 5)
  | .Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 14#5)
  | .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 15#5))
  | .Make_instruction_L (.LOAD (8#12, .Regidx 15#5, .Regidx 17#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 15#5 + 8#64))
  | .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 16#5) }
  | .Make_instruction_S (.STORE (8#12, .Regidx 17#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 8#64) (s.reg 17#5) }
  | .Make_instruction_L (.LOAD (16#12, .Regidx 15#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 15#5 + 16#64))
  | .Make_instruction_L (.LOAD (24#12, .Regidx 15#5, .Regidx 17#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 15#5 + 24#64))
  | .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 16#64) (s.reg 16#5) }
  | .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 24#64) (s.reg 17#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_LI (2#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 2#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_iCldSlot (s : CPU) : cpuStep s iCldSlot = cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_iCldSSlot (s : CPU) : cpuStep s iCldSSlot = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 10#5 + 48#64)) := rfl
private theorem cpuStep_imBgeu (s : CPU) : cpuStep s imBgeu = if (s.reg 15#5).toNat ≤ (s.reg 14#5).toNat then { s with pc := s.pc + 64#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_inBgeu (s : CPU) : cpuStep s inBgeu = if (s.reg 15#5).toNat ≤ (s.reg 14#5).toNat then { s with pc := s.pc + 66#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_iSub (s : CPU) : cpuStep s iSub = cpuPut (cpuAdvance s 4) 16#5 (s.reg 15#5 - s.reg 14#5) := rfl
private theorem cpuStep_imClui2 (s : CPU) : cpuStep s imClui2 = cpuPut (cpuAdvance s 2) 13#5 0x2000#64 := rfl
private theorem cpuStep_inAddi40 (s : CPU) : cpuStep s inAddi40 = cpuPut (cpuAdvance s 4) 13#5 (s.reg 0#5 + 0x40#64) := rfl
private theorem cpuStep_iBltu (s : CPU) : cpuStep s iBltu = if (s.reg 13#5).toNat < (s.reg 16#5).toNat then { s with pc := s.pc + 54#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_imCaddiM1 (s : CPU) : cpuStep s imCaddiM1 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + 0xffffffffffffffff#64) := rfl
private theorem cpuStep_inAddi3f (s : CPU) : cpuStep s inAddi3f = cpuPut (cpuAdvance s 4) 13#5 (s.reg 0#5 + 0x3f#64) := rfl
private theorem cpuStep_iCand (s : CPU) : cpuStep s iCand = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 &&& s.reg 13#5) := rfl
private theorem cpuStep_iAddiB8 (s : CPU) : cpuStep s iAddiB8 = cpuPut (cpuAdvance s 4) 15#5 (s.reg 10#5 + 0xb8#64) := rfl
private theorem cpuStep_iCslli5 (s : CPU) : cpuStep s iCslli5 = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 <<< 5) := rfl
private theorem cpuStep_iCaddSrc (s : CPU) : cpuStep s iCaddSrc = cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 14#5) := rfl
private theorem cpuStep_it0 (s : CPU) : cpuStep s it0 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 15#5)) := rfl
private theorem cpuStep_it1 (s : CPU) : cpuStep s it1 = cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 15#5 + 8#64)) := rfl
private theorem cpuStep_it2 (s : CPU) : cpuStep s it2 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 16#5) } := rfl
private theorem cpuStep_it3 (s : CPU) : cpuStep s it3 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 8#64) (s.reg 17#5) } := rfl
private theorem cpuStep_it4 (s : CPU) : cpuStep s it4 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 15#5 + 16#64)) := rfl
private theorem cpuStep_it5 (s : CPU) : cpuStep s it5 = cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 15#5 + 24#64)) := rfl
private theorem cpuStep_it6 (s : CPU) : cpuStep s it6 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 16#64) (s.reg 16#5) } := rfl
private theorem cpuStep_it7 (s : CPU) : cpuStep s it7 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 24#64) (s.reg 17#5) } := rfl
private theorem cpuStep_it8 (s : CPU) : cpuStep s it8 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_it9 (s : CPU) : cpuStep s it9 = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl
private theorem cpuStep_iErrLi (s : CPU) : cpuStep s iErrLi = cpuPut (cpuAdvance s 2) 10#5 2#64 := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) (p : Preset) : Prop :=
  e.textBytes = presetTextBytes p ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.placed = CodePlaced p e.base e.cpu.mem ∧
  e.imageRead = (∀ q, Within e.base.toNat (fetchTextBytes p) q → e.canRead q 1 = true) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList (fun _ => False)
  { base with
    admissible := fun e m a =>
      HasImage e a.preset ∧
      Admissible (argsList a) (spec.stackBound .riscv64 m a)
        (spec.readable m a) (spec.writable m a) e m }

/-! ## Arithmetic & Memory Lemmas -/

private theorem block_bounds (p : Preset) :
    beaconStateBlockRootsOffset + 32 * slotsPerHistoricalRoot p ≤ beaconStateMinBytes p ∧
    beaconStateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem mask_mod_eq (x : Nat) (p : Preset) (_hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x &&& (match p with | .mainnet => 0x1fff#64 | .minimal => 0x3f#64)) =
      BitVec.ofNat 64 (x % slotsPerHistoricalRoot p) := by
  have hk : ∀ (k : Nat), k ≤ 64 →
      BitVec.ofNat 64 x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x % 2 ^ k) := by
    intro k _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      Nat.testBit_mod_two_pow]
    by_cases hik : i < k
    · have htb : (2 ^ k - 1).testBit i = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hik
      simp [hik, htb]
    · have htb : (2 ^ k - 1).testBit i = false := by
        rw [Nat.testBit_two_pow_sub_one]; simp [hik]
      simp [hik, htb]
  cases p
  · exact hk 13 (by decide)
  · exact hk 6 (by decide)

private theorem read64Mem_extractLsb_byte (m : Lantern.Reference.Memory) (s : Nat) (hs : Fits s 8)
    (j : Nat) (hj : j < 8) :
    (read64Mem m (addr s)).extractLsb' (8 * j) 8 = m (addr (s + j)) := by
  have ha : ∀ k < 8, addr s + BitVec.ofNat 64 k = addr (s + k) := fun k hk =>
    addr_add_nat s k (by unfold Fits at hs; omega)
  simp only [read64Mem, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
  simp only [BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem ramWindow_8_of_pointwise {canRead : Addr → Nat → Bool}
    (hram : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (a : Nat) (hfit : Fits a 8)
    (hall : ∀ j < 8, canRead (addr a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr a) 8 := by
  have h0 := hram _ (hall 0 (by omega))
  have h7 := hram _ (hall 7 (by omega))
  rw [BitVec.add_zero] at h0
  have ha7 : (addr a + BitVec.ofNat 64 7).toNat = (addr a).toNat + 7 := by
    rw [addr_add_nat a 7 (by unfold Fits at hfit; omega)]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a + 7 < 2 ^ 64)]
  have h72 := h7.2
  rw [ha7] at h72
  exact ⟨h0.1, by omega⟩

private theorem mask1_eq_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : a[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    simp [h0]
  · simp [hi0, hi]

private theorem code_readValue_2 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 2 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = rawHalf p off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]

private theorem code_readValue_4 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 4 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = rawWord p off := by
  rw [readValue_four, read32Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have h2 := hpl.2.2 (off + 2) (by omega)
  have h3 := hpl.2.2 (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, ha2, ha3, h0, h1, h2, h3]

private theorem canReadSpan_of_all {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (a + 1#64) (fun j hj => ?_)⟩
    have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    rw [hadd]
    exact h (j + 1) (by omega)

private theorem code_canReadSpan {p : Preset} {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hwin : RAMWindow base (fetchTextBytes p))
    {off n : Nat} (hoff : off + n ≤ fetchTextBytes p) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of_all
  intro j hj
  apply him
  have hadd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hadd]
  have hno := hwin.noWrap
  have hsum : base.toNat + (off + j) < 2 ^ 64 := by omega
  have hoj : off + j < 2 ^ 64 := by omega
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoj, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_mod2_zero {p : Preset} {base : Addr} (_hal : base.toNat % 4 = 0)
    {off : Nat} (heven : off % 2 = 0)
    (hwin : RAMWindow base (fetchTextBytes p)) (hoff : off < fetchTextBytes p) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_align4_false {p : Preset} {base : Addr} (_hal : base.toNat % 4 = 0)
    {off : Nat} (hmod : off % 4 = 2)
    (hwin : RAMWindow base (fetchTextBytes p)) (hoff : off < fetchTextBytes p) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = false := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
  rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, hnat]
  have hm : (base.toNat + off) % 4 ≠ 0 := by omega
  exact decide_eq_false (by omega)

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  exact congrArg BitVec.ofBool hb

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

/-! ## Opaque Per-Instruction Step Lemmas -/

private theorem step_iCldSlot {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0)
    (ha11 : s.reg 11#5 = addr a.slot)
    (hfit_s : Fits a.slot 8) (hal_s : a.slot % 8 = 0)
    (hwin_s : RAMWindow (addr a.slot) 8)
    (hspan_s : canReadSpan canRead (addr a.slot) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCldSlot) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCldSlot) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6198#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (th_00 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 14#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCldSlot).run next = .ok (.ExecuteAs exp) next := rfl
  have hadd : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hea : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr a.slot := by rw [hadd, ha11]
  have hal_a : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_s; omega : a.slot < 2 ^ 64), hal_s]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (read64Mem s.mem (s.reg 11#5))) := by
    exact hadd ▸ execute_LOAD8_RAM next s 11#5 14#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hea ▸ hwin_s) hal_a (hea ▸ hspan_s)
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCldSlot exp 14#5 (read64Mem s.mem (s.reg 11#5)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6198#16 hread2 (by decide) iCldSlot (dec_CldSlot m hboard.bare) hret, hb', hag'⟩

private theorem step_iCldSSlot {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 2)
    (ha10 : s.reg 10#5 = addr a.state)
    (hfit_ss : Fits (a.state + beaconStateSlotOffset) 8)
    (hal_ss : (a.state + beaconStateSlotOffset) % 8 = 0)
    (hwin_ss : RAMWindow (addr (a.state + beaconStateSlotOffset)) 8)
    (hspan_ss : canReadSpan canRead (addr (a.state + beaconStateSlotOffset)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCldSSlot) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCldSSlot) := by
  have hread2 : readValue s.mem s.pc 2 = 0x791c#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (th_02 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_L (.LOAD (0x30#12, .Regidx 10#5, .Regidx 15#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCldSSlot).run next = .ok (.ExecuteAs exp) next := rfl
  have himm48 : (0x30#12 : BitVec 12).signExtend 64 = 48#64 := rfl
  have hadd : s.reg 10#5 + 48#64 = addr (a.state + beaconStateSlotOffset) := by
    rw [ha10]; exact addr_add_nat a.state beaconStateSlotOffset (by unfold Fits at hfit_ss; omega)
  have hea : s.reg 10#5 + (0x30#12 : BitVec 12).signExtend 64 = addr (a.state + beaconStateSlotOffset) := by
    rw [himm48, hadd]
  have hal_a : (s.reg 10#5 + (0x30#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_ss; omega : a.state + beaconStateSlotOffset < 2 ^ 64), hal_ss]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (read64Mem s.mem (s.reg 10#5 + 48#64))) := by
    exact himm48 ▸ execute_LOAD8_RAM next s 10#5 15#5 0x30#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hea ▸ hwin_ss) hal_a (hea ▸ hspan_ss)
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCldSSlot exp 15#5 (read64Mem s.mem (s.reg 10#5 + 48#64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x791c#16 hread2 (by decide) iCldSSlot (dec_CldSSlot m hboard.bare) hret, hb', hag'⟩

private theorem step_bgeu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    let inst := match p with | .mainnet => imBgeu | .minimal => inBgeu
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  cases p
  · have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
    have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
    have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code_canReadSpan him hpl.1 (by decide)
    have hplM : CodePlaced .mainnet base s.mem := hpl
    have hread4 : readValue s.mem s.pc 4 = 0x04f77063#32 := by
      rw [hpc]; exact (code_readValue_4 hplM (by decide)).trans mw_04
    have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
      rw [hpc, code_readValue_2 hplM (by decide)]; decide
    have himm : ((64#13 : BitVec 13).signExtend 64) = 64#64 := by decide
    have himm2 : ((64#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
    obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s hagree hboard 4 imBgeu
      (decide ((s.reg 15#5).toNat ≤ (s.reg 14#5).toNat)) (s.pc + 64#64) (by
        have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
        have hrg := hagree.regs.next (cpuAdvance s 4).pc
        have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 14#5 15#5 64#13 himm2 hmod2
        simpa [imBgeu, himm] using hexec)
    refine ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
      0x04f77063#32 hread4 hnrvc imBgeu (dec_imBgeu m hboard.bare) hret, hb', ?_⟩
    rw [cpuStep_imBgeu]
    by_cases hc : (s.reg 15#5).toNat ≤ (s.reg 14#5).toNat
    · simp only [decide_eq_true hc, ↓reduceIte] at hag'
      simp only [hc, ↓reduceIte]; exact hag'
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
      simp only [hc, ↓reduceIte]; exact hag'
  · have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
    have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
    have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code_canReadSpan him hpl.1 (by decide)
    have hplN : CodePlaced .minimal base s.mem := hpl
    have hread4 : readValue s.mem s.pc 4 = 0x04f77163#32 := by
      rw [hpc]; exact (code_readValue_4 hplN (by decide)).trans nw_04
    have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
      rw [hpc, code_readValue_2 hplN (by decide)]; decide
    have himm : ((66#13 : BitVec 13).signExtend 64) = 66#64 := by decide
    have himm2 : ((66#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
    obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s hagree hboard 4 inBgeu
      (decide ((s.reg 15#5).toNat ≤ (s.reg 14#5).toNat)) (s.pc + 66#64) (by
        have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
        have hrg := hagree.regs.next (cpuAdvance s 4).pc
        have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 14#5 15#5 66#13 himm2 hmod2
        simpa [inBgeu, himm] using hexec)
    refine ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
      0x04f77163#32 hread4 hnrvc inBgeu (dec_inBgeu m hboard.bare) hret, hb', ?_⟩
    rw [cpuStep_inBgeu]
    by_cases hc : (s.reg 15#5).toNat ≤ (s.reg 14#5).toNat
    · simp only [decide_eq_true hc, ↓reduceIte] at hag'
      simp only [hc, ↓reduceIte]; exact hag'
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
      simp only [hc, ↓reduceIte]; exact hag'

private theorem step_iSub {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m', stepScalar.run m = .ok (some iSub) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSub) := by
  have hread4 : readValue s.mem s.pc 4 = 0x40e78833#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by cases p <;> decide)).trans (tw_08_sub p)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by cases p <;> decide)]; cases p <;> decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by cases p <;> decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iSub).run next =
      .ok (.Retire_Success ()) (writeGpr next 16#5 (s.reg 15#5 - s.reg 14#5)) := by
    simpa [iSub] using exec_RTYPE next s (hagree.regs.next pc') 14#5 15#5 16#5 .SUB
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iSub 16#5 (s.reg 15#5 - s.reg 14#5) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x40e78833#32 hread4 hnrvc iSub (dec_iSub m hboard.bare) hret, hb', hag'⟩

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem step_imClui2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off = 0x0c ∨ off = 0x12)
    (hw : rawHalf .mainnet off = 0x6689#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some imClui2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s imClui2) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6689#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by rcases hoff with rfl | rfl <;> decide)).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by rcases hoff with rfl | rfl <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by rcases hoff with rfl | rfl <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by rcases hoff with rfl | rfl <;> decide) hpl.1 (by rcases hoff with rfl | rfl <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by rcases hoff with rfl | rfl <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by rcases hoff with rfl | rfl <;> decide)
  let exp : instruction := .Make_instruction_U (.UTYPE ((2#6).signExtend 20, .Regidx 13#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported imClui2).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 13#5 0x2000#64) := by
    simpa [exp, show (((2#6 : BitVec 6).signExtend 20 +++ 0#12 : BitVec 32).signExtend 64) = 0x2000#64 from rfl] using
      exec_UTYPE_LUI next ((2#6).signExtend 20) 13#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 imClui2 exp 13#5 0x2000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6689#16 hread2 (by decide) imClui2 (dec_imClui2 m hboard.bare) hret, hb', hag'⟩

private theorem step_inAddi40 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x0c) :
    ∃ m', stepScalar.run m = .ok (some inAddi40) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inAddi40) := by
  have hread4 : readValue s.mem s.pc 4 = 0x04000693#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans nw_0c
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by decide)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 (by decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported inAddi40).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 0#5 + 0x40#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') 0x040#12 0#5 13#5 .ADDI
    simpa [inAddi40, show (0x040#12 : BitVec 12).signExtend 64 = 0x40#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 inAddi40 13#5 (s.reg 0#5 + 0x40#64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x04000693#32 hread4 hnrvc inAddi40 (dec_inAddi40 m hboard.bare) hret, hb', hag'⟩

private theorem step_iBltu_aux {canRead : Addr → Nat → Bool}
    (p : Preset) (off : Nat) (hoff4 : off + 4 ≤ presetTextBytes p) (hoffF : off + 4 ≤ fetchTextBytes p)
    (hoffe : off % 2 = 0) (hw : rawWord p off = 0x0306eb63#32)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBltu) := by
  have hleF : presetTextBytes p ≤ fetchTextBytes p := by cases p <;> decide
  have hread4 : readValue s.mem s.pc 4 = 0x0306eb63#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]
    have hlo : (rawWord p off).extractLsb' 0 16 = rawHalf p off := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
      simp only [rawWord, rawHalf, BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← hlo, hw]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoffF
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoffe hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoffF
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  have himm : ((54#13 : BitVec 13).signExtend 64) = 54#64 := by decide
  have himm2 : ((54#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s hagree hboard 4 iBltu
    (decide ((s.reg 13#5).toNat < (s.reg 16#5).toNat)) (s.pc + 54#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BLTU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 13#5 16#5 54#13 himm2 hmod2
      simpa [iBltu, himm] using hexec)
  refine ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0306eb63#32 hread4 hnrvc iBltu (dec_iBltu m hboard.bare) hret, hb', ?_⟩
  rw [cpuStep_iBltu]
  by_cases hc : (s.reg 13#5).toNat < (s.reg 16#5).toNat
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'

private theorem step_iBltu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (match p with | .mainnet => 0x0e | .minimal => 0x10)) :
    ∃ m', stepScalar.run m = .ok (some iBltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBltu) := by
  cases p
  · exact step_iBltu_aux .mainnet 0x0e (by decide) (by decide) (by decide) mw_0e m s base hboard hagree hpl him hpc
  · exact step_iBltu_aux .minimal 0x10 (by decide) (by decide) (by decide) nw_10 m s base hboard hagree hpl him hpc

private theorem step_imCaddiM1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x14) :
    ∃ m', stepScalar.run m = .ok (some imCaddiM1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s imCaddiM1) := by
  have hread2 : readValue s.mem s.pc 2 = 0x16fd#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans mh_14
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((0x3f#6).signExtend 12, .Regidx 13#5, .Regidx 13#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported imCaddiM1).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 + 0xffffffffffffffff#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') ((0x3f#6).signExtend 12) 13#5 13#5 .ADDI
    simpa [exp, show (((0x3f#6 : BitVec 6).signExtend 12).signExtend 64) = 0xffffffffffffffff#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 imCaddiM1 exp 13#5 (s.reg 13#5 + 0xffffffffffffffff#64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x16fd#16 hread2 (by decide) imCaddiM1 (dec_imCaddiM1 m hboard.bare) hret, hb', hag'⟩

private theorem step_inAddi3f {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x14) :
    ∃ m', stepScalar.run m = .ok (some inAddi3f) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inAddi3f) := by
  have hread4 : readValue s.mem s.pc 4 = 0x03f00693#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans nw_14
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by decide)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 (by decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported inAddi3f).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 0#5 + 0x3f#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') 0x03f#12 0#5 13#5 .ADDI
    simpa [inAddi3f, show (0x03f#12 : BitVec 12).signExtend 64 = 0x3f#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 inAddi3f 13#5 (s.reg 0#5 + 0x3f#64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x03f00693#32 hread4 hnrvc inAddi3f (dec_inAddi3f m hboard.bare) hret, hb', hag'⟩

private theorem step_rvc_gpr_aux {canRead : Addr → Nat → Bool}
    (p : Preset) (off : Nat) (hoff2 : off + 2 ≤ presetTextBytes p)
    (hoffF4 : off + 4 ≤ fetchTextBytes p) (hoffe : off % 2 = 0)
    (half : BitVec 16) (hw : rawHalf p off = half) (hnrvc : isRVC half = true)
    (inst exp : instruction) (hdec : ∀ m, BareMachine m → (ext_decode_compressed half).run m = .ok inst m)
    (rd : Reg) (val : Addr)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rd val))
    (hcpu : cpuPut (cpuAdvance s 2) rd val = cpuStep s inst) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hleF : presetTextBytes p ≤ fetchTextBytes p := by cases p <;> decide
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset hoffF4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoffe hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoffF4
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 inst exp rd val hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    half hread2 hnrvc inst (hdec m hboard.bare) hret, hb', hcpu ▸ hag'⟩

private theorem step_iCand {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (match p with | .mainnet => 0x16 | .minimal => 0x18)) :
    ∃ m', stepScalar.run m = .ok (some iCand) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCand) := by
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 14#5, .Regidx 14#5, .AND))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCand).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 &&& s.reg 13#5)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') 13#5 14#5 14#5 .AND
  have hcpu : cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 &&& s.reg 13#5) = cpuStep s iCand := by
    rw [cpuStep_iCand]
  cases p
  · exact step_rvc_gpr_aux .mainnet 0x16 (by decide) (by decide) (by decide) 0x8f75#16 mh_16 (by decide)
      iCand exp dec_iCand 14#5 (s.reg 14#5 &&& s.reg 13#5) m s base hboard hagree hpl him hpc hexp hexec hcpu
  · exact step_rvc_gpr_aux .minimal 0x18 (by decide) (by decide) (by decide) 0x8f75#16 nh_18 (by decide)
      iCand exp dec_iCand 14#5 (s.reg 14#5 &&& s.reg 13#5) m s base hboard hagree hpl him hpc hexp hexec hcpu

private theorem step_iAddiB8_aux {canRead : Addr → Nat → Bool}
    (p : Preset) (off : Nat) (hoff4 : off + 4 ≤ presetTextBytes p) (hoffF : off + 4 ≤ fetchTextBytes p)
    (hoffe : off % 2 = 0) (hw : rawWord p off = 0x0b850793#32)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iAddiB8) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddiB8) := by
  have hleF : presetTextBytes p ≤ fetchTextBytes p := by cases p <;> decide
  have hread4 : readValue s.mem s.pc 4 = 0x0b850793#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]
    have hlo : (rawWord p off).extractLsb' 0 16 = rawHalf p off := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
      simp only [rawWord, rawHalf, BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← hlo, hw]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoffF
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoffe hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoffF
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 (by omega)
  have hexec : (executeSupported iAddiB8).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) 15#5 (s.reg 10#5 + 0xb8#64)) := by
    have he := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next (cpuAdvance s 4).pc)
      0x0b8#12 10#5 15#5 .ADDI
    simpa [iAddiB8, show (0x0b8#12 : BitVec 12).signExtend 64 = 0xb8#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iAddiB8 15#5 (s.reg 10#5 + 0xb8#64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0b850793#32 hread4 hnrvc iAddiB8 (dec_iAddiB8 m hboard.bare) hret, hb', hag'⟩

private theorem step_iAddiB8 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (match p with | .mainnet => 0x18 | .minimal => 0x1a)) :
    ∃ m', stepScalar.run m = .ok (some iAddiB8) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddiB8) := by
  cases p
  · exact step_iAddiB8_aux .mainnet 0x18 (by decide) (by decide) (by decide) mw_18 m s base hboard hagree hpl him hpc
  · exact step_iAddiB8_aux .minimal 0x1a (by decide) (by decide) (by decide) nw_1a m s base hboard hagree hpl him hpc

private theorem step_iCslli5 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (match p with | .mainnet => 0x1c | .minimal => 0x1e)) :
    ∃ m', stepScalar.run m = .ok (some iCslli5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCslli5) := by
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (5#6, .Regidx 14#5, .Regidx 14#5, .SLLI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCslli5).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 <<< 5)) := by
    simpa [exp] using exec_SHIFTIOP next s (hagree.regs.next pc') 5#6 14#5 14#5 .SLLI
  have hcpu : cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 <<< 5) = cpuStep s iCslli5 := by
    rw [cpuStep_iCslli5]
  cases p
  · exact step_rvc_gpr_aux .mainnet 0x1c (by decide) (by decide) (by decide) 0x0716#16 mh_1c (by decide)
      iCslli5 exp dec_iCslli5 14#5 (s.reg 14#5 <<< 5) m s base hboard hagree hpl him hpc hexp hexec hcpu
  · exact step_rvc_gpr_aux .minimal 0x1e (by decide) (by decide) (by decide) 0x0716#16 nh_1e (by decide)
      iCslli5 exp dec_iCslli5 14#5 (s.reg 14#5 <<< 5) m s base hboard hagree hpl him hpc hexp hexec hcpu

private theorem step_iCaddSrc {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (match p with | .mainnet => 0x1e | .minimal => 0x20)) :
    ∃ m', stepScalar.run m = .ok (some iCaddSrc) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCaddSrc) := by
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 15#5, .Regidx 15#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCaddSrc).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (s.reg 15#5 + s.reg 14#5)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') 14#5 15#5 15#5 .ADD
  have hcpu : cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 14#5) = cpuStep s iCaddSrc := by
    rw [cpuStep_iCaddSrc]
  cases p
  · exact step_rvc_gpr_aux .mainnet 0x1e (by decide) (by decide) (by decide) 0x97ba#16 mh_1e (by decide)
      iCaddSrc exp dec_iCaddSrc 15#5 (s.reg 15#5 + s.reg 14#5) m s base hboard hagree hpl him hpc hexp hexec hcpu
  · exact step_rvc_gpr_aux .minimal 0x20 (by decide) (by decide) (by decide) 0x97ba#16 nh_20 (by decide)
      iCaddSrc exp dec_iCaddSrc 15#5 (s.reg 15#5 + s.reg 14#5) m s base hboard hagree hpl him hpc hexp hexec hcpu

private theorem presetText_le_fetchText (p : Preset) : presetTextBytes p ≤ fetchTextBytes p := by
  cases p <;> decide

private theorem step_load_off {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoffPC : tailOff p + offPC + 4 ≤ presetTextBytes p)
    (word : BitVec 32) (hw : rawWord p (tailOff p + offPC) = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (dst : Reg) (targetNat : Nat)
    (inst : instruction) (hinst : inst = .Make_instruction_L (.LOAD (imm, .Regidx 15#5, .Regidx dst, false, 8)))
    (hdec : (ext_decode word).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + offPC))
    (hmod : (tailOff p + offPC) % 2 = 0)
    (htarg : s.reg 15#5 + imm64 = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8)
    (hspan_t : canReadSpan canRead (addr targetNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg 15#5 + imm64))) := by
  have hleF := presetText_le_fetchText p
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoffPC).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have hlow : word.extractLsb' 0 16 = rawHalf p (tailOff p + offPC) := by
      rw [← hw]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
      simp only [rawWord, rawHalf, BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hpc, code_readValue_2 hpl (by omega), ← hlow]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 (by omega)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hea : s.reg 15#5 + imm.signExtend 64 = addr targetNat := by rw [himm, htarg]
  have hal_a : (s.reg 15#5 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [hea]; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  have hexec : (executeSupported inst).run next =
      .ok (.Retire_Success ()) (writeGpr next dst (read64Mem s.mem (s.reg 15#5 + imm.signExtend 64))) := by
    rw [hinst]
    exact execute_LOAD8_RAM next s 15#5 dst imm
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) (hea ▸ hwin_t) hal_a (hea ▸ hspan_t)
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 inst dst (read64Mem s.mem (s.reg 15#5 + imm.signExtend 64)) hexec
  have hag'' : StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg 15#5 + imm64))) :=
    himm ▸ hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc inst hdec hret, hb', hag''⟩

private theorem step_store_off {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoffPC : tailOff p + offPC + 4 ≤ presetTextBytes p)
    (word : BitVec 32) (hw : rawWord p (tailOff p + offPC) = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (src : Reg) (targetNat : Nat)
    (inst : instruction) (hinst : inst = .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx 12#5, 8)))
    (hdec : (ext_decode word).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + offPC))
    (hmod : (tailOff p + offPC) % 2 = 0)
    (htarg : s.reg 12#5 + imm64 = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + imm64) (s.reg src) } := by
  have hleF := presetText_le_fetchText p
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoffPC).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have hlow : word.extractLsb' 0 16 = rawHalf p (tailOff p + offPC) := by
      rw [← hw]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
      simp only [rawWord, rawHalf, BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hpc, code_readValue_2 hpl (by omega), ← hlow]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 (by omega)
  have hea : s.reg 12#5 + imm.signExtend 64 = addr targetNat := by rw [himm, htarg]
  have hal_a : (s.reg 12#5 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [hea]; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard src 12#5 imm
    (hea ▸ hwin_t) hal_a
  have hag'' : StateAgrees canRead m'
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + imm64) (s.reg src) } :=
    himm ▸ hag'
  subst hinst
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc _ hdec hret, hb', hag''⟩

private theorem step_it8 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 32)) :
    ∃ m', stepScalar.run m = .ok (some it8) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it8) := by
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (th_20 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6).signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported it8).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    simpa [exp, CPU.reg] using exec_ITYPE next s (hagree.regs.next pc') ((0#6).signExtend 12) 0#5 10#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 it8 exp 10#5 0#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 (by decide) it8 (dec_it8 m hboard.bare) hret, hb', hag'⟩

private theorem step_iErrLi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (errOff p)) :
    ∃ m', stepScalar.run m = .ok (some iErrLi) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iErrLi) := by
  have hread2 : readValue s.mem s.pc 2 = 0x4509#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (th_err0 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((2#6).signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iErrLi).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 2#64) := by
    simpa [exp, CPU.reg] using exec_ITYPE next s (hagree.regs.next pc') ((2#6).signExtend 12) 0#5 10#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iErrLi exp 10#5 2#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4509#16 hread2 (by decide) iErrLi (dec_iErrLi m hboard.bare) hret, hb', hag'⟩

private theorem step_jr_ret {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off = tailOff p + 34 ∨ off = errOff p + 2)
    (hw : rawHalf p off = 0x8082#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some it9) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it9) := by
  have hle2 : off + 2 ≤ presetTextBytes p := by
    rcases hoff with rfl | rfl <;> cases p <;> decide
  have hleF2 : off + 2 ≤ fetchTextBytes p := by
    rcases hoff with rfl | rfl <;> cases p <;> decide
  have hev : off % 2 = 0 := by rcases hoff with rfl | rfl <;> cases p <;> decide
  have hlt : off < fetchTextBytes p := by rcases hoff with rfl | rfl <;> cases p <;> decide
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hle2).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hleF2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    rcases hoff with rfl | rfl <;> cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc]; exact pc_align4_false hpl.2.1 (by rw [hp']; decide) hpl.1 (by rw [hp']; decide)
      rw [hna] at hal; cases hal
    · rw [hpc]; exact hpl.1.offset (by rw [hp']; decide)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc]; exact pc_align4_false hpl.2.1 (by rw [hp']; decide) hpl.1 (by rw [hp']; decide)
      rw [hna] at hal; cases hal
    · rw [hpc]; exact hpl.1.offset (by rw [hp']; decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 hlt
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hleF2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    rcases hoff with rfl | rfl <;> cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc]; exact pc_align4_false hpl.2.1 (by rw [hp']; decide) hpl.1 (by rw [hp']; decide)
      rw [hna] at hal; cases hal
    · rw [hpc]; exact code_canReadSpan him hpl.1 (by rw [hp']; decide)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc]; exact pc_align4_false hpl.2.1 (by rw [hp']; decide) hpl.1 (by rw [hp']; decide)
      rw [hna] at hal; cases hal
    · rw [hpc]; exact code_canReadSpan him hpl.1 (by rw [hp']; decide)
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported it9).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 it9
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
    (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) it9 (dec_it9 m hboard.bare) hret, hb', hag'⟩

/-! ## Public Filter & Preserved Register Helpers -/

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  funext p
  simp only [pubFilter]
  have hr2 : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    simp [Contract.stack, hpub.2.2.2.1, hr2]
  have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by
    simp [Contract.image, hpub.1, hpub.2.1]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 16#5 ∧
    BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem dataBytes_eq_filter (e : Env) (write : Bool) (evs : List Event) :
    Contract.dataBytes e write evs =
      (((evs.flatMap Event.accesses).filter fun a => a.write == write).flatMap
        DataAccess.addresses).filter (pubFilter e) := rfl

private theorem dataBytes_append (e : Env) (write : Bool) (xs ys : List Event) :
    Contract.dataBytes e write (xs ++ ys) =
      Contract.dataBytes e write xs ++ Contract.dataBytes e write ys := by
  simp [Contract.dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    Contract.calls e (xs ++ ys) = Contract.calls e xs ++ Contract.calls e ys := by
  simp [Contract.calls, List.filterMap_append]


/-! ## Error Tail & OK Tail -/

private theorem eval_err_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (mErr : SailMachine) (sErr : CPU)
    (hbErr : ScalarBoard mErr) (hvErr : StateAgrees e.canRead mErr sErr)
    (hpcErr : sErr.pc = e.base + BitVec.ofNat 64 (errOff a.preset))
    (hmemErr : sErr.mem = m)
    (hraErr : sErr.reg 1#5 = e.cpu.reg 1#5)
    (hspErr : sErr.reg 2#5 = e.cpu.reg 2#5)
    (hprErr : ∀ r ∈ lp64dPreservedRegs, sErr.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf f tailEvs,
      SailWalk e.canRead mErr sErr mf f tailEvs ∧
      tailEvs.length = 2 ∧
      (f.reg 10#5).toNat = Status.INVALID_BLOCK_ROOT_SLOT ∧
      Returned e ⟨mf, f⟩ ∧
      f.mem = m ∧
      (∀ ev ∈ tailEvs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.dataBytes e false tailEvs = [] ∧
      Contract.dataBytes e true tailEvs = [] ∧
      Contract.calls e tailEvs = [] := by
  rcases hImg with ⟨_, _, _, _, hPlacedProp, hImgProp, _⟩
  have hPl : CodePlaced a.preset e.base sErr.mem := by
    rw [hmemErr, ← funext hAdm.memory]; exact hPlacedProp ▸ hAdm.placed
  have hIm : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hImgProp ▸ hAdm.imageRead
  obtain ⟨m1, hs0, hb1, hv1⟩ := step_iErrLi a.preset mErr sErr e.base hbErr hvErr hPl hIm hpcErr
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep sErr iErrLi := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (errOff a.preset + 2) := by
    rw [hs1_def, cpuStep_iErrLi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpcErr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = m := by rw [hs1_def, cpuStep_iErrLi, cpuPut_mem, cpuAdvance_mem, hmemErr]
  have hs1_pl : CodePlaced a.preset e.base s1.mem := by rw [hs1_mem, ← hmemErr]; exact hPl
  have hs1_10 : s1.reg 10#5 = 2#64 := by rw [hs1_def, cpuStep_iErrLi, cpuPut_reg_eq _ (by decide)]
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_iErrLi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hraErr
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_iErrLi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hspErr
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, hne10, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_def, cpuStep_iErrLi, cpuPut_reg_ne _ h0 hne10, cpuAdvance_reg]; exact hprErr r hr
  have hra_even : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_1]; exact hAdm.raEven
  obtain ⟨mf, hs1, hbf, hvf⟩ :=
    step_jr_ret a.preset m1 s1 e.base (errOff a.preset + 2) (Or.inr rfl) (th_err2 a.preset)
      hb1 hv1 hs1_pl hIm hs1_pc hra_even
  obtain ⟨f, hf_def⟩ : ∃ f, f = cpuStep s1 it9 := ⟨_, rfl⟩
  rw [← hf_def] at hvf
  let ev0 : Event := ⟨sErr.pc, sErr.reg 2#5, dataAccessesAt sErr iErrLi, none⟩
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 it9, none⟩
  let tailEvs := [ev0, ev1]
  have hWalk : SailWalk e.canRead mErr sErr mf f tailEvs := by
    dsimp only [SailWalk]
    exact GenericSailWalk.step (by rfl) hs0 hs1_def hv1 (GenericSailWalk.last (by rfl) hs1 hf_def hvf)
  refine ⟨mf, f, tailEvs, hWalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_def, cpuStep_it9]; dsimp only [CPU.reg]; change (s1.reg 10#5).toNat = _; rw [hs1_10]; rfl
  · refine ⟨?_, ?_⟩
    · rw [hf_def, cpuStep_it9]; change s1.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
      rw [hs1_1]; exact mask1_eq_of_even _ hAdm.raEven
    · intro r hr; rw [hf_def, cpuStep_it9]; dsimp only [CPU.reg]; exact hs1_pr r hr
  · rw [hf_def, cpuStep_it9]; exact hs1_mem
  · intro ev hev; simp only [tailEvs, ev0, ev1, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact hspErr
    · exact hs1_2
  · simp [tailEvs, ev0, ev1, Contract.dataBytes, dataAccessesAt]
  · simp [tailEvs, ev0, ev1, Contract.dataBytes, dataAccessesAt]
  · simp [tailEvs, ev0, ev1, Contract.calls, it9]

private theorem eval_ok_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (_hwin : inWindow m a)
    (mMid : SailMachine) (sMid : CPU)
    (hbMid : ScalarBoard mMid) (hvMid : StateAgrees e.canRead mMid sMid)
    (hpcMid : sMid.pc = e.base + BitVec.ofNat 64 (tailOff a.preset))
    (hmemMid : sMid.mem = m)
    (h15Mid : sMid.reg 15#5 = addr (a.state + beaconStateBlockRootsOffset +
      32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)))
    (h12Mid : sMid.reg 12#5 = addr a.out)
    (h1Mid : sMid.reg 1#5 = e.cpu.reg 1#5)
    (h2Mid : sMid.reg 2#5 = e.cpu.reg 2#5)
    (hprMid : ∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf f tailEvs,
      SailWalk e.canRead mMid sMid mf f tailEvs ∧
      tailEvs.length = 10 ∧
      (f.reg 10#5).toNat = Status.OK ∧
      Returned e ⟨mf, f⟩ ∧
      (∀ p, ¬spec.writable m a p → ¬Contract.stack e p → f.mem p = m p) ∧
      HoldsBytes f.mem a.out (blockRootBytes m a) ∧
      (∀ ev ∈ tailEvs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.dataBytes e false tailEvs =
        (let src := a.state + beaconStateBlockRootsOffset + 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)
         ((List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j)).filter (pubFilter e)) ∧
      Contract.dataBytes e true tailEvs =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      Contract.calls e tailEvs = [] := by
  rcases hImg with ⟨hTextProp, _, _, hBoardProp, hPlacedProp, hImgProp, _⟩
  have hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := (hBoardProp ▸ hAdm.board).2
  have hPl : CodePlaced a.preset e.base sMid.mem := by
    rw [hmemMid, ← funext hAdm.memory]; exact hPlacedProp ▸ hAdm.placed
  have hIm : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hImgProp ▸ hAdm.imageRead
  obtain ⟨hSAlign, hSFits, _, _, hOAlign, hOFits, hApartS, _⟩ := hEnt
  let idx := u64At m a.slot % slotsPerHistoricalRoot a.preset
  let src := a.state + beaconStateBlockRootsOffset + 32 * idx
  have hidx_lt : idx < slotsPerHistoricalRoot a.preset := by
    dsimp only [idx]; apply Nat.mod_lt; cases a.preset <;> decide
  have hbb := (block_bounds a.preset).1
  have hsrc_bound : src + 32 ≤ a.state + beaconStateMinBytes a.preset := by
    have hmul : 32 * idx + 32 ≤ 32 * slotsPerHistoricalRoot a.preset := by
      have : idx + 1 ≤ slotsPerHistoricalRoot a.preset := hidx_lt; omega
    show a.state + beaconStateBlockRootsOffset + 32 * idx + 32 ≤ a.state + beaconStateMinBytes a.preset
    omega
  have hsrc_fit : Fits src 32 := by unfold Fits at hSFits ⊢; omega
  have hsrc_fit0 : Fits src 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit8 : Fits (src + 8) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit16 : Fits (src + 16) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit24 : Fits (src + 24) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_al0 : src % 8 = 0 := by
    show (a.state + beaconStateBlockRootsOffset + 32 * idx) % 8 = 0
    have hb8 : beaconStateBlockRootsOffset % 8 = 0 := by decide
    omega
  have hsrc_al8 : (src + 8) % 8 = 0 := by omega
  have hsrc_al16 : (src + 16) % 8 = 0 := by omega
  have hsrc_al24 : (src + 24) % 8 = 0 := by omega
  have hOutFit0 : Fits a.out 8 := by unfold Fits at hOFits ⊢; omega
  have hOutFit8 : Fits (a.out + 8) 8 := by unfold Fits at hOFits ⊢; omega
  have hOutFit16 : Fits (a.out + 16) 8 := by unfold Fits at hOFits ⊢; omega
  have hOutFit24 : Fits (a.out + 24) 8 := by unfold Fits at hOFits ⊢; omega
  have hOutAl0 : a.out % 8 = 0 := hOAlign
  have hOutAl8 : (a.out + 8) % 8 = 0 := by omega
  have hOutAl16 : (a.out + 16) % 8 = 0 := by omega
  have hOutAl24 : (a.out + 24) % 8 = 0 := by omega
  have hSrcRead : ∀ k < 32, spec.readable m a (addr (src + k)) := fun k hk => by
    apply Or.inl
    have hlt : src + k < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    show a.state ≤ src + k ∧ src + k < a.state + beaconStateMinBytes a.preset
    omega
  have hSrcCan0 : ∀ j < 8, e.canRead (addr src + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat src j (by unfold Fits at hsrc_fit; omega)]
    exact hAdm.readPerm _ (hSrcRead j (by omega))
  have hSrcCan8 : ∀ j < 8, e.canRead (addr (src + 8) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat (src + 8) j (by unfold Fits at hsrc_fit; omega), show src + 8 + j = src + (8 + j) by omega]
    exact hAdm.readPerm _ (hSrcRead (8 + j) (by omega))
  have hSrcCan16 : ∀ j < 8, e.canRead (addr (src + 16) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]
    exact hAdm.readPerm _ (hSrcRead (16 + j) (by omega))
  have hSrcCan24 : ∀ j < 8, e.canRead (addr (src + 24) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]
    exact hAdm.readPerm _ (hSrcRead (24 + j) (by omega))
  have hWinSrc0 := ramWindow_8_of_pointwise hRamAll src hsrc_fit0 hSrcCan0
  have hWinSrc8 := ramWindow_8_of_pointwise hRamAll (src + 8) hsrc_fit8 hSrcCan8
  have hWinSrc16 := ramWindow_8_of_pointwise hRamAll (src + 16) hsrc_fit16 hSrcCan16
  have hWinSrc24 := ramWindow_8_of_pointwise hRamAll (src + 24) hsrc_fit24 hSrcCan24
  have hSpanSrc0 := canReadSpan_of_all _ 8 hSrcCan0
  have hSpanSrc8 := canReadSpan_of_all _ 8 hSrcCan8
  have hSpanSrc16 := canReadSpan_of_all _ 8 hSrcCan16
  have hSpanSrc24 := canReadSpan_of_all _ 8 hSrcCan24
  have hOutWrite : ∀ k < 32, spec.writable m a (addr (a.out + k)) := fun k hk => by
    show Within a.out 32 (addr (a.out + k))
    have hlt : a.out + k < 2 ^ 64 := by unfold Fits at hOFits; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  have hOutCan0 : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat a.out j (by unfold Fits at hOFits; omega)]
    exact (hAdm.writePerm _ (hOutWrite j (by omega))).1
  have hOutCan8 : ∀ j < 8, e.canRead (addr (a.out + 8) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat (a.out + 8) j (by unfold Fits at hOFits; omega), show a.out + 8 + j = a.out + (8 + j) by omega]
    exact (hAdm.writePerm _ (hOutWrite (8 + j) (by omega))).1
  have hOutCan16 : ∀ j < 8, e.canRead (addr (a.out + 16) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat (a.out + 16) j (by unfold Fits at hOFits; omega), show a.out + 16 + j = a.out + (16 + j) by omega]
    exact (hAdm.writePerm _ (hOutWrite (16 + j) (by omega))).1
  have hOutCan24 : ∀ j < 8, e.canRead (addr (a.out + 24) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [addr_add_nat (a.out + 24) j (by unfold Fits at hOFits; omega), show a.out + 24 + j = a.out + (24 + j) by omega]
    exact (hAdm.writePerm _ (hOutWrite (24 + j) (by omega))).1
  have hWinOut0 := ramWindow_8_of_pointwise hRamAll a.out hOutFit0 hOutCan0
  have hWinOut8 := ramWindow_8_of_pointwise hRamAll (a.out + 8) hOutFit8 hOutCan8
  have hWinOut16 := ramWindow_8_of_pointwise hRamAll (a.out + 16) hOutFit16 hOutCan16
  have hWinOut24 := ramWindow_8_of_pointwise hRamAll (a.out + 24) hOutFit24 hOutCan24
  have hNotImgOut : ∀ (base_w : Nat) (hw_sub : ∀ p, Within base_w 8 p → spec.writable m a p) (i : Nat),
      i < presetTextBytes a.preset → ¬Within base_w 8 (e.base + BitVec.ofNat 64 i) := by
    intro base_w hw_sub i hi hw
    apply hAdm.dataApart _ (hw_sub _ hw)
    change Within e.base.toNat e.textBytes _
    have hno := (hPlacedProp ▸ hAdm.placed).1.noWrap
    have hle := presetText_le_fetchText a.preset
    have hi64 : i < 2 ^ 64 := by omega
    have hsum : e.base.toNat + i < 2 ^ 64 := by omega
    have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hsum]
    rw [hTextProp]; unfold Within; rw [hnat]; omega
  have h15Mid' : sMid.reg 15#5 = addr src := h15Mid
  let v0 := read64Mem m (addr src)
  let v1 := read64Mem m (addr (src + 8))
  let v2 := read64Mem m (addr (src + 16))
  let v3 := read64Mem m (addr (src + 24))
  -- Step t0: ld a6, 0(a5)
  have ht0_targ : sMid.reg 15#5 + 0#64 = addr src := by rw [h15Mid', BitVec.add_zero]
  obtain ⟨mt1, hst0, hbt1, hvt1⟩ := step_load_off a.preset mMid sMid e.base
    0 (by cases a.preset <;> decide) 0x0007b803#32 (tw_00 a.preset) (by decide)
    0#12 0#64 rfl 16#5 src it0 rfl (dec_it0 mMid hbMid.bare) hbMid hvMid hPl hIm
    (by rw [hpcMid]; rfl) (by cases a.preset <;> decide) ht0_targ hsrc_fit0 hsrc_al0 hWinSrc0 hSpanSrc0
  obtain ⟨st1, hst1_def⟩ : ∃ st1, st1 = cpuStep sMid it0 := ⟨_, rfl⟩
  have hst1_eq : st1 = cpuPut (cpuAdvance sMid 4) 16#5 (read64Mem sMid.mem (sMid.reg 15#5 + 0#64)) := by
    rw [hst1_def, cpuStep_it0, BitVec.add_zero]
  rw [← hst1_eq] at hvt1
  have hst1_pc : st1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
    rw [hst1_def, cpuStep_it0, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpcMid, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst1_mem : st1.mem = m := by rw [hst1_def, cpuStep_it0, cpuPut_mem, cpuAdvance_mem, hmemMid]
  have hst1_pl : CodePlaced a.preset e.base st1.mem := by rw [hst1_mem, ← hmemMid]; exact hPl
  have hst1_16 : st1.reg 16#5 = v0 := by
    rw [hst1_def, cpuStep_it0, cpuPut_reg_eq _ (by decide), hmemMid, h15Mid']
  have hst1_15 : st1.reg 15#5 = addr src := by
    rw [hst1_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact h15Mid'
  have hst1_12 : st1.reg 12#5 = addr a.out := by
    rw [hst1_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact h12Mid
  have hst1_1 : st1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hst1_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact h1Mid
  have hst1_2 : st1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hst1_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact h2Mid
  have hst1_pr : ∀ r ∈ lp64dPreservedRegs, st1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, hne16, _⟩ := lp64d_preserved_ne hr
    rw [hst1_def, cpuStep_it0, cpuPut_reg_ne _ h0 hne16, cpuAdvance_reg]; exact hprMid r hr
  -- Step t1: ld a7, 8(a5)
  have ht1_targ : st1.reg 15#5 + 8#64 = addr (src + 8) := by
    rw [hst1_15]; exact addr_add_nat src 8 (by unfold Fits at hsrc_fit; omega)
  obtain ⟨mt2, hst1, hbt2, hvt2⟩ := step_load_off a.preset mt1 st1 e.base
    4 (by cases a.preset <;> decide) 0x0087b883#32 (tw_04 a.preset) (by decide)
    8#12 8#64 rfl 17#5 (src + 8) it1 rfl (dec_it1 mt1 hbt1.bare) hbt1 hvt1 hst1_pl hIm
    hst1_pc (by cases a.preset <;> decide) ht1_targ hsrc_fit8 hsrc_al8 hWinSrc8 hSpanSrc8
  obtain ⟨st2, hst2_def⟩ : ∃ st2, st2 = cpuStep st1 it1 := ⟨_, rfl⟩
  have hst2_eq : st2 = cpuPut (cpuAdvance st1 4) 17#5 (read64Mem st1.mem (st1.reg 15#5 + 8#64)) := by
    rw [hst2_def, cpuStep_it1]
  rw [← hst2_eq] at hvt2
  have hst2_pc : st2.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 8) := by
    rw [hst2_def, cpuStep_it1, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hst1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst2_mem : st2.mem = m := by rw [hst2_def, cpuStep_it1, cpuPut_mem, cpuAdvance_mem, hst1_mem]
  have hst2_pl : CodePlaced a.preset e.base st2.mem := by rw [hst2_mem, ← hmemMid]; exact hPl
  have hst2_16 : st2.reg 16#5 = v0 := by
    rw [hst2_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst1_16
  have hst2_17 : st2.reg 17#5 = v1 := by
    rw [hst2_def, cpuStep_it1, cpuPut_reg_eq _ (by decide), hst1_mem, ht1_targ]
  have hst2_15 : st2.reg 15#5 = addr src := by
    rw [hst2_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst1_15
  have hst2_12 : st2.reg 12#5 = addr a.out := by
    rw [hst2_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst1_12
  have hst2_1 : st2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hst2_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst1_1
  have hst2_2 : st2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hst2_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst1_2
  have hst2_pr : ∀ r ∈ lp64dPreservedRegs, st2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    rw [hst2_def, cpuStep_it1, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hst1_pr r hr
  -- Step t2: sd a6, 0(a2)
  have ht2_targ : st2.reg 12#5 + 0#64 = addr a.out := by rw [hst2_12, BitVec.add_zero]
  obtain ⟨mt3, hst2, hbt3, hvt3⟩ := step_store_off a.preset mt2 st2 e.base
    8 (by cases a.preset <;> decide) 0x01063023#32 (tw_08 a.preset) (by decide)
    0#12 0#64 rfl 16#5 a.out it2 rfl (dec_it2 mt2 hbt2.bare) hbt2 hvt2 hst2_pl hIm
    hst2_pc (by cases a.preset <;> decide) ht2_targ hOutFit0 hOutAl0 hWinOut0
  obtain ⟨st3, hst3_def⟩ : ∃ st3, st3 = cpuStep st2 it2 := ⟨_, rfl⟩
  have hst3_eq : st3 = { cpuAdvance st2 4 with mem := store64Mem st2.mem (st2.reg 12#5 + 0#64) (st2.reg 16#5) } := by
    rw [hst3_def, cpuStep_it2, BitVec.add_zero]
  rw [← hst3_eq] at hvt3
  let mem1a := store64Mem m (addr a.out) v0
  have hst3_pc : st3.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 12) := by
    rw [hst3_def, cpuStep_it2]; dsimp only [cpuAdvance]; rw [hst2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst3_mem : st3.mem = mem1a := by rw [hst3_def, cpuStep_it2, hst2_mem, hst2_12, hst2_16]
  have hst3_pl : CodePlaced a.preset e.base st3.mem := by
    refine ⟨hst2_pl.1, hst2_pl.2.1, fun i hi => ?_⟩
    have hnot := hNotImgOut a.out (fun p hp => show Within a.out 32 p by unfold Within at hp ⊢; omega) i hi
    rw [hst3_mem]; dsimp only [mem1a]
    rw [store64Mem_outside m a.out v0 hOutFit0 _ hnot]
    have hmem := hst2_pl.2.2 i hi; rw [hst2_mem] at hmem; exact hmem
  have hst3_17 : st3.reg 17#5 = v1 := by rw [hst3_def, cpuStep_it2]; exact hst2_17
  have hst3_15 : st3.reg 15#5 = addr src := by rw [hst3_def, cpuStep_it2]; exact hst2_15
  have hst3_12 : st3.reg 12#5 = addr a.out := by rw [hst3_def, cpuStep_it2]; exact hst2_12
  have hst3_1 : st3.reg 1#5 = e.cpu.reg 1#5 := by rw [hst3_def, cpuStep_it2]; exact hst2_1
  have hst3_2 : st3.reg 2#5 = e.cpu.reg 2#5 := by rw [hst3_def, cpuStep_it2]; exact hst2_2
  have hst3_pr : ∀ r ∈ lp64dPreservedRegs, st3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hst3_def, cpuStep_it2]; exact hst2_pr r hr
  -- Step t3: sd a7, 8(a2)
  have ht3_targ : st3.reg 12#5 + 8#64 = addr (a.out + 8) := by
    rw [hst3_12]; exact addr_add_nat a.out 8 (by unfold Fits at hOFits; omega)
  obtain ⟨mt4, hst3, hbt4, hvt4⟩ := step_store_off a.preset mt3 st3 e.base
    12 (by cases a.preset <;> decide) 0x01163423#32 (tw_0c a.preset) (by decide)
    8#12 8#64 rfl 17#5 (a.out + 8) it3 rfl (dec_it3 mt3 hbt3.bare) hbt3 hvt3 hst3_pl hIm
    hst3_pc (by cases a.preset <;> decide) ht3_targ hOutFit8 hOutAl8 hWinOut8
  obtain ⟨st4, hst4_def⟩ : ∃ st4, st4 = cpuStep st3 it3 := ⟨_, rfl⟩
  have hst4_eq : st4 = { cpuAdvance st3 4 with mem := store64Mem st3.mem (st3.reg 12#5 + 8#64) (st3.reg 17#5) } := by
    rw [hst4_def, cpuStep_it3]
  rw [← hst4_eq] at hvt4
  let mem1 := store64Mem mem1a (addr (a.out + 8)) v1
  have hst4_pc : st4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 16) := by
    rw [hst4_def, cpuStep_it3]; dsimp only [cpuAdvance]; rw [hst3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst4_mem : st4.mem = mem1 := by rw [hst4_def, cpuStep_it3, hst3_mem, ht3_targ, hst3_17]
  have hst4_pl : CodePlaced a.preset e.base st4.mem := by
    refine ⟨hst3_pl.1, hst3_pl.2.1, fun i hi => ?_⟩
    have hnot := hNotImgOut (a.out + 8) (fun p hp => show Within a.out 32 p by unfold Within at hp ⊢; omega) i hi
    rw [hst4_mem]; dsimp only [mem1]
    rw [store64Mem_outside mem1a (a.out + 8) v1 hOutFit8 _ hnot]
    have hmem := hst3_pl.2.2 i hi; rw [hst3_mem] at hmem; exact hmem
  have hst4_15 : st4.reg 15#5 = addr src := by rw [hst4_def, cpuStep_it3]; exact hst3_15
  have hst4_12 : st4.reg 12#5 = addr a.out := by rw [hst4_def, cpuStep_it3]; exact hst3_12
  have hst4_1 : st4.reg 1#5 = e.cpu.reg 1#5 := by rw [hst4_def, cpuStep_it3]; exact hst3_1
  have hst4_2 : st4.reg 2#5 = e.cpu.reg 2#5 := by rw [hst4_def, cpuStep_it3]; exact hst3_2
  have hst4_pr : ∀ r ∈ lp64dPreservedRegs, st4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hst4_def, cpuStep_it3]; exact hst3_pr r hr
  -- mem1 agrees with m on src + 16..31 (by Apart a.out 32 a.state ...)
  have hSrcAddrLt : ∀ k < 32, (addr (src + k)).toNat = src + k := fun k hk => by
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hsrc_fit; omega : src + k < 2 ^ 64)]
  have hApartSrc : ∀ k < 32, ¬Within a.out 32 (addr (src + k)) := fun k hk hw => by
    unfold Within at hw; rw [hSrcAddrLt k hk] at hw
    rcases hApartS with h | h <;> omega
  have hmem1_agree : ∀ k, 16 ≤ k → k < 32 → mem1 (addr (src + k)) = m (addr (src + k)) := fun k hk1 hk2 => by
    have hnw0 : ¬Within a.out 8 (addr (src + k)) := fun h => hApartSrc k hk2 (by unfold Within at h ⊢; omega)
    have hnw8 : ¬Within (a.out + 8) 8 (addr (src + k)) := fun h => hApartSrc k hk2 (by unfold Within at h ⊢; omega)
    dsimp only [mem1, mem1a]
    rw [store64Mem_outside _ (a.out + 8) v1 hOutFit8 _ hnw8, store64Mem_outside m a.out v0 hOutFit0 _ hnw0]
  have hmem1_v2 : read64Mem mem1 (addr (src + 16)) = v2 := by
    dsimp only [v2, read64Mem]
    rw [show addr (src + 16) = addr (src + 16 + 0) from rfl]
    have ha : ∀ j < 8, addr (src + 16) + BitVec.ofNat 64 j = addr (src + (16 + j)) := fun j hj => by
      rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]
    have h0 := hmem1_agree 16 (by omega) (by omega); have h1 := hmem1_agree 17 (by omega) (by omega)
    have h2 := hmem1_agree 18 (by omega) (by omega); have h3 := hmem1_agree 19 (by omega) (by omega)
    have h4 := hmem1_agree 20 (by omega) (by omega); have h5 := hmem1_agree 21 (by omega) (by omega)
    have h6 := hmem1_agree 22 (by omega) (by omega); have h7 := hmem1_agree 23 (by omega) (by omega)
    have ha1 := ha 1 (by omega); have ha2 := ha 2 (by omega); have ha3 := ha 3 (by omega)
    have ha4 := ha 4 (by omega); have ha5 := ha 5 (by omega); have ha6 := ha 6 (by omega); have ha7 := ha 7 (by omega)
    rw [show addr (src + 16 + 0) = addr (src + 16) from rfl, h0]
    simp only [ha1, ha2, ha3, ha4, ha5, ha6, ha7, h1, h2, h3, h4, h5, h6, h7]
  have hmem1_v3 : read64Mem mem1 (addr (src + 24)) = v3 := by
    dsimp only [v3, read64Mem]
    rw [show addr (src + 24) = addr (src + 24 + 0) from rfl]
    have ha : ∀ j < 8, addr (src + 24) + BitVec.ofNat 64 j = addr (src + (24 + j)) := fun j hj => by
      rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]
    have h0 := hmem1_agree 24 (by omega) (by omega); have h1 := hmem1_agree 25 (by omega) (by omega)
    have h2 := hmem1_agree 26 (by omega) (by omega); have h3 := hmem1_agree 27 (by omega) (by omega)
    have h4 := hmem1_agree 28 (by omega) (by omega); have h5 := hmem1_agree 29 (by omega) (by omega)
    have h6 := hmem1_agree 30 (by omega) (by omega); have h7 := hmem1_agree 31 (by omega) (by omega)
    have ha1 := ha 1 (by omega); have ha2 := ha 2 (by omega); have ha3 := ha 3 (by omega)
    have ha4 := ha 4 (by omega); have ha5 := ha 5 (by omega); have ha6 := ha 6 (by omega); have ha7 := ha 7 (by omega)
    rw [show addr (src + 24 + 0) = addr (src + 24) from rfl, h0]
    simp only [ha1, ha2, ha3, ha4, ha5, ha6, ha7, h1, h2, h3, h4, h5, h6, h7]
  -- Step t4: ld a6, 16(a5)
  have ht4_targ : st4.reg 15#5 + 16#64 = addr (src + 16) := by
    rw [hst4_15]; exact addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
  obtain ⟨mt5, hst4, hbt5, hvt5⟩ := step_load_off a.preset mt4 st4 e.base
    16 (by cases a.preset <;> decide) 0x0107b803#32 (tw_10 a.preset) (by decide)
    16#12 16#64 rfl 16#5 (src + 16) it4 rfl (dec_it4 mt4 hbt4.bare) hbt4 hvt4 hst4_pl hIm
    hst4_pc (by cases a.preset <;> decide) ht4_targ hsrc_fit16 hsrc_al16 hWinSrc16 hSpanSrc16
  obtain ⟨st5, hst5_def⟩ : ∃ st5, st5 = cpuStep st4 it4 := ⟨_, rfl⟩
  have hst5_eq : st5 = cpuPut (cpuAdvance st4 4) 16#5 (read64Mem st4.mem (st4.reg 15#5 + 16#64)) := by
    rw [hst5_def, cpuStep_it4]
  rw [← hst5_eq] at hvt5
  have hst5_pc : st5.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 20) := by
    rw [hst5_def, cpuStep_it4, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hst4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst5_mem : st5.mem = mem1 := by rw [hst5_def, cpuStep_it4, cpuPut_mem, cpuAdvance_mem, hst4_mem]
  have hst5_pl : CodePlaced a.preset e.base st5.mem := by rw [hst5_mem, ← hst4_mem]; exact hst4_pl
  have hst5_16 : st5.reg 16#5 = v2 := by
    rw [hst5_def, cpuStep_it4, cpuPut_reg_eq _ (by decide), hst4_mem, ht4_targ, hmem1_v2]
  have hst5_15 : st5.reg 15#5 = addr src := by
    rw [hst5_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst4_15
  have hst5_12 : st5.reg 12#5 = addr a.out := by
    rw [hst5_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst4_12
  have hst5_1 : st5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hst5_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst4_1
  have hst5_2 : st5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hst5_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst4_2
  have hst5_pr : ∀ r ∈ lp64dPreservedRegs, st5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, hne16, _⟩ := lp64d_preserved_ne hr
    rw [hst5_def, cpuStep_it4, cpuPut_reg_ne _ h0 hne16, cpuAdvance_reg]; exact hst4_pr r hr
  -- Step t5: ld a7, 24(a5)
  have ht5_targ : st5.reg 15#5 + 24#64 = addr (src + 24) := by
    rw [hst5_15]; exact addr_add_nat src 24 (by unfold Fits at hsrc_fit; omega)
  obtain ⟨mt6, hst5, hbt6, hvt6⟩ := step_load_off a.preset mt5 st5 e.base
    20 (by cases a.preset <;> decide) 0x0187b883#32 (tw_14 a.preset) (by decide)
    24#12 24#64 rfl 17#5 (src + 24) it5 rfl (dec_it5 mt5 hbt5.bare) hbt5 hvt5 hst5_pl hIm
    hst5_pc (by cases a.preset <;> decide) ht5_targ hsrc_fit24 hsrc_al24 hWinSrc24 hSpanSrc24
  obtain ⟨st6, hst6_def⟩ : ∃ st6, st6 = cpuStep st5 it5 := ⟨_, rfl⟩
  have hst6_eq : st6 = cpuPut (cpuAdvance st5 4) 17#5 (read64Mem st5.mem (st5.reg 15#5 + 24#64)) := by
    rw [hst6_def, cpuStep_it5]
  rw [← hst6_eq] at hvt6
  have hst6_pc : st6.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 24) := by
    rw [hst6_def, cpuStep_it5, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hst5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst6_mem : st6.mem = mem1 := by rw [hst6_def, cpuStep_it5, cpuPut_mem, cpuAdvance_mem, hst5_mem]
  have hst6_pl : CodePlaced a.preset e.base st6.mem := by rw [hst6_mem, ← hst5_mem]; exact hst5_pl
  have hst6_16 : st6.reg 16#5 = v2 := by
    rw [hst6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst5_16
  have hst6_17 : st6.reg 17#5 = v3 := by
    rw [hst6_def, cpuStep_it5, cpuPut_reg_eq _ (by decide), hst5_mem, ht5_targ, hmem1_v3]
  have hst6_12 : st6.reg 12#5 = addr a.out := by
    rw [hst6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst5_12
  have hst6_1 : st6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hst6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst5_1
  have hst6_2 : st6.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hst6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst5_2
  have hst6_pr : ∀ r ∈ lp64dPreservedRegs, st6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    rw [hst6_def, cpuStep_it5, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hst5_pr r hr
  -- Step t6: sd a6, 16(a2)
  have ht6_targ : st6.reg 12#5 + 16#64 = addr (a.out + 16) := by
    rw [hst6_12]; exact addr_add_nat a.out 16 (by unfold Fits at hOFits; omega)
  obtain ⟨mt7, hst6, hbt7, hvt7⟩ := step_store_off a.preset mt6 st6 e.base
    24 (by cases a.preset <;> decide) 0x01063823#32 (tw_18 a.preset) (by decide)
    16#12 16#64 rfl 16#5 (a.out + 16) it6 rfl (dec_it6 mt6 hbt6.bare) hbt6 hvt6 hst6_pl hIm
    hst6_pc (by cases a.preset <;> decide) ht6_targ hOutFit16 hOutAl16 hWinOut16
  obtain ⟨st7, hst7_def⟩ : ∃ st7, st7 = cpuStep st6 it6 := ⟨_, rfl⟩
  have hst7_eq : st7 = { cpuAdvance st6 4 with mem := store64Mem st6.mem (st6.reg 12#5 + 16#64) (st6.reg 16#5) } := by
    rw [hst7_def, cpuStep_it6]
  rw [← hst7_eq] at hvt7
  let mem2a := store64Mem mem1 (addr (a.out + 16)) v2
  have hst7_pc : st7.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 28) := by
    rw [hst7_def, cpuStep_it6]; dsimp only [cpuAdvance]; rw [hst6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst7_mem : st7.mem = mem2a := by rw [hst7_def, cpuStep_it6, hst6_mem, ht6_targ, hst6_16]
  have hst7_pl : CodePlaced a.preset e.base st7.mem := by
    refine ⟨hst6_pl.1, hst6_pl.2.1, fun i hi => ?_⟩
    have hnot := hNotImgOut (a.out + 16) (fun p hp => show Within a.out 32 p by unfold Within at hp ⊢; omega) i hi
    rw [hst7_mem]; dsimp only [mem2a]
    rw [store64Mem_outside mem1 (a.out + 16) v2 hOutFit16 _ hnot]
    have hmem := hst6_pl.2.2 i hi; rw [hst6_mem] at hmem; exact hmem
  have hst7_17 : st7.reg 17#5 = v3 := by rw [hst7_def, cpuStep_it6]; exact hst6_17
  have hst7_12 : st7.reg 12#5 = addr a.out := by rw [hst7_def, cpuStep_it6]; exact hst6_12
  have hst7_1 : st7.reg 1#5 = e.cpu.reg 1#5 := by rw [hst7_def, cpuStep_it6]; exact hst6_1
  have hst7_2 : st7.reg 2#5 = e.cpu.reg 2#5 := by rw [hst7_def, cpuStep_it6]; exact hst6_2
  have hst7_pr : ∀ r ∈ lp64dPreservedRegs, st7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hst7_def, cpuStep_it6]; exact hst6_pr r hr
  -- Step t7: sd a7, 24(a2)
  have ht7_targ : st7.reg 12#5 + 24#64 = addr (a.out + 24) := by
    rw [hst7_12]; exact addr_add_nat a.out 24 (by unfold Fits at hOFits; omega)
  obtain ⟨mt8, hst7, hbt8, hvt8⟩ := step_store_off a.preset mt7 st7 e.base
    28 (by cases a.preset <;> decide) 0x01163c23#32 (tw_1c a.preset) (by decide)
    24#12 24#64 rfl 17#5 (a.out + 24) it7 rfl (dec_it7 mt7 hbt7.bare) hbt7 hvt7 hst7_pl hIm
    hst7_pc (by cases a.preset <;> decide) ht7_targ hOutFit24 hOutAl24 hWinOut24
  obtain ⟨st8, hst8_def⟩ : ∃ st8, st8 = cpuStep st7 it7 := ⟨_, rfl⟩
  have hst8_eq : st8 = { cpuAdvance st7 4 with mem := store64Mem st7.mem (st7.reg 12#5 + 24#64) (st7.reg 17#5) } := by
    rw [hst8_def, cpuStep_it7]
  rw [← hst8_eq] at hvt8
  let mem2 := store64Mem mem2a (addr (a.out + 24)) v3
  have hst8_pc : st8.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 32) := by
    rw [hst8_def, cpuStep_it7]; dsimp only [cpuAdvance]; rw [hst7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst8_mem : st8.mem = mem2 := by rw [hst8_def, cpuStep_it7, hst7_mem, ht7_targ, hst7_17]
  have hst8_pl : CodePlaced a.preset e.base st8.mem := by
    refine ⟨hst7_pl.1, hst7_pl.2.1, fun i hi => ?_⟩
    have hnot := hNotImgOut (a.out + 24) (fun p hp => show Within a.out 32 p by unfold Within at hp ⊢; omega) i hi
    rw [hst8_mem]; dsimp only [mem2]
    rw [store64Mem_outside mem2a (a.out + 24) v3 hOutFit24 _ hnot]
    have hmem := hst7_pl.2.2 i hi; rw [hst7_mem] at hmem; exact hmem
  have hst8_1 : st8.reg 1#5 = e.cpu.reg 1#5 := by rw [hst8_def, cpuStep_it7]; exact hst7_1
  have hst8_2 : st8.reg 2#5 = e.cpu.reg 2#5 := by rw [hst8_def, cpuStep_it7]; exact hst7_2
  have hst8_pr : ∀ r ∈ lp64dPreservedRegs, st8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hst8_def, cpuStep_it7]; exact hst7_pr r hr
  -- Step t8: c.li a0, 0
  obtain ⟨mt9, hst8, hbt9, hvt9⟩ := step_it8 a.preset mt8 st8 e.base hbt8 hvt8 hst8_pl hIm hst8_pc
  obtain ⟨st9, hst9_def⟩ : ∃ st9, st9 = cpuStep st8 it8 := ⟨_, rfl⟩
  rw [← hst9_def] at hvt9
  have hst9_pc : st9.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 34) := by
    rw [hst9_def, cpuStep_it8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hst8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst9_mem : st9.mem = mem2 := by rw [hst9_def, cpuStep_it8, cpuPut_mem, cpuAdvance_mem, hst8_mem]
  have hst9_pl : CodePlaced a.preset e.base st9.mem := by rw [hst9_mem, ← hst8_mem]; exact hst8_pl
  have hst9_10 : st9.reg 10#5 = 0#64 := by rw [hst9_def, cpuStep_it8, cpuPut_reg_eq _ (by decide)]
  have hst9_1 : st9.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hst9_def, cpuStep_it8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst8_1
  have hst9_2 : st9.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hst9_def, cpuStep_it8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hst8_2
  have hst9_pr : ∀ r ∈ lp64dPreservedRegs, st9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, hne10, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hst9_def, cpuStep_it8, cpuPut_reg_ne _ h0 hne10, cpuAdvance_reg]; exact hst8_pr r hr
  -- Step t9: c.jr ra
  have hra_even : (st9.reg 1#5).toNat % 2 = 0 := by rw [hst9_1]; exact hAdm.raEven
  obtain ⟨mf, hst9, hbf, hvf⟩ :=
    step_jr_ret a.preset mt9 st9 e.base (tailOff a.preset + 34) (Or.inl rfl) (th_22 a.preset)
      hbt9 hvt9 hst9_pl hIm hst9_pc hra_even
  obtain ⟨f, hf_def⟩ : ∃ f, f = cpuStep st9 it9 := ⟨_, rfl⟩
  rw [← hf_def] at hvf
  let ev0 : Event := ⟨sMid.pc, sMid.reg 2#5, dataAccessesAt sMid it0, none⟩
  let ev1 : Event := ⟨st1.pc, st1.reg 2#5, dataAccessesAt st1 it1, none⟩
  let ev2 : Event := ⟨st2.pc, st2.reg 2#5, dataAccessesAt st2 it2, none⟩
  let ev3 : Event := ⟨st3.pc, st3.reg 2#5, dataAccessesAt st3 it3, none⟩
  let ev4 : Event := ⟨st4.pc, st4.reg 2#5, dataAccessesAt st4 it4, none⟩
  let ev5 : Event := ⟨st5.pc, st5.reg 2#5, dataAccessesAt st5 it5, none⟩
  let ev6 : Event := ⟨st6.pc, st6.reg 2#5, dataAccessesAt st6 it6, none⟩
  let ev7 : Event := ⟨st7.pc, st7.reg 2#5, dataAccessesAt st7 it7, none⟩
  let ev8 : Event := ⟨st8.pc, st8.reg 2#5, dataAccessesAt st8 it8, none⟩
  let ev9 : Event := ⟨st9.pc, st9.reg 2#5, dataAccessesAt st9 it9, none⟩
  let tailEvs := [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9]
  have hWalk : SailWalk e.canRead mMid sMid mf f tailEvs := by
    dsimp only [SailWalk]
    exact GenericSailWalk.step (by rfl) hst0 hst1_def hvt1
      (GenericSailWalk.step (by rfl) hst1 hst2_def hvt2
      (GenericSailWalk.step (by rfl) hst2 hst3_def hvt3
      (GenericSailWalk.step (by rfl) hst3 hst4_def hvt4
      (GenericSailWalk.step (by rfl) hst4 hst5_def hvt5
      (GenericSailWalk.step (by rfl) hst5 hst6_def hvt6
      (GenericSailWalk.step (by rfl) hst6 hst7_def hvt7
      (GenericSailWalk.step (by rfl) hst7 hst8_def hvt8
      (GenericSailWalk.step (by rfl) hst8 hst9_def hvt9
      (GenericSailWalk.last (by rfl) hst9 hf_def hvf)))))))))
  have hStat : (f.reg 10#5).toNat = Status.OK := by
    rw [hf_def, cpuStep_it9]; dsimp only [CPU.reg]; change (st9.reg 10#5).toNat = Status.OK; rw [hst9_10]; rfl
  have hMemF : f.mem = mem2 := by rw [hf_def, cpuStep_it9]; exact hst9_mem
  have hHold : HoldsBytes f.mem a.out (blockRootBytes m a) := by
    intro i
    have hi : i.val < 32 := Nat.lt_of_lt_of_eq i.isLt (blockRootBytes_size m a)
    have hOutAddrLt : ∀ k < 32, (addr (a.out + k)).toNat = a.out + k := fun k hk => by
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOFits; omega : a.out + k < 2 ^ 64)]
    rw [blockRootBytes_get_fin m a i, hMemF]
    simp only [byteAt]
    apply congrArg UInt8.ofBitVec
    by_cases h8 : i.val < 8
    · have hnw8 : ¬Within (a.out + 8) 8 (addr (a.out + i.val)) := by unfold Within; rw [hOutAddrLt i.val hi]; omega
      have hnw16 : ¬Within (a.out + 16) 8 (addr (a.out + i.val)) := by unfold Within; rw [hOutAddrLt i.val hi]; omega
      have hnw24 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by unfold Within; rw [hOutAddrLt i.val hi]; omega
      dsimp only [mem2, mem2a, mem1, mem1a]
      rw [store64Mem_outside _ (a.out + 24) v3 hOutFit24 _ hnw24,
        store64Mem_outside _ (a.out + 16) v2 hOutFit16 _ hnw16,
        store64Mem_outside _ (a.out + 8) v1 hOutFit8 _ hnw8,
        store64Mem_byte m a.out v0 hOutFit0 i.val h8]
      exact read64Mem_extractLsb_byte m src hsrc_fit0 i.val h8
    · by_cases h16 : i.val < 16
      · have hnw16 : ¬Within (a.out + 16) 8 (addr (a.out + i.val)) := by unfold Within; rw [hOutAddrLt i.val hi]; omega
        have hnw24 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by unfold Within; rw [hOutAddrLt i.val hi]; omega
        dsimp only [mem2, mem2a, mem1]
        rw [store64Mem_outside _ (a.out + 24) v3 hOutFit24 _ hnw24,
          store64Mem_outside _ (a.out + 16) v2 hOutFit16 _ hnw16,
          show a.out + i.val = (a.out + 8) + (i.val - 8) by omega,
          store64Mem_byte mem1a (a.out + 8) v1 hOutFit8 (i.val - 8) (by omega),
          show src + i.val = (src + 8) + (i.val - 8) by omega]
        exact read64Mem_extractLsb_byte m (src + 8) hsrc_fit8 (i.val - 8) (by omega)
      · by_cases h24 : i.val < 24
        · have hnw24 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by unfold Within; rw [hOutAddrLt i.val hi]; omega
          dsimp only [mem2, mem2a]
          rw [store64Mem_outside _ (a.out + 24) v3 hOutFit24 _ hnw24,
            show a.out + i.val = (a.out + 16) + (i.val - 16) by omega,
            store64Mem_byte mem1 (a.out + 16) v2 hOutFit16 (i.val - 16) (by omega),
            show src + i.val = (src + 16) + (i.val - 16) by omega]
          exact read64Mem_extractLsb_byte m (src + 16) hsrc_fit16 (i.val - 16) (by omega)
        · dsimp only [mem2]
          rw [show a.out + i.val = (a.out + 24) + (i.val - 24) by omega,
            store64Mem_byte mem2a (a.out + 24) v3 hOutFit24 (i.val - 24) (by omega),
            show src + i.val = (src + 24) + (i.val - 24) by omega]
          exact read64Mem_extractLsb_byte m (src + 24) hsrc_fit24 (i.val - 24) (by omega)
  have hUnch : ∀ p, ¬spec.writable m a p → ¬Contract.stack e p → f.mem p = m p := by
    intro p hnw _
    have hnw' : ¬Within a.out 32 p := hnw
    have hnw0 : ¬Within a.out 8 p := fun hw => hnw' (by unfold Within at hw ⊢; omega)
    have hnw8 : ¬Within (a.out + 8) 8 p := fun hw => hnw' (by unfold Within at hw ⊢; omega)
    have hnw16 : ¬Within (a.out + 16) 8 p := fun hw => hnw' (by unfold Within at hw ⊢; omega)
    have hnw24 : ¬Within (a.out + 24) 8 p := fun hw => hnw' (by unfold Within at hw ⊢; omega)
    rw [hMemF]
    dsimp only [mem2, mem2a, mem1, mem1a]
    rw [store64Mem_outside _ (a.out + 24) v3 hOutFit24 p hnw24,
      store64Mem_outside _ (a.out + 16) v2 hOutFit16 p hnw16,
      store64Mem_outside _ (a.out + 8) v1 hOutFit8 p hnw8,
      store64Mem_outside _ a.out v0 hOutFit0 p hnw0]
  have hRet : Returned e ⟨mf, f⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hf_def, cpuStep_it9]; change st9.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
      rw [hst9_1]; exact mask1_eq_of_even _ hAdm.raEven
    · intro r hr; rw [hf_def, cpuStep_it9]; dsimp only [CPU.reg]; exact hst9_pr r hr
  have hdat0 : dataAccessesAt sMid it0 = [⟨false, addr src, 8⟩] := by simp [dataAccessesAt, it0, h15Mid']
  have hdat1 : dataAccessesAt st1 it1 = [⟨false, addr (src + 8), 8⟩] := by
    simp [dataAccessesAt, it1, hst1_15]; exact addr_add_nat src 8 (by unfold Fits at hsrc_fit; omega)
  have hdat2 : dataAccessesAt st2 it2 = [⟨true, addr a.out, 8⟩] := by simp [dataAccessesAt, it2, hst2_12]
  have hdat3 : dataAccessesAt st3 it3 = [⟨true, addr (a.out + 8), 8⟩] := by
    simp [dataAccessesAt, it3, hst3_12]; exact addr_add_nat a.out 8 (by unfold Fits at hOFits; omega)
  have hdat4 : dataAccessesAt st4 it4 = [⟨false, addr (src + 16), 8⟩] := by
    simp [dataAccessesAt, it4, hst4_15]; exact addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
  have hdat5 : dataAccessesAt st5 it5 = [⟨false, addr (src + 24), 8⟩] := by
    simp [dataAccessesAt, it5, hst5_15]; exact addr_add_nat src 24 (by unfold Fits at hsrc_fit; omega)
  have hdat6 : dataAccessesAt st6 it6 = [⟨true, addr (a.out + 16), 8⟩] := by
    simp [dataAccessesAt, it6, hst6_12]; exact addr_add_nat a.out 16 (by unfold Fits at hOFits; omega)
  have hdat7 : dataAccessesAt st7 it7 = [⟨true, addr (a.out + 24), 8⟩] := by
    simp [dataAccessesAt, it7, hst7_12]; exact addr_add_nat a.out 24 (by unfold Fits at hOFits; omega)
  have hdat8 : dataAccessesAt st8 it8 = [] := rfl
  have hdat9 : dataAccessesAt st9 it9 = [] := rfl
  have hTailReads : Contract.dataBytes e false tailEvs =
      (let src := a.state + beaconStateBlockRootsOffset + 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)
       ((List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j)).filter (pubFilter e)) := by
    dsimp only
    rw [dataBytes_eq_filter]
    apply congrArg (List.filter (pubFilter e))
    simp [tailEvs, ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9,
      hdat0, hdat1, hdat2, hdat3, hdat4, hdat5, hdat6, hdat7, hdat8, hdat9,
      DataAccess.addresses, List.append_assoc]
    rfl
  have hTailWrites : Contract.dataBytes e true tailEvs =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    rw [dataBytes_eq_filter]
    apply congrArg (List.filter (pubFilter e))
    simp [tailEvs, ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9,
      hdat0, hdat1, hdat2, hdat3, hdat4, hdat5, hdat6, hdat7, hdat8, hdat9,
      DataAccess.addresses, List.append_assoc]
  refine ⟨mf, f, tailEvs, hWalk, rfl, hStat, hRet, hUnch, hHold, ?_, hTailReads, hTailWrites, ?_⟩
  · intro ev hev
    simp only [tailEvs, ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9,
      List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2Mid
    · exact hst1_2
    · exact hst2_2
    · exact hst3_2
    · exact hst4_2
    · exact hst5_2
    · exact hst6_2
    · exact hst7_2
    · exact hst8_2
    · exact hst9_2
  · simp [tailEvs, ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9,
      Contract.calls, it0, it1, it2, it3, it4, it5, it6, it7, it8, it9]

/-! ## Top-Level Branch Assembly & `eval_fn` -/

private theorem branch3_reads_perm (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hSlFits : Fits a.slot 8) (hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8)
    (s0 : Nat) (hs0_ge : a.state ≤ s0) (hs0_bound : s0 + 32 ≤ a.state + beaconStateMinBytes a.preset)
    (hs0_fit : Fits s0 32)
    (reads : List Lantern.Reference.Address)
    (hReads : reads =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
       ((List.range 8).map (fun j => addr s0 + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (s0 + 8) + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (s0 + 16) + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (s0 + 24) + BitVec.ofNat 64 j))).filter (pubFilter e)) :
    ∀ p ∈ reads, spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
  have hSrcWithin : ∀ k < 32, Within a.state (beaconStateMinBytes a.preset) (addr (s0 + k)) := by
    intro k hk
    have hlt' : s0 + k < 2 ^ 64 := by unfold Fits at hs0_fit; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
    omega
  intro p hp
  rw [hReads] at hp
  simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)), _⟩
  · exact Or.inl (Or.inr (by simpa using addr_within_sub hSlFits (off := 0) (by omega) hj))
  · have hw : Within a.state (beaconStateMinBytes a.preset) (addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) := by
      have hbb := (block_bounds a.preset).2
      rw [addr_add_nat (a.state + beaconStateSlotOffset) j (by unfold Fits at hStateSlotFit; omega)]
      have hlt' : a.state + beaconStateSlotOffset + j < 2 ^ 64 := by unfold Fits at hStateSlotFit; omega
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega
    exact Or.inl (Or.inl hw)
  · exact Or.inl (Or.inl (by rw [addr_add_nat s0 j (by unfold Fits at hs0_fit; omega)]; exact hSrcWithin j (by omega)))
  · exact Or.inl (Or.inl (by
      rw [addr_add_nat (s0 + 8) j (by unfold Fits at hs0_fit; omega), show s0 + 8 + j = s0 + (8 + j) by omega]
      exact hSrcWithin (8 + j) (by omega)))
  · exact Or.inl (Or.inl (by
      rw [addr_add_nat (s0 + 16) j (by unfold Fits at hs0_fit; omega), show s0 + 16 + j = s0 + (16 + j) by omega]
      exact hSrcWithin (16 + j) (by omega)))
  · exact Or.inl (Or.inl (by
      rw [addr_add_nat (s0 + 24) j (by unfold Fits at hs0_fit; omega), show s0 + 24 + j = s0 + (24 + j) by omega]
      exact hSrcWithin (24 + j) (by omega)))

private theorem branch3_writes_perm (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hOFits : Fits a.out 32) (writes : List Lantern.Reference.Address)
    (hWrites : writes =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e)) :
    ∀ p ∈ writes, spec.writable m a p ∨ spec.resourceFootprint m a p := by
  intro p hp
  rw [hWrites] at hp
  simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨(((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩), _⟩
  · exact Or.inl (show Within a.out 32 (addr a.out + BitVec.ofNat 64 j) by
      simpa using addr_within_sub hOFits (off := 0) (by omega) hj)
  · have hw : Within a.out 32 (addr (a.out + 8) + BitVec.ofNat 64 j) := by
      rw [addr_add_nat (a.out + 8) j (by unfold Fits at hOFits; omega)]
      have hlt' : a.out + 8 + j < 2 ^ 64 := by unfold Fits at hOFits; omega
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega
    exact Or.inl hw
  · have hw : Within a.out 32 (addr (a.out + 16) + BitVec.ofNat 64 j) := by
      rw [addr_add_nat (a.out + 16) j (by unfold Fits at hOFits; omega)]
      have hlt' : a.out + 16 + j < 2 ^ 64 := by unfold Fits at hOFits; omega
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega
    exact Or.inl hw
  · have hw : Within a.out 32 (addr (a.out + 24) + BitVec.ofNat 64 j) := by
      rw [addr_add_nat (a.out + 24) j (by unfold Fits at hOFits; omega)]
      have hlt' : a.out + 24 + j < 2 ^ 64 := by unfold Fits at hOFits; omega
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega
    exact Or.inl hw

private def EvalPost (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  ∃ mf f evs,
    SailWalk e.canRead e.sail e.cpu mf f evs ∧
    spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
    Returned e ⟨mf, f⟩ ∧
    (Contract.project e f evs).reads =
      (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then
        ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e)
       else if slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then
        ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e)
       else
        (let src := a.state + beaconStateBlockRootsOffset + 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)
         (List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
         ((List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j))).filter (pubFilter e)) ∧
    (Contract.project e f evs).writes =
      (if inWindow m a then
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e)
       else []) ∧
    (Contract.project e f evs).calls = [] ∧
    (Contract.project e f evs).effects = [] ∧
    (Contract.project e f evs).steps =
      (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then 5
       else if slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then 8
       else match a.preset with | .mainnet => 22 | .minimal => 21)

private theorem finish_err_branch (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hSlFits : Fits a.slot 8) (hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8)
    (hout : ¬inWindow m a)
    (mErr : SailMachine) (sErr : CPU)
    (hbErr : ScalarBoard mErr) (hvErr : StateAgrees e.canRead mErr sErr)
    (hpcErr : sErr.pc = e.base + BitVec.ofNat 64 (errOff a.preset))
    (hmemErr : sErr.mem = m)
    (hraErr : sErr.reg 1#5 = e.cpu.reg 1#5)
    (hspErr : sErr.reg 2#5 = e.cpu.reg 2#5)
    (hprErr : ∀ r ∈ lp64dPreservedRegs, sErr.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (pfx : List Event)
    (hWalkPfx : ∀ mf f tail, SailWalk e.canRead mErr sErr mf f tail → SailWalk e.canRead e.sail e.cpu mf f (pfx ++ tail))
    (hpfxSp : ∀ ev ∈ pfx, ev.sp = e.cpu.reg 2#5)
    (hpfxR : Contract.dataBytes e false pfx =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e))
    (hpfxW : Contract.dataBytes e true pfx = [])
    (hpfxC : Contract.calls e pfx = [])
    (nSteps : Nat) (hLen : pfx.length + 2 = nSteps) (hBound : nSteps ≤ stepBound m a)
    (hReadsTgt : (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then
          ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else if slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then
          ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e)
         else
          (let src := a.state + beaconStateBlockRootsOffset + 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)
           (List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j))).filter (pubFilter e)) =
        ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e))
    (hStepsTgt : (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then 5
         else if slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then 8
         else match a.preset with | .mainnet => 22 | .minimal => 21) = nSteps) :
    EvalPost e m a := by
  obtain ⟨mf, f, tailEvs, hWalkT, hTailLen, hRetX, hRet, hMemEq, hTailSp, hTailR, hTailW, hTailC⟩ :=
    eval_err_tail e m a hImg hAdm mErr sErr hbErr hvErr hpcErr hmemErr hraErr hspErr hprErr
  let evs := pfx ++ tailEvs
  have hWalk := hWalkPfx mf f tailEvs hWalkT
  have hR : (Contract.project e f evs).reads =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change Contract.dataBytes e false (pfx ++ tailEvs) = _
    rw [dataBytes_append, hTailR, List.append_nil, hpfxR]
  have hW : (Contract.project e f evs).writes = [] := by
    change Contract.dataBytes e true (pfx ++ tailEvs) = []
    rw [dataBytes_append, hTailW, List.append_nil, hpfxW]
  have hC : (Contract.project e f evs).calls = [] := by
    change Contract.calls e (pfx ++ tailEvs) = []
    rw [calls_append, hTailC, List.append_nil, hpfxC]
  have hStp : (Contract.project e f evs).steps = nSteps := by
    change (pfx ++ tailEvs).length = nSteps; rw [List.length_append, hTailLen, hLen]
  have hStk : (Contract.project e f evs).stack = 0 := by
    change Contract.stackUse e evs = 0
    apply stackUse_eq_zero_of_sp
    intro ev hev; rw [List.mem_append] at hev
    rcases hev with hP | hT
    · exact hpfxSp ev hP
    · exact hTailSp ev hT
  have hRes : spec.result m a (Contract.project e f evs).status (Contract.project e f evs).after := by
    dsimp only [spec, GetBlockRootAtSlot.spec]
    rw [result_err_iff m a _ _ hout]
    refine ⟨hRetX, ?_⟩
    intro i _; change f.mem (addr (a.out + i)) = m (addr (a.out + i)); rw [hMemEq]
  dsimp only [EvalPost]
  refine ⟨mf, f, evs, hWalk, ?_, hRet, ?_, ?_, hC, rfl, ?_⟩
  · exact
      { result := hRes
        writes := fun p hp => by rw [hW] at hp; cases hp
        reads := fun p hp => by
          rw [hR] at hp
          simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), _⟩
          · exact Or.inl (Or.inr (by simpa using addr_within_sub hSlFits (off := 0) (by omega) hj))
          · have hw : Within a.state (beaconStateMinBytes a.preset) (addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) := by
              have hbb := (block_bounds a.preset).2
              rw [addr_add_nat (a.state + beaconStateSlotOffset) j (by unfold Fits at hStateSlotFit; omega)]
              have hlt' : a.state + beaconStateSlotOffset + j < 2 ^ 64 := by unfold Fits at hStateSlotFit; omega
              simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega
            exact Or.inl (Or.inl hw)
        unchanged := fun p _ _ _ => by change f.mem p = m p; rw [hMemEq]
        rollback := fun _ _ hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hC] at hc; cases hc
        stack := by rw [hStk]; exact Nat.zero_le _
        steps := by rw [hStp]; exact hBound
        effects := rfl }
  · rw [hR, hReadsTgt]
  · simp [hout, hW]
  · rw [hStp, hStepsTgt]

private theorem finish_ok_branch (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hlt : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset))
    (hgt : ¬(slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot))
    (hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8)
    (mMid : SailMachine) (sMid : CPU)
    (hbMid : ScalarBoard mMid) (hvMid : StateAgrees e.canRead mMid sMid)
    (hpcMid : sMid.pc = e.base + BitVec.ofNat 64 (tailOff a.preset))
    (hmemMid : sMid.mem = m)
    (h15Mid : sMid.reg 15#5 = addr (a.state + beaconStateBlockRootsOffset +
      32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)))
    (h12Mid : sMid.reg 12#5 = addr a.out)
    (h1Mid : sMid.reg 1#5 = e.cpu.reg 1#5)
    (h2Mid : sMid.reg 2#5 = e.cpu.reg 2#5)
    (hprMid : ∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (pfx : List Event)
    (hWalkPfx : ∀ mf f tail, SailWalk e.canRead mMid sMid mf f tail → SailWalk e.canRead e.sail e.cpu mf f (pfx ++ tail))
    (hpfxSp : ∀ ev ∈ pfx, ev.sp = e.cpu.reg 2#5)
    (hpfxR : Contract.dataBytes e false pfx =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e))
    (hpfxW : Contract.dataBytes e true pfx = [])
    (hpfxC : Contract.calls e pfx = [])
    (hpfxLen : pfx.length + 10 = (match a.preset with | .mainnet => 22 | .minimal => 21))
    (hBound : (match a.preset with | .mainnet => 22 | .minimal => 21) ≤ stepBound m a) :
    EvalPost e m a := by
  have hEntCopy := hEnt
  obtain ⟨_, hSFits, _, hSlFits, _, hOFits, _, _⟩ := hEnt
  have hwin : inWindow m a := ⟨hlt, by omega⟩
  obtain ⟨mf, f, tailEvs, hWalkT, hTailLen, hRetX, hRet, hUnch, hHold, hTailSp, hTailR, hTailW, hTailC⟩ :=
    eval_ok_tail e m a hEntCopy hImg hAdm hwin mMid sMid hbMid hvMid hpcMid hmemMid h15Mid h12Mid h1Mid h2Mid hprMid
  let evs := pfx ++ tailEvs
  have hWalk := hWalkPfx mf f tailEvs hWalkT
  have hR : (Contract.project e f evs).reads =
      (let src := a.state + beaconStateBlockRootsOffset + 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)
       ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
        ((List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j))).filter (pubFilter e)) := by
    change Contract.dataBytes e false (pfx ++ tailEvs) = _
    rw [dataBytes_append, hpfxR, hTailR, ← List.filter_append]
  have hW : (Contract.project e f evs).writes =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change Contract.dataBytes e true (pfx ++ tailEvs) = _
    rw [dataBytes_append, hpfxW, List.nil_append, hTailW]
  have hC : (Contract.project e f evs).calls = [] := by
    change Contract.calls e (pfx ++ tailEvs) = []
    rw [calls_append, hpfxC, hTailC]; rfl
  have hStp : (Contract.project e f evs).steps = (match a.preset with | .mainnet => 22 | .minimal => 21) := by
    change (pfx ++ tailEvs).length = _; rw [List.length_append, hTailLen, hpfxLen]
  have hStk : (Contract.project e f evs).stack = 0 := by
    change Contract.stackUse e evs = 0
    apply stackUse_eq_zero_of_sp
    intro ev hev; rw [List.mem_append] at hev
    rcases hev with hP | hT
    · exact hpfxSp ev hP
    · exact hTailSp ev hT
  have hRes : spec.result m a (Contract.project e f evs).status (Contract.project e f evs).after := by
    dsimp only [spec, GetBlockRootAtSlot.spec]
    rw [result_ok_iff m a _ _ hwin]
    exact ⟨hRetX, hHold⟩
  let idx := u64At m a.slot % slotsPerHistoricalRoot a.preset
  have hidx_lt : idx < slotsPerHistoricalRoot a.preset := by
    dsimp only [idx]; apply Nat.mod_lt; cases a.preset <;> decide
  let src := a.state + beaconStateBlockRootsOffset + 32 * idx
  have hsrc_bound : src + 32 ≤ a.state + beaconStateMinBytes a.preset := by
    have := (block_bounds a.preset).1
    have hmul : 32 * idx + 32 ≤ 32 * slotsPerHistoricalRoot a.preset := by
      have : idx + 1 ≤ slotsPerHistoricalRoot a.preset := hidx_lt; omega
    show a.state + beaconStateBlockRootsOffset + 32 * idx + 32 ≤ a.state + beaconStateMinBytes a.preset
    omega
  have hsrc_fit : Fits src 32 := by unfold Fits at hSFits ⊢; omega
  have hsrc_ge : a.state ≤ src := by dsimp only [src]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hReadsPerm : ∀ p ∈ (Contract.project e f evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p :=
    branch3_reads_perm e m a hSlFits hStateSlotFit src hsrc_ge hsrc_bound hsrc_fit _ hR
  have hWritesPerm : ∀ p ∈ (Contract.project e f evs).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p :=
    branch3_writes_perm e m a hOFits _ hW
  dsimp only [EvalPost]
  refine ⟨mf, f, evs, hWalk, ?_, hRet, ?_, ?_, hC, rfl, ?_⟩
  · exact
      { result := hRes
        writes := hWritesPerm
        reads := hReadsPerm
        unchanged := fun p hnw _ hns => hUnch p hnw hns
        rollback := fun _ _ hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hC] at hc; cases hc
        stack := by rw [hStk]; exact Nat.zero_le _
        steps := by rw [hStp]; exact hBound
        effects := rfl }
  · rw [hR]; simp only [hlt, not_true_eq_false, hgt, ↓reduceIte]
  · simp [hwin, hW]
  · rw [hStp]; simp only [hlt, not_true_eq_false, hgt, ↓reduceIte]

private theorem eval_fn_mainnet
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEntCopy : spec.entry m a) (hImgCopy : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hSFits : Fits a.state (beaconStateMinBytes a.preset))
    (hSlFits : Fits a.slot 8)
    (hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8)
    (hSlotLt : u64At m a.slot < 2 ^ 64)
    (hSSlotLt : u64At m (a.state + beaconStateSlotOffset) < 2 ^ 64)
    (hlt : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset))
    (hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (m3 m4 : SailMachine) (s3 s4 : CPU)
    (hs3 : stepScalar.run m3 = .ok (some iSub) m4)
    (hb4 : ScalarBoard m4) (hv4 : StateAgrees e.canRead m4 s4)
    (hs4_def : s4 = cpuStep s3 iSub)
    (hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0c)
    (hs4_mem : s4.mem = m) (hs4_pl : CodePlaced a.preset e.base s4.mem)
    (hs4_16 : s4.reg 16#5 = BitVec.ofNat 64 (u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot))
    (hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 (u64At m a.slot))
    (hs4_10 : s4.reg 10#5 = addr a.state)
    (hs4_12 : s4.reg 12#5 = addr a.out)
    (hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5)
    (hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5)
    (hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (ev0 ev1 ev2 : Event)
    (hWalk3 : ∀ mf f tail, SailWalk e.canRead m3 s3 mf f tail →
      SailWalk e.canRead e.sail e.cpu mf f ([ev0, ev1, ev2] ++ tail))
    (hR3 : Contract.dataBytes e false [ev0, ev1, ev2] =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e))
    (hW3 : Contract.dataBytes e true [ev0, ev1, ev2] = [])
    (hC3 : Contract.calls e [ev0, ev1, ev2] = [])
    (hSp3 : ∀ ev ∈ [ev0, ev1, ev2], ev.sp = e.cpu.reg 2#5)
    (hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5)
    (hp : a.preset = .mainnet) :
    EvalPost e m a := by
  let slotVal := u64At m a.slot
  let stateSlotVal := u64At m (a.state + beaconStateSlotOffset)
  let ev3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iSub, none⟩
  have hPlM : CodePlaced .mainnet e.base s4.mem := hp ▸ hs4_pl
  have hImM : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hp ▸ hIm0
  -- Step 4: c.lui a3, 0x2
  obtain ⟨m5, hs4, hb5, hv5⟩ := step_imClui2 m4 s4 e.base 0x0c (Or.inl rfl) mh_0c hb4 hv4 hPlM hImM hs4_pc
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 imClui2 := ⟨_, rfl⟩
  rw [← hs5_def] at hv5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x0e := by
    rw [hs5_def, cpuStep_imClui2, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_mem : s5.mem = m := by rw [hs5_def, cpuStep_imClui2, cpuPut_mem, cpuAdvance_mem, hs4_mem]
  have hs5_pl : CodePlaced .mainnet e.base s5.mem := by rw [hs5_mem, ← hs4_mem]; exact hPlM
  have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (slotsPerHistoricalRoot .mainnet) := by
    rw [hs5_def, cpuStep_imClui2, cpuPut_reg_eq _ (by decide)]; decide
  have hs5_16 : s5.reg 16#5 = BitVec.ofNat 64 (stateSlotVal - slotVal) := by
    rw [hs5_def, cpuStep_imClui2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_16
  have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 slotVal := by
    rw [hs5_def, cpuStep_imClui2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_14
  have hs5_10 : s5.reg 10#5 = addr a.state := by
    rw [hs5_def, cpuStep_imClui2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_10
  have hs5_12 : s5.reg 12#5 = addr a.out := by
    rw [hs5_def, cpuStep_imClui2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_12
  have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_def, cpuStep_imClui2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_1
  have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs5_def, cpuStep_imClui2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_2
  have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, hne13, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs5_def, cpuStep_imClui2, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs4_pr r hr
  -- Step 5: bltu a3, a6, 54
  obtain ⟨m6, hs5, hb6, hv6⟩ := step_iBltu .mainnet m5 s5 e.base hb5 hv5 hs5_pl hImM (by rw [hs5_pc])
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 iBltu := ⟨_, rfl⟩
  rw [← hs6_def] at hv6
  let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 imClui2, none⟩
  let ev5 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iBltu, none⟩
  have hCond2 : ((s5.reg 13#5).toNat < (s5.reg 16#5).toNat) ↔
      (slotsPerHistoricalRoot .mainnet < stateSlotVal - slotVal) := by
    rw [hs5_13, hs5_16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : slotsPerHistoricalRoot .mainnet < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : stateSlotVal - slotVal < 2 ^ 64)]
  have hR6 : Contract.dataBytes e false [ev0, ev1, ev2, ev3, ev4, ev5] =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change Contract.dataBytes e false ([ev0, ev1, ev2] ++ [ev3, ev4, ev5]) = _
    rw [dataBytes_append, hR3]
    have hnil : Contract.dataBytes e false [ev3, ev4, ev5] = [] := by
      simp [Contract.dataBytes, ev3, ev4, ev5, dataAccessesAt]
    rw [hnil, List.append_nil]
  have hW6 : Contract.dataBytes e true [ev0, ev1, ev2, ev3, ev4, ev5] = [] := by
    change Contract.dataBytes e true ([ev0, ev1, ev2] ++ [ev3, ev4, ev5]) = []
    rw [dataBytes_append, hW3]
    simp [Contract.dataBytes, ev3, ev4, ev5, dataAccessesAt]
  have hC6 : Contract.calls e [ev0, ev1, ev2, ev3, ev4, ev5] = [] := by
    change Contract.calls e ([ev0, ev1, ev2] ++ [ev3, ev4, ev5]) = []
    rw [calls_append, hC3]
    simp [Contract.calls, ev3, ev4, ev5, imClui2, iBltu]
  have hSp6 : ∀ evItem ∈ [ev0, ev1, ev2, ev3, ev4, ev5], evItem.sp = e.cpu.reg 2#5 := by
    intro evItem hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with heq | heq | heq | heq | heq | heq
    · rw [heq]; exact hSp3 ev0 (by simp)
    · rw [heq]; exact hSp3 ev1 (by simp)
    · rw [heq]; exact hSp3 ev2 (by simp)
    · rw [heq]; exact hs3_2
    · rw [heq]; exact hs4_2
    · rw [heq]; exact hs5_2
  have hWalk6 : ∀ mf f tail, SailWalk e.canRead m6 s6 mf f tail →
      SailWalk e.canRead e.sail e.cpu mf f ([ev0, ev1, ev2, ev3, ev4, ev5] ++ tail) := by
    intro mf f tail hTail
    dsimp only [SailWalk] at hTail ⊢
    exact hWalk3 mf f ([ev3, ev4, ev5] ++ tail)
      (GenericSailWalk.step rfl hs3 hs4_def hv4
      (GenericSailWalk.step rfl hs4 hs5_def hv5
      (GenericSailWalk.step rfl hs5 hs6_def hv6 hTail)))
  by_cases hgt : slotsPerHistoricalRoot .mainnet < stateSlotVal - slotVal
  · -- Branch 2 taken (mainnet)
    have hgt' : slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot :=
      hp ▸ hgt
    have hout : ¬inWindow m a := by unfold inWindow; omega
    have htk : (s5.reg 13#5).toNat < (s5.reg 16#5).toNat := hCond2.mpr hgt
    have hs6_eq : s6 = { s5 with pc := s5.pc + 54#64 } := by
      rw [hs6_def, cpuStep_iBltu, ite_eq_left htk]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (errOff a.preset) := by
      rw [hs6_eq, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add, hp]; rfl
    have hs6_mem : s6.mem = m := by rw [hs6_eq, hs5_mem]
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq]; exact hs5_2
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_eq]; exact hs5_pr r hr
    have hlt' : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset) := hlt
    exact finish_err_branch e m a hImgCopy hAdm hSlFits hStateSlotFit hout
      m6 s6 hb6 hv6 hs6_pc hs6_mem hs6_1 hs6_2 hs6_pr
      [ev0, ev1, ev2, ev3, ev4, ev5] hWalk6 hSp6 hR6 hW6 hC6 8 rfl
      (by unfold stepBound; cases a.preset <;> decide) (by simp [hlt', hgt']) (by simp [hlt', hgt'])
  · -- Branch 3: OK path (mainnet)
    have hntk : ¬((s5.reg 13#5).toNat < (s5.reg 16#5).toNat) := by rw [hCond2]; exact hgt
    have hs6_eq : s6 = cpuAdvance s5 4 := by rw [hs6_def, cpuStep_iBltu, ite_eq_right hntk]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x12 := by
      rw [hs6_eq]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = m := by rw [hs6_eq, cpuAdvance_mem, hs5_mem]
    have hs6_pl : CodePlaced .mainnet e.base s6.mem := by rw [hs6_mem, ← hs5_mem]; exact hs5_pl
    have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 slotVal := by rw [hs6_eq, cpuAdvance_reg]; exact hs5_14
    have hs6_10 : s6.reg 10#5 = addr a.state := by rw [hs6_eq, cpuAdvance_reg]; exact hs5_10
    have hs6_12 : s6.reg 12#5 = addr a.out := by rw [hs6_eq, cpuAdvance_reg]; exact hs5_12
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq, cpuAdvance_reg]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq, cpuAdvance_reg]; exact hs5_2
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_eq, cpuAdvance_reg]; exact hs5_pr r hr
    -- Step 6: c.lui a3, 0x2
    obtain ⟨m7, hs6, hb7, hv7⟩ := step_imClui2 m6 s6 e.base 0x12 (Or.inr rfl) mh_12 hb6 hv6 hs6_pl hImM hs6_pc
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 imClui2 := ⟨_, rfl⟩
    rw [← hs7_def] at hv7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x14 := by
      rw [hs7_def, cpuStep_imClui2, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = m := by rw [hs7_def, cpuStep_imClui2, cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_pl : CodePlaced .mainnet e.base s7.mem := by rw [hs7_mem, ← hs6_mem]; exact hs6_pl
    have hs7_13 : s7.reg 13#5 = 0x2000#64 := by rw [hs7_def, cpuStep_imClui2, cpuPut_reg_eq _ (by decide)]
    have hs7_14 : s7.reg 14#5 = BitVec.ofNat 64 slotVal := by
      rw [hs7_def, cpuStep_imClui2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_14
    have hs7_10 : s7.reg 10#5 = addr a.state := by
      rw [hs7_def, cpuStep_imClui2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_10
    have hs7_12 : s7.reg 12#5 = addr a.out := by
      rw [hs7_def, cpuStep_imClui2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_12
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs7_def, cpuStep_imClui2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs7_def, cpuStep_imClui2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_2
    have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, hne13, _, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs7_def, cpuStep_imClui2, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs6_pr r hr
    -- Step 7: c.addi a3, -1
    obtain ⟨m8, hs7, hb8, hv8⟩ := step_imCaddiM1 m7 s7 e.base hb7 hv7 hs7_pl hImM hs7_pc
    obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 imCaddiM1 := ⟨_, rfl⟩
    rw [← hs8_def] at hv8
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x16 := by
      rw [hs8_def, cpuStep_imCaddiM1, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
    have hs8_mem : s8.mem = m := by rw [hs8_def, cpuStep_imCaddiM1, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have hs8_pl : CodePlaced .mainnet e.base s8.mem := by rw [hs8_mem, ← hs7_mem]; exact hs7_pl
    have hs8_13 : s8.reg 13#5 = 0x1fff#64 := by
      rw [hs8_def, cpuStep_imCaddiM1, cpuPut_reg_eq _ (by decide), hs7_13]; decide
    have hs8_14 : s8.reg 14#5 = BitVec.ofNat 64 slotVal := by
      rw [hs8_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_14
    have hs8_10 : s8.reg 10#5 = addr a.state := by
      rw [hs8_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_10
    have hs8_12 : s8.reg 12#5 = addr a.out := by
      rw [hs8_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_12
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs8_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_1
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs8_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_2
    have hs8_pr : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, hne13, _, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs8_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs7_pr r hr
    -- Step 8: c.and a4, a3
    obtain ⟨m9, hs8, hb9, hv9⟩ := step_iCand .mainnet m8 s8 e.base hb8 hv8 hs8_pl hImM hs8_pc
    obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cpuStep s8 iCand := ⟨_, rfl⟩
    rw [← hs9_def] at hv9
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x18 := by
      rw [hs9_def, cpuStep_iCand, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc]; rfl
    have hs9_mem : s9.mem = m := by rw [hs9_def, cpuStep_iCand, cpuPut_mem, cpuAdvance_mem, hs8_mem]
    have hs9_pl : CodePlaced .mainnet e.base s9.mem := by rw [hs9_mem, ← hs8_mem]; exact hs8_pl
    let idx := slotVal % slotsPerHistoricalRoot .mainnet
    have hs9_14 : s9.reg 14#5 = BitVec.ofNat 64 idx := by
      rw [hs9_def, cpuStep_iCand, cpuPut_reg_eq _ (by decide), hs8_14, hs8_13]
      exact mask_mod_eq slotVal .mainnet hSlotLt
    have hs9_10 : s9.reg 10#5 = addr a.state := by
      rw [hs9_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_10
    have hs9_12 : s9.reg 12#5 = addr a.out := by
      rw [hs9_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_12
    have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs9_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_1
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs9_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_2
    have hs9_pr : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne14, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs9_def, cpuStep_iCand, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs8_pr r hr
    -- Step 9: addi a5, a0, 0xb8
    obtain ⟨m10, hs9, hb10, hv10⟩ := step_iAddiB8 .mainnet m9 s9 e.base hb9 hv9 hs9_pl hImM hs9_pc
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = cpuStep s9 iAddiB8 := ⟨_, rfl⟩
    rw [← hs10_def] at hv10
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x1c := by
      rw [hs10_def, cpuStep_iAddiB8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs9_pc, BitVec.add_assoc]; rfl
    have hs10_mem : s10.mem = m := by rw [hs10_def, cpuStep_iAddiB8, cpuPut_mem, cpuAdvance_mem, hs9_mem]
    have hs10_pl : CodePlaced .mainnet e.base s10.mem := by rw [hs10_mem, ← hs9_mem]; exact hs9_pl
    have hs10_15 : s10.reg 15#5 = addr (a.state + beaconStateBlockRootsOffset) := by
      rw [hs10_def, cpuStep_iAddiB8, cpuPut_reg_eq _ (by decide), hs9_10]
      have := (block_bounds .mainnet).1
      have hSFitsM : Fits a.state (beaconStateMinBytes .mainnet) := hp ▸ hSFits
      exact addr_add_nat a.state beaconStateBlockRootsOffset (by unfold Fits at hSFitsM; omega)
    have hs10_14 : s10.reg 14#5 = BitVec.ofNat 64 idx := by
      rw [hs10_def, cpuStep_iAddiB8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_14
    have hs10_12 : s10.reg 12#5 = addr a.out := by
      rw [hs10_def, cpuStep_iAddiB8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_12
    have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs10_def, cpuStep_iAddiB8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_1
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs10_def, cpuStep_iAddiB8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_2
    have hs10_pr : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, hne15, _, _⟩ := lp64d_preserved_ne hr
      rw [hs10_def, cpuStep_iAddiB8, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs9_pr r hr
    -- Step 10: c.slli a4, 5
    obtain ⟨m11, hs10, hb11, hv11⟩ := step_iCslli5 .mainnet m10 s10 e.base hb10 hv10 hs10_pl hImM hs10_pc
    obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = cpuStep s10 iCslli5 := ⟨_, rfl⟩
    rw [← hs11_def] at hv11
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x1e := by
      rw [hs11_def, cpuStep_iCslli5, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs10_pc, BitVec.add_assoc]; rfl
    have hs11_mem : s11.mem = m := by rw [hs11_def, cpuStep_iCslli5, cpuPut_mem, cpuAdvance_mem, hs10_mem]
    have hs11_pl : CodePlaced .mainnet e.base s11.mem := by rw [hs11_mem, ← hs10_mem]; exact hs10_pl
    have hidx_lt : idx < slotsPerHistoricalRoot .mainnet := Nat.mod_lt slotVal (by decide)
    have hbbM := (block_bounds .mainnet).1
    have hSFitsM : Fits a.state (beaconStateMinBytes .mainnet) := hp ▸ hSFits
    have hmul64 : 32 * idx < 2 ^ 64 := by
      have : 32 * idx < 32 * slotsPerHistoricalRoot .mainnet := by omega
      unfold Fits at hSFitsM; omega
    have hs11_14 : s11.reg 14#5 = BitVec.ofNat 64 (32 * idx) := by
      rw [hs11_def, cpuStep_iCslli5, cpuPut_reg_eq _ (by decide), hs10_14]
      apply BitVec.eq_of_toNat_eq
      have hidx64 : idx < 2 ^ 64 := by omega
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx64,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul64]
      rw [show (2 ^ 5 : Nat) = 32 by decide, Nat.mul_comm, Nat.mod_eq_of_lt hmul64]
    have hs11_15 : s11.reg 15#5 = addr (a.state + beaconStateBlockRootsOffset) := by
      rw [hs11_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_15
    have hs11_12 : s11.reg 12#5 = addr a.out := by
      rw [hs11_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_12
    have hs11_1 : s11.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs11_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_1
    have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs11_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_2
    have hs11_pr : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne14, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs11_def, cpuStep_iCslli5, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs10_pr r hr
    -- Step 11: c.add a5, a4
    obtain ⟨m12, hs11, hb12, hv12⟩ := step_iCaddSrc .mainnet m11 s11 e.base hb11 hv11 hs11_pl hImM hs11_pc
    obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = cpuStep s11 iCaddSrc := ⟨_, rfl⟩
    rw [← hs12_def] at hv12
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs12_def, cpuStep_iCaddSrc, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs11_pc, BitVec.add_assoc, hp]; rfl
    have hs12_mem : s12.mem = m := by rw [hs12_def, cpuStep_iCaddSrc, cpuPut_mem, cpuAdvance_mem, hs11_mem]
    have hs12_15 : s12.reg 15#5 = addr (a.state + beaconStateBlockRootsOffset +
        32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)) := by
      rw [hs12_def, cpuStep_iCaddSrc, cpuPut_reg_eq _ (by decide), hs11_15, hs11_14, hp]
      have hsum64 : a.state + beaconStateBlockRootsOffset + 32 * idx < 2 ^ 64 := by
        unfold Fits at hSFitsM; omega
      exact addr_add_nat (a.state + beaconStateBlockRootsOffset) (32 * idx) hsum64
    have hs12_12 : s12.reg 12#5 = addr a.out := by
      rw [hs12_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_12
    have hs12_1 : s12.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs12_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_1
    have hs12_2 : s12.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs12_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_2
    have hs12_pr : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, hne15, _, _⟩ := lp64d_preserved_ne hr
      rw [hs12_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs11_pr r hr
    let ev6 : Event := ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 imClui2, none⟩
    let ev7 : Event := ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 imCaddiM1, none⟩
    let ev8 : Event := ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iCand, none⟩
    let ev9 : Event := ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iAddiB8, none⟩
    let ev10 : Event := ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iCslli5, none⟩
    let ev11 : Event := ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 iCaddSrc, none⟩
    let pfx := [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11]
    have hWalk12 : ∀ mf f tail, SailWalk e.canRead m12 s12 mf f tail →
        SailWalk e.canRead e.sail e.cpu mf f (pfx ++ tail) := by
      intro mf f tail hT'
      dsimp only [SailWalk] at hT' ⊢
      exact hWalk6 mf f ([ev6, ev7, ev8, ev9, ev10, ev11] ++ tail)
        (GenericSailWalk.step rfl hs6 hs7_def hv7
        (GenericSailWalk.step rfl hs7 hs8_def hv8
        (GenericSailWalk.step rfl hs8 hs9_def hv9
        (GenericSailWalk.step rfl hs9 hs10_def hv10
        (GenericSailWalk.step rfl hs10 hs11_def hv11
        (GenericSailWalk.step rfl hs11 hs12_def hv12 hT'))))))
    have hpfxR : Contract.dataBytes e false pfx =
        ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
      change Contract.dataBytes e false ([ev0, ev1, ev2, ev3, ev4, ev5] ++ [ev6, ev7, ev8, ev9, ev10, ev11]) = _
      rw [dataBytes_append, hR6]
      have hnil : Contract.dataBytes e false [ev6, ev7, ev8, ev9, ev10, ev11] = [] := by
        simp [Contract.dataBytes, ev6, ev7, ev8, ev9, ev10, ev11, dataAccessesAt]
      rw [hnil, List.append_nil]
    have hpfxW : Contract.dataBytes e true pfx = [] := by
      change Contract.dataBytes e true ([ev0, ev1, ev2, ev3, ev4, ev5] ++ [ev6, ev7, ev8, ev9, ev10, ev11]) = []
      rw [dataBytes_append, hW6]
      simp [Contract.dataBytes, ev6, ev7, ev8, ev9, ev10, ev11, dataAccessesAt]
    have hpfxC : Contract.calls e pfx = [] := by
      change Contract.calls e ([ev0, ev1, ev2, ev3, ev4, ev5] ++ [ev6, ev7, ev8, ev9, ev10, ev11]) = []
      rw [calls_append, hC6]
      simp [Contract.calls, ev6, ev7, ev8, ev9, ev10, ev11,
        imClui2, imCaddiM1, iCand, iAddiB8, iCslli5, iCaddSrc]
    have hpfxSp : ∀ evItem ∈ pfx, evItem.sp = e.cpu.reg 2#5 := by
      intro evItem hev; simp only [pfx, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq
      · rw [heq]; exact hSp6 ev0 (by simp)
      · rw [heq]; exact hSp6 ev1 (by simp)
      · rw [heq]; exact hSp6 ev2 (by simp)
      · rw [heq]; exact hSp6 ev3 (by simp)
      · rw [heq]; exact hSp6 ev4 (by simp)
      · rw [heq]; exact hSp6 ev5 (by simp)
      · rw [heq]; exact hs6_2
      · rw [heq]; exact hs7_2
      · rw [heq]; exact hs8_2
      · rw [heq]; exact hs9_2
      · rw [heq]; exact hs10_2
      · rw [heq]; exact hs11_2
    exact finish_ok_branch e m a hEntCopy hImgCopy hAdm hlt (hp ▸ hgt) hStateSlotFit
      m12 s12 hb12 hv12 hs12_pc hs12_mem hs12_15 hs12_12 hs12_1 hs12_2 hs12_pr
      pfx hWalk12 hpfxSp hpfxR hpfxW hpfxC (by rw [hp]; rfl) (by unfold stepBound; cases a.preset <;> decide)

private theorem eval_fn_minimal
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEntCopy : spec.entry m a) (hImgCopy : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hSFits : Fits a.state (beaconStateMinBytes a.preset))
    (hSlFits : Fits a.slot 8)
    (hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8)
    (hSlotLt : u64At m a.slot < 2 ^ 64)
    (hSSlotLt : u64At m (a.state + beaconStateSlotOffset) < 2 ^ 64)
    (hlt : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset))
    (hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (m3 m4 : SailMachine) (s3 s4 : CPU)
    (hs3 : stepScalar.run m3 = .ok (some iSub) m4)
    (hb4 : ScalarBoard m4) (hv4 : StateAgrees e.canRead m4 s4)
    (hs4_def : s4 = cpuStep s3 iSub)
    (hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0c)
    (hs4_mem : s4.mem = m) (hs4_pl : CodePlaced a.preset e.base s4.mem)
    (hs4_16 : s4.reg 16#5 = BitVec.ofNat 64 (u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot))
    (hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 (u64At m a.slot))
    (hs4_10 : s4.reg 10#5 = addr a.state)
    (hs4_12 : s4.reg 12#5 = addr a.out)
    (hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5)
    (hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5)
    (hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (ev0 ev1 ev2 : Event)
    (hWalk3 : ∀ mf f tail, SailWalk e.canRead m3 s3 mf f tail →
      SailWalk e.canRead e.sail e.cpu mf f ([ev0, ev1, ev2] ++ tail))
    (hR3 : Contract.dataBytes e false [ev0, ev1, ev2] =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e))
    (hW3 : Contract.dataBytes e true [ev0, ev1, ev2] = [])
    (hC3 : Contract.calls e [ev0, ev1, ev2] = [])
    (hSp3 : ∀ ev ∈ [ev0, ev1, ev2], ev.sp = e.cpu.reg 2#5)
    (hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5)
    (hp : a.preset = .minimal) :
    EvalPost e m a := by
  let slotVal := u64At m a.slot
  let stateSlotVal := u64At m (a.state + beaconStateSlotOffset)
  let ev3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iSub, none⟩
  have hPlN : CodePlaced .minimal e.base s4.mem := hp ▸ hs4_pl
  have hImN : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hp ▸ hIm0
  -- Step 4: addi a3, zero, 64
  obtain ⟨m5, hs4, hb5, hv5⟩ := step_inAddi40 m4 s4 e.base hb4 hv4 hPlN hImN hs4_pc
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 inAddi40 := ⟨_, rfl⟩
  rw [← hs5_def] at hv5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x10 := by
    rw [hs5_def, cpuStep_inAddi40, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_mem : s5.mem = m := by rw [hs5_def, cpuStep_inAddi40, cpuPut_mem, cpuAdvance_mem, hs4_mem]
  have hs5_pl : CodePlaced .minimal e.base s5.mem := by rw [hs5_mem, ← hs4_mem]; exact hPlN
  have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (slotsPerHistoricalRoot .minimal) := by
    rw [hs5_def, cpuStep_inAddi40, cpuPut_reg_eq _ (by decide), show s4.reg 0#5 = 0#64 from by simp [CPU.reg]]
    decide
  have hs5_16 : s5.reg 16#5 = BitVec.ofNat 64 (stateSlotVal - slotVal) := by
    rw [hs5_def, cpuStep_inAddi40, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_16
  have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 slotVal := by
    rw [hs5_def, cpuStep_inAddi40, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_14
  have hs5_10 : s5.reg 10#5 = addr a.state := by
    rw [hs5_def, cpuStep_inAddi40, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_10
  have hs5_12 : s5.reg 12#5 = addr a.out := by
    rw [hs5_def, cpuStep_inAddi40, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_12
  have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_def, cpuStep_inAddi40, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_1
  have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs5_def, cpuStep_inAddi40, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_2
  have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, hne13, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs5_def, cpuStep_inAddi40, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs4_pr r hr
  -- Step 5: bltu a3, a6, 54
  obtain ⟨m6, hs5, hb6, hv6⟩ := step_iBltu .minimal m5 s5 e.base hb5 hv5 hs5_pl hImN (by rw [hs5_pc])
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 iBltu := ⟨_, rfl⟩
  rw [← hs6_def] at hv6
  let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 inAddi40, none⟩
  let ev5 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iBltu, none⟩
  have hCond2 : ((s5.reg 13#5).toNat < (s5.reg 16#5).toNat) ↔
      (slotsPerHistoricalRoot .minimal < stateSlotVal - slotVal) := by
    rw [hs5_13, hs5_16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : slotsPerHistoricalRoot .minimal < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : stateSlotVal - slotVal < 2 ^ 64)]
  have hR6 : Contract.dataBytes e false [ev0, ev1, ev2, ev3, ev4, ev5] =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change Contract.dataBytes e false ([ev0, ev1, ev2] ++ [ev3, ev4, ev5]) = _
    rw [dataBytes_append, hR3]
    have hnil : Contract.dataBytes e false [ev3, ev4, ev5] = [] := by
      simp [Contract.dataBytes, ev3, ev4, ev5, dataAccessesAt]
    rw [hnil, List.append_nil]
  have hW6 : Contract.dataBytes e true [ev0, ev1, ev2, ev3, ev4, ev5] = [] := by
    change Contract.dataBytes e true ([ev0, ev1, ev2] ++ [ev3, ev4, ev5]) = []
    rw [dataBytes_append, hW3]
    simp [Contract.dataBytes, ev3, ev4, ev5, dataAccessesAt]
  have hC6 : Contract.calls e [ev0, ev1, ev2, ev3, ev4, ev5] = [] := by
    change Contract.calls e ([ev0, ev1, ev2] ++ [ev3, ev4, ev5]) = []
    rw [calls_append, hC3]
    simp [Contract.calls, ev3, ev4, ev5, inAddi40, iBltu]
  have hSp6 : ∀ evItem ∈ [ev0, ev1, ev2, ev3, ev4, ev5], evItem.sp = e.cpu.reg 2#5 := by
    intro evItem hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with heq | heq | heq | heq | heq | heq
    · rw [heq]; exact hSp3 ev0 (by simp)
    · rw [heq]; exact hSp3 ev1 (by simp)
    · rw [heq]; exact hSp3 ev2 (by simp)
    · rw [heq]; exact hs3_2
    · rw [heq]; exact hs4_2
    · rw [heq]; exact hs5_2
  have hWalk6 : ∀ mf f tail, SailWalk e.canRead m6 s6 mf f tail →
      SailWalk e.canRead e.sail e.cpu mf f ([ev0, ev1, ev2, ev3, ev4, ev5] ++ tail) := by
    intro mf f tail hTail
    dsimp only [SailWalk] at hTail ⊢
    exact hWalk3 mf f ([ev3, ev4, ev5] ++ tail)
      (GenericSailWalk.step rfl hs3 hs4_def hv4
      (GenericSailWalk.step rfl hs4 hs5_def hv5
      (GenericSailWalk.step rfl hs5 hs6_def hv6 hTail)))
  by_cases hgt : slotsPerHistoricalRoot .minimal < stateSlotVal - slotVal
  · -- Branch 2 taken (minimal)
    have hgt' : slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot :=
      hp ▸ hgt
    have hout : ¬inWindow m a := by unfold inWindow; omega
    have htk : (s5.reg 13#5).toNat < (s5.reg 16#5).toNat := hCond2.mpr hgt
    have hs6_eq : s6 = { s5 with pc := s5.pc + 54#64 } := by
      rw [hs6_def, cpuStep_iBltu, ite_eq_left htk]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (errOff a.preset) := by
      rw [hs6_eq, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add, hp]; rfl
    have hs6_mem : s6.mem = m := by rw [hs6_eq, hs5_mem]
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq]; exact hs5_2
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_eq]; exact hs5_pr r hr
    have hlt' : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset) := hlt
    exact finish_err_branch e m a hImgCopy hAdm hSlFits hStateSlotFit hout
      m6 s6 hb6 hv6 hs6_pc hs6_mem hs6_1 hs6_2 hs6_pr
      [ev0, ev1, ev2, ev3, ev4, ev5] hWalk6 hSp6 hR6 hW6 hC6 8 rfl
      (by unfold stepBound; cases a.preset <;> decide) (by simp [hlt', hgt']) (by simp [hlt', hgt'])
  · -- Branch 3: OK path (minimal)
    have hntk : ¬((s5.reg 13#5).toNat < (s5.reg 16#5).toNat) := by rw [hCond2]; exact hgt
    have hs6_eq : s6 = cpuAdvance s5 4 := by rw [hs6_def, cpuStep_iBltu, ite_eq_right hntk]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x14 := by
      rw [hs6_eq]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = m := by rw [hs6_eq, cpuAdvance_mem, hs5_mem]
    have hs6_pl : CodePlaced .minimal e.base s6.mem := by rw [hs6_mem, ← hs5_mem]; exact hs5_pl
    have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 slotVal := by rw [hs6_eq, cpuAdvance_reg]; exact hs5_14
    have hs6_10 : s6.reg 10#5 = addr a.state := by rw [hs6_eq, cpuAdvance_reg]; exact hs5_10
    have hs6_12 : s6.reg 12#5 = addr a.out := by rw [hs6_eq, cpuAdvance_reg]; exact hs5_12
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq, cpuAdvance_reg]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq, cpuAdvance_reg]; exact hs5_2
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_eq, cpuAdvance_reg]; exact hs5_pr r hr
    -- Step 6: addi a3, zero, 63
    obtain ⟨m7, hs6, hb7, hv7⟩ := step_inAddi3f m6 s6 e.base hb6 hv6 hs6_pl hImN hs6_pc
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 inAddi3f := ⟨_, rfl⟩
    rw [← hs7_def] at hv7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x18 := by
      rw [hs7_def, cpuStep_inAddi3f, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = m := by rw [hs7_def, cpuStep_inAddi3f, cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_pl : CodePlaced .minimal e.base s7.mem := by rw [hs7_mem, ← hs6_mem]; exact hs6_pl
    have hs7_13 : s7.reg 13#5 = 0x3f#64 := by
      rw [hs7_def, cpuStep_inAddi3f, cpuPut_reg_eq _ (by decide), show s6.reg 0#5 = 0#64 from by simp [CPU.reg]]; decide
    have hs7_14 : s7.reg 14#5 = BitVec.ofNat 64 slotVal := by
      rw [hs7_def, cpuStep_inAddi3f, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_14
    have hs7_10 : s7.reg 10#5 = addr a.state := by
      rw [hs7_def, cpuStep_inAddi3f, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_10
    have hs7_12 : s7.reg 12#5 = addr a.out := by
      rw [hs7_def, cpuStep_inAddi3f, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_12
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs7_def, cpuStep_inAddi3f, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs7_def, cpuStep_inAddi3f, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_2
    have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, hne13, _, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs7_def, cpuStep_inAddi3f, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs6_pr r hr
    -- Step 7: c.and a4, a3
    obtain ⟨m8, hs7, hb8, hv8⟩ := step_iCand .minimal m7 s7 e.base hb7 hv7 hs7_pl hImN hs7_pc
    obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 iCand := ⟨_, rfl⟩
    rw [← hs8_def] at hv8
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1a := by
      rw [hs8_def, cpuStep_iCand, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
    have hs8_mem : s8.mem = m := by rw [hs8_def, cpuStep_iCand, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have hs8_pl : CodePlaced .minimal e.base s8.mem := by rw [hs8_mem, ← hs7_mem]; exact hs7_pl
    let idx := slotVal % slotsPerHistoricalRoot .minimal
    have hs8_14 : s8.reg 14#5 = BitVec.ofNat 64 idx := by
      rw [hs8_def, cpuStep_iCand, cpuPut_reg_eq _ (by decide), hs7_14, hs7_13]
      exact mask_mod_eq slotVal .minimal hSlotLt
    have hs8_10 : s8.reg 10#5 = addr a.state := by
      rw [hs8_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_10
    have hs8_12 : s8.reg 12#5 = addr a.out := by
      rw [hs8_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_12
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs8_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_1
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs8_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_2
    have hs8_pr : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne14, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs8_def, cpuStep_iCand, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs7_pr r hr
    -- Step 8: addi a5, a0, 0xb8
    obtain ⟨m9, hs8, hb9, hv9⟩ := step_iAddiB8 .minimal m8 s8 e.base hb8 hv8 hs8_pl hImN hs8_pc
    obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cpuStep s8 iAddiB8 := ⟨_, rfl⟩
    rw [← hs9_def] at hv9
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1e := by
      rw [hs9_def, cpuStep_iAddiB8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc]; rfl
    have hs9_mem : s9.mem = m := by rw [hs9_def, cpuStep_iAddiB8, cpuPut_mem, cpuAdvance_mem, hs8_mem]
    have hs9_pl : CodePlaced .minimal e.base s9.mem := by rw [hs9_mem, ← hs8_mem]; exact hs8_pl
    have hs9_15 : s9.reg 15#5 = addr (a.state + beaconStateBlockRootsOffset) := by
      rw [hs9_def, cpuStep_iAddiB8, cpuPut_reg_eq _ (by decide), hs8_10]
      have := (block_bounds .minimal).1
      have hSFitsN : Fits a.state (beaconStateMinBytes .minimal) := hp ▸ hSFits
      exact addr_add_nat a.state beaconStateBlockRootsOffset (by unfold Fits at hSFitsN; omega)
    have hs9_14 : s9.reg 14#5 = BitVec.ofNat 64 idx := by
      rw [hs9_def, cpuStep_iAddiB8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_14
    have hs9_12 : s9.reg 12#5 = addr a.out := by
      rw [hs9_def, cpuStep_iAddiB8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_12
    have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs9_def, cpuStep_iAddiB8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_1
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs9_def, cpuStep_iAddiB8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_2
    have hs9_pr : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, hne15, _, _⟩ := lp64d_preserved_ne hr
      rw [hs9_def, cpuStep_iAddiB8, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs8_pr r hr
    -- Step 9: c.slli a4, 5
    obtain ⟨m10, hs9, hb10, hv10⟩ := step_iCslli5 .minimal m9 s9 e.base hb9 hv9 hs9_pl hImN hs9_pc
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = cpuStep s9 iCslli5 := ⟨_, rfl⟩
    rw [← hs10_def] at hv10
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x20 := by
      rw [hs10_def, cpuStep_iCslli5, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs9_pc, BitVec.add_assoc]; rfl
    have hs10_mem : s10.mem = m := by rw [hs10_def, cpuStep_iCslli5, cpuPut_mem, cpuAdvance_mem, hs9_mem]
    have hs10_pl : CodePlaced .minimal e.base s10.mem := by rw [hs10_mem, ← hs9_mem]; exact hs9_pl
    have hidx_lt : idx < slotsPerHistoricalRoot .minimal := Nat.mod_lt slotVal (by decide)
    have hbbN := (block_bounds .minimal).1
    have hSFitsN : Fits a.state (beaconStateMinBytes .minimal) := hp ▸ hSFits
    have hmul64 : 32 * idx < 2 ^ 64 := by
      have : 32 * idx < 32 * slotsPerHistoricalRoot .minimal := by omega
      unfold Fits at hSFitsN; omega
    have hs10_14 : s10.reg 14#5 = BitVec.ofNat 64 (32 * idx) := by
      rw [hs10_def, cpuStep_iCslli5, cpuPut_reg_eq _ (by decide), hs9_14]
      apply BitVec.eq_of_toNat_eq
      have hidx64 : idx < 2 ^ 64 := by omega
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx64,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul64]
      rw [show (2 ^ 5 : Nat) = 32 by decide, Nat.mul_comm, Nat.mod_eq_of_lt hmul64]
    have hs10_15 : s10.reg 15#5 = addr (a.state + beaconStateBlockRootsOffset) := by
      rw [hs10_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_15
    have hs10_12 : s10.reg 12#5 = addr a.out := by
      rw [hs10_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_12
    have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs10_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_1
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs10_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_2
    have hs10_pr : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, hne14, _, _, _⟩ := lp64d_preserved_ne hr
      rw [hs10_def, cpuStep_iCslli5, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs9_pr r hr
    -- Step 10: c.add a5, a4
    obtain ⟨m11, hs10, hb11, hv11⟩ := step_iCaddSrc .minimal m10 s10 e.base hb10 hv10 hs10_pl hImN hs10_pc
    obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = cpuStep s10 iCaddSrc := ⟨_, rfl⟩
    rw [← hs11_def] at hv11
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs11_def, cpuStep_iCaddSrc, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs10_pc, BitVec.add_assoc, hp]; rfl
    have hs11_mem : s11.mem = m := by rw [hs11_def, cpuStep_iCaddSrc, cpuPut_mem, cpuAdvance_mem, hs10_mem]
    have hs11_15 : s11.reg 15#5 = addr (a.state + beaconStateBlockRootsOffset +
        32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset)) := by
      rw [hs11_def, cpuStep_iCaddSrc, cpuPut_reg_eq _ (by decide), hs10_15, hs10_14, hp]
      have hsum64 : a.state + beaconStateBlockRootsOffset + 32 * idx < 2 ^ 64 := by
        unfold Fits at hSFitsN; omega
      exact addr_add_nat (a.state + beaconStateBlockRootsOffset) (32 * idx) hsum64
    have hs11_12 : s11.reg 12#5 = addr a.out := by
      rw [hs11_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_12
    have hs11_1 : s11.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs11_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_1
    have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs11_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_2
    have hs11_pr : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, hne15, _, _⟩ := lp64d_preserved_ne hr
      rw [hs11_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs10_pr r hr
    let ev6 : Event := ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 inAddi3f, none⟩
    let ev7 : Event := ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iCand, none⟩
    let ev8 : Event := ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iAddiB8, none⟩
    let ev9 : Event := ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iCslli5, none⟩
    let ev10 : Event := ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 iCaddSrc, none⟩
    let pfx := [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10]
    have hWalk11 : ∀ mf f tail, SailWalk e.canRead m11 s11 mf f tail →
        SailWalk e.canRead e.sail e.cpu mf f (pfx ++ tail) := by
      intro mf f tail hT'
      dsimp only [SailWalk] at hT' ⊢
      exact hWalk6 mf f ([ev6, ev7, ev8, ev9, ev10] ++ tail)
        (GenericSailWalk.step rfl hs6 hs7_def hv7
        (GenericSailWalk.step rfl hs7 hs8_def hv8
        (GenericSailWalk.step rfl hs8 hs9_def hv9
        (GenericSailWalk.step rfl hs9 hs10_def hv10
        (GenericSailWalk.step rfl hs10 hs11_def hv11 hT')))))
    have hpfxR : Contract.dataBytes e false pfx =
        ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
      change Contract.dataBytes e false ([ev0, ev1, ev2, ev3, ev4, ev5] ++ [ev6, ev7, ev8, ev9, ev10]) = _
      rw [dataBytes_append, hR6]
      have hnil : Contract.dataBytes e false [ev6, ev7, ev8, ev9, ev10] = [] := by
        simp [Contract.dataBytes, ev6, ev7, ev8, ev9, ev10, dataAccessesAt]
      rw [hnil, List.append_nil]
    have hpfxW : Contract.dataBytes e true pfx = [] := by
      change Contract.dataBytes e true ([ev0, ev1, ev2, ev3, ev4, ev5] ++ [ev6, ev7, ev8, ev9, ev10]) = []
      rw [dataBytes_append, hW6]
      simp [Contract.dataBytes, ev6, ev7, ev8, ev9, ev10, dataAccessesAt]
    have hpfxC : Contract.calls e pfx = [] := by
      change Contract.calls e ([ev0, ev1, ev2, ev3, ev4, ev5] ++ [ev6, ev7, ev8, ev9, ev10]) = []
      rw [calls_append, hC6]
      simp [Contract.calls, ev6, ev7, ev8, ev9, ev10,
        inAddi3f, iCand, iAddiB8, iCslli5, iCaddSrc]
    have hpfxSp : ∀ evItem ∈ pfx, evItem.sp = e.cpu.reg 2#5 := by
      intro evItem hev; simp only [pfx, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq
      · rw [heq]; exact hSp6 ev0 (by simp)
      · rw [heq]; exact hSp6 ev1 (by simp)
      · rw [heq]; exact hSp6 ev2 (by simp)
      · rw [heq]; exact hSp6 ev3 (by simp)
      · rw [heq]; exact hSp6 ev4 (by simp)
      · rw [heq]; exact hSp6 ev5 (by simp)
      · rw [heq]; exact hs6_2
      · rw [heq]; exact hs7_2
      · rw [heq]; exact hs8_2
      · rw [heq]; exact hs9_2
      · rw [heq]; exact hs10_2
    exact finish_ok_branch e m a hEntCopy hImgCopy hAdm hlt (hp ▸ hgt) hStateSlotFit
      m11 s11 hb11 hv11 hs11_pc hs11_mem hs11_15 hs11_12 hs11_1 hs11_2 hs11_pr
      pfx hWalk11 hpfxSp hpfxR hpfxW hpfxC (by rw [hp]; rfl) (by unfold stepBound; cases a.preset <;> decide)

private theorem eval_fn_cont
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEntCopy : spec.entry m a) (hImgCopy : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hSFits : Fits a.state (beaconStateMinBytes a.preset))
    (hSlFits : Fits a.slot 8)
    (hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8)
    (hSlotLt : u64At m a.slot < 2 ^ 64)
    (hSSlotLt : u64At m (a.state + beaconStateSlotOffset) < 2 ^ 64)
    (hlt : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset))
    (hMem0 : e.cpu.mem = m) (hPl0 : CodePlaced a.preset e.base e.cpu.mem)
    (hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true)
    (m2 m3 : SailMachine) (s2 s3 : CPU)
    (_hs2 : stepScalar.run m2 = .ok (some (match a.preset with | .mainnet => imBgeu | .minimal => inBgeu)) m3)
    (hb3 : ScalarBoard m3) (hv3 : StateAgrees e.canRead m3 s3)
    (hs3_def : s3 = cpuStep s2 (match a.preset with | .mainnet => imBgeu | .minimal => inBgeu))
    (hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4) (hs2_mem : s2.mem = m)
    (hs2_15 : s2.reg 15#5 = BitVec.ofNat 64 (u64At m (a.state + beaconStateSlotOffset)))
    (hs2_14 : s2.reg 14#5 = BitVec.ofNat 64 (u64At m a.slot))
    (hs2_10 : s2.reg 10#5 = addr a.state) (hs2_12 : s2.reg 12#5 = addr a.out)
    (hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5) (hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5)
    (hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hCond1 : ((s2.reg 15#5).toNat ≤ (s2.reg 14#5).toNat) ↔ (u64At m (a.state + beaconStateSlotOffset) ≤ u64At m a.slot))
    (ev0 ev1 ev2 : Event)
    (hWalk3 : ∀ mf f tail, SailWalk e.canRead m3 s3 mf f tail →
      SailWalk e.canRead e.sail e.cpu mf f ([ev0, ev1, ev2] ++ tail))
    (hR3 : Contract.dataBytes e false [ev0, ev1, ev2] =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e))
    (hW3 : Contract.dataBytes e true [ev0, ev1, ev2] = [])
    (hC3 : Contract.calls e [ev0, ev1, ev2] = [])
    (hSp3 : ∀ ev ∈ [ev0, ev1, ev2], ev.sp = e.cpu.reg 2#5) :
    EvalPost e m a := by
  let slotVal := u64At m a.slot
  let stateSlotVal := u64At m (a.state + beaconStateSlotOffset)
  let iBgeu := match a.preset with | .mainnet => imBgeu | .minimal => inBgeu
  have hnot1 : ¬((s2.reg 15#5).toNat ≤ (s2.reg 14#5).toNat) := by rw [hCond1]; omega
  have hs3_eq : s3 = cpuAdvance s2 4 := by
    rw [hs3_def]; cases a.preset
    · simp only [cpuStep_imBgeu, ite_eq_right hnot1]
    · simp only [cpuStep_inBgeu, ite_eq_right hnot1]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs3_eq]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_mem : s3.mem = m := by rw [hs3_eq, cpuAdvance_mem, hs2_mem]
  have hs3_pl : CodePlaced a.preset e.base s3.mem := by rw [hs3_mem, ← hMem0]; exact hPl0
  have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 slotVal := by rw [hs3_eq, cpuAdvance_reg]; exact hs2_14
  have hs3_15 : s3.reg 15#5 = BitVec.ofNat 64 stateSlotVal := by rw [hs3_eq, cpuAdvance_reg]; exact hs2_15
  have hs3_10 : s3.reg 10#5 = addr a.state := by rw [hs3_eq, cpuAdvance_reg]; exact hs2_10
  have hs3_12 : s3.reg 12#5 = addr a.out := by rw [hs3_eq, cpuAdvance_reg]; exact hs2_12
  have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuAdvance_reg]; exact hs2_1
  have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuAdvance_reg]; exact hs2_2
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_eq, cpuAdvance_reg]; exact hs2_pr r hr
  -- Step 3: sub a6, a5, a4
  obtain ⟨m4, hs3, hb4, hv4⟩ := step_iSub a.preset m3 s3 e.base hb3 hv3 hs3_pl hIm0 hs3_pc
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 iSub := ⟨_, rfl⟩
  rw [← hs4_def] at hv4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0c := by
    rw [hs4_def, cpuStep_iSub, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
  have hs4_mem : s4.mem = m := by rw [hs4_def, cpuStep_iSub, cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_pl : CodePlaced a.preset e.base s4.mem := by rw [hs4_mem, ← hMem0]; exact hPl0
  have hs4_16 : s4.reg 16#5 = BitVec.ofNat 64 (stateSlotVal - slotVal) := by
    rw [hs4_def, cpuStep_iSub, cpuPut_reg_eq _ (by decide), hs3_15, hs3_14]
    apply BitVec.eq_of_toNat_eq
    have hle : BitVec.ofNat 64 slotVal ≤ BitVec.ofNat 64 stateSlotVal := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hSlotLt, Nat.mod_eq_of_lt hSSlotLt]; omega
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hSlotLt, Nat.mod_eq_of_lt hSSlotLt,
      Nat.mod_eq_of_lt (by omega : stateSlotVal - slotVal < 2 ^ 64)]
  have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 slotVal := by
    rw [hs4_def, cpuStep_iSub, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_14
  have hs4_10 : s4.reg 10#5 = addr a.state := by
    rw [hs4_def, cpuStep_iSub, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_10
  have hs4_12 : s4.reg 12#5 = addr a.out := by
    rw [hs4_def, cpuStep_iSub, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_12
  have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_def, cpuStep_iSub, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_1
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs4_def, cpuStep_iSub, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_2
  have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, hne16, _⟩ := lp64d_preserved_ne hr
    rw [hs4_def, cpuStep_iSub, cpuPut_reg_ne _ h0 hne16, cpuAdvance_reg]; exact hs3_pr r hr
  cases hp : a.preset
  · exact eval_fn_mainnet e m a hEntCopy hImgCopy hAdm hSFits hSlFits hStateSlotFit hSlotLt hSSlotLt hlt hIm0
      m3 m4 s3 s4 hs3 hb4 hv4 hs4_def hs4_pc hs4_mem hs4_pl hs4_16 hs4_14 hs4_10 hs4_12 hs4_1 hs4_2 hs4_pr
      ev0 ev1 ev2 hWalk3 hR3 hW3 hC3 hSp3 hs3_2 hp
  · exact eval_fn_minimal e m a hEntCopy hImgCopy hAdm hSFits hSlFits hStateSlotFit hSlotLt hSSlotLt hlt hIm0
      m3 m4 s3 s4 hs3 hb4 hv4 hs4_def hs4_pc hs4_mem hs4_pl hs4_16 hs4_14 hs4_10 hs4_12 hs4_1 hs4_2 hs4_pr
      ev0 ev1 ev2 hWalk3 hR3 hW3 hC3 hSp3 hs3_2 hp

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    EvalPost e m a := by
  have hEntCopy := hEnt
  have hImgCopy := hImg
  rcases hImg with ⟨_hText, hEntOff, hViewProp, hBoardProp, hPlacedProp, hImgProp, _hExecRun⟩
  have hBoard0 : ScalarBoard e.sail := (hBoardProp ▸ hAdm.board).1
  have hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := (hBoardProp ▸ hAdm.board).2
  have hView0 : StateAgrees e.canRead e.sail e.cpu := hViewProp ▸ hAdm.view
  have hPl0 : CodePlaced a.preset e.base e.cpu.mem := hPlacedProp ▸ hAdm.placed
  have hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hImgProp ▸ hAdm.imageRead
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hEntOff]
  have hMem0 : e.cpu.mem = m := funext hAdm.memory
  have hA0 : e.cpu.reg 10#5 = addr a.state := by simpa [argsList, addr] using hAdm.argRegs 0 (by simp [argsList])
  have hA1 : e.cpu.reg 11#5 = addr a.slot := by simpa [argsList, addr] using hAdm.argRegs 1 (by simp [argsList])
  have hA2 : e.cpu.reg 12#5 = addr a.out := by simpa [argsList, addr] using hAdm.argRegs 2 (by simp [argsList])
  obtain ⟨hSAlign, hSFits, hSlAlign, hSlFits, _, _, _, _⟩ := hEnt
  have hbb := (block_bounds a.preset).2
  have hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8 := by unfold Fits at hSFits ⊢; omega
  have hStateSlotAl : (a.state + beaconStateSlotOffset) % 8 = 0 := by
    have hb8 : beaconStateSlotOffset % 8 = 0 := by decide
    omega
  have hSlotRead : ∀ j < 8, spec.readable m a (addr a.slot + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (by simpa using addr_within_sub hSlFits (off := 0) (by omega) hj)
  have hSlotCan : ∀ j < 8, e.canRead (addr a.slot + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.readPerm _ (hSlotRead j hj)
  have hWinSlot := ramWindow_8_of_pointwise hRamAll _ hSlFits hSlotCan
  have hSpanSlot := canReadSpan_of_all _ 8 hSlotCan
  have hSSlotRead : ∀ j < 8, spec.readable m a (addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) := fun j hj => by
    apply Or.inl
    rw [addr_add_nat (a.state + beaconStateSlotOffset) j (by unfold Fits at hStateSlotFit; omega)]
    have hlt' : a.state + beaconStateSlotOffset + j < 2 ^ 64 := by unfold Fits at hStateSlotFit; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega
  have hSSlotCan : ∀ j < 8, e.canRead (addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.readPerm _ (hSSlotRead j hj)
  have hWinSSlot := ramWindow_8_of_pointwise hRamAll _ hStateSlotFit hSSlotCan
  have hSpanSSlot := canReadSpan_of_all _ 8 hSSlotCan
  let slotVal := u64At m a.slot
  let stateSlotVal := u64At m (a.state + beaconStateSlotOffset)
  have hSlotLt : slotVal < 2 ^ 64 := Mem.u64At_lt m a.slot
  have hSSlotLt : stateSlotVal < 2 ^ 64 := Mem.u64At_lt m (a.state + beaconStateSlotOffset)
  -- Step 0: c.ld a4, 0(a1)
  obtain ⟨m1, hs0, hb1, hv1⟩ :=
    step_iCldSlot a.preset e.sail e.cpu e.base a hBoard0 hView0 hPl0 hIm0 hPc0 hA1 hSlFits hSlAlign hWinSlot hSpanSlot
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu iCldSlot := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuStep_iCldSlot, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hPc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = m := by rw [hs1_def, cpuStep_iCldSlot, cpuPut_mem, cpuAdvance_mem, hMem0]
  have hs1_pl : CodePlaced a.preset e.base s1.mem := by rw [hs1_mem, ← hMem0]; exact hPl0
  have hs1_14 : s1.reg 14#5 = BitVec.ofNat 64 slotVal := by
    rw [hs1_def, cpuStep_iCldSlot, cpuPut_reg_eq _ (by decide), hMem0, hA1]
    exact read64Mem_eq_ofNat_u64At m a.slot hSlFits
  have hs1_10 : s1.reg 10#5 = addr a.state := by
    rw [hs1_def, cpuStep_iCldSlot, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0
  have hs1_12 : s1.reg 12#5 = addr a.out := by
    rw [hs1_def, cpuStep_iCldSlot, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA2
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_iCldSlot, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_iCldSlot, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, hne14, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_def, cpuStep_iCldSlot, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]
  -- Step 1: c.ld a5, 48(a0)
  obtain ⟨m2, hs1, hb2, hv2⟩ :=
    step_iCldSSlot a.preset m1 s1 e.base a hb1 hv1 hs1_pl hIm0 hs1_pc hs1_10 hStateSlotFit hStateSlotAl hWinSSlot hSpanSSlot
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 iCldSSlot := ⟨_, rfl⟩
  rw [← hs2_def] at hv2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_def, cpuStep_iCldSSlot, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = m := by rw [hs2_def, cpuStep_iCldSSlot, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_pl : CodePlaced a.preset e.base s2.mem := by rw [hs2_mem, ← hMem0]; exact hPl0
  have hs2_15 : s2.reg 15#5 = BitVec.ofNat 64 stateSlotVal := by
    rw [hs2_def, cpuStep_iCldSSlot, cpuPut_reg_eq _ (by decide), hs1_mem, hs1_10]
    change read64Mem m (addr a.state + BitVec.ofNat 64 beaconStateSlotOffset) = BitVec.ofNat 64 stateSlotVal
    rw [addr_add_nat a.state beaconStateSlotOffset (by unfold Fits at hStateSlotFit; omega)]
    exact read64Mem_eq_ofNat_u64At m (a.state + beaconStateSlotOffset) hStateSlotFit
  have hs2_14 : s2.reg 14#5 = BitVec.ofNat 64 slotVal := by
    rw [hs2_def, cpuStep_iCldSSlot, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_14
  have hs2_10 : s2.reg 10#5 = addr a.state := by
    rw [hs2_def, cpuStep_iCldSSlot, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_10
  have hs2_12 : s2.reg 12#5 = addr a.out := by
    rw [hs2_def, cpuStep_iCldSSlot, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_12
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_def, cpuStep_iCldSSlot, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_1
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_def, cpuStep_iCldSSlot, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_2
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne15, _, _⟩ := lp64d_preserved_ne hr
    rw [hs2_def, cpuStep_iCldSSlot, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs1_pr r hr
  -- Step 2: bgeu a4, a5, errOff
  have hCond1 : ((s2.reg 15#5).toNat ≤ (s2.reg 14#5).toNat) ↔ (stateSlotVal ≤ slotVal) := by
    rw [hs2_14, hs2_15, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hSlotLt, Nat.mod_eq_of_lt hSSlotLt]
  let iBgeu := match a.preset with | .mainnet => imBgeu | .minimal => inBgeu
  have hstep2 : ∃ m3, stepScalar.run m2 = .ok (some iBgeu) m3 ∧
      ScalarBoard m3 ∧ StateAgrees e.canRead m3 (cpuStep s2 iBgeu) := by
    cases hp : a.preset
    · simpa [iBgeu, hp] using step_bgeu .mainnet m2 s2 e.base hb2 hv2 (hp ▸ hs2_pl) (hp ▸ hIm0) hs2_pc
    · simpa [iBgeu, hp] using step_bgeu .minimal m2 s2 e.base hb2 hv2 (hp ▸ hs2_pl) (hp ▸ hIm0) hs2_pc
  obtain ⟨m3, hs2, hb3, hv3⟩ := hstep2
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 iBgeu := ⟨_, rfl⟩
  rw [← hs3_def] at hv3
  let ev0 : Event := ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iCldSlot, none⟩
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iCldSSlot, none⟩
  let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iBgeu, none⟩
  have hda0 : dataAccessesAt e.cpu iCldSlot = [⟨false, addr a.slot, 8⟩] := by simp [dataAccessesAt, iCldSlot, hA1]
  have hda1 : dataAccessesAt s1 iCldSSlot = [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩] := by
    simp [dataAccessesAt, iCldSSlot, hs1_10]
    exact addr_add_nat a.state beaconStateSlotOffset (by unfold Fits at hStateSlotFit; omega)
  have hda2 : dataAccessesAt s2 iBgeu = [] := by cases hp : a.preset <;> simp [iBgeu, hp, dataAccessesAt]
  have hR3 : Contract.dataBytes e false [ev0, ev1, ev2] =
      ((List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    rw [dataBytes_eq_filter]
    apply congrArg (List.filter (pubFilter e))
    simp [ev0, ev1, ev2, hda0, hda1, hda2, DataAccess.addresses]
  have hW3 : Contract.dataBytes e true [ev0, ev1, ev2] = [] := by
    simp [Contract.dataBytes, ev0, ev1, ev2, hda0, hda1, hda2]
  have hC3 : Contract.calls e [ev0, ev1, ev2] = [] := by
    simp [Contract.calls, ev0, ev1, ev2, iCldSlot, iCldSSlot]
  have hSp3 : ∀ ev ∈ [ev0, ev1, ev2], ev.sp = e.cpu.reg 2#5 := by
    intro ev hev; simp only [ev0, ev1, ev2, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · rfl
    · exact hs1_2
    · exact hs2_2
  have hWalk3 : ∀ mf f tail, SailWalk e.canRead m3 s3 mf f tail →
      SailWalk e.canRead e.sail e.cpu mf f ([ev0, ev1, ev2] ++ tail) := by
    intro mf f tail hTail
    have hr0 : instRet iCldSlot = false := rfl
    have hr1 : instRet iCldSSlot = false := rfl
    have hr2 : instRet iBgeu = false := by cases hp : a.preset <;> simp [iBgeu, hp, instRet]
    dsimp only [SailWalk] at hTail ⊢
    exact GenericSailWalk.step hr0 hs0 hs1_def hv1
      (GenericSailWalk.step hr1 hs1 hs2_def hv2
      (GenericSailWalk.step hr2 hs2 hs3_def hv3 hTail))
  by_cases hlt : slotVal < stateSlotVal
  · exact eval_fn_cont e m a hEntCopy hImgCopy hAdm hSFits hSlFits hStateSlotFit hSlotLt hSSlotLt hlt
      hMem0 hPl0 hIm0 m2 m3 s2 s3 hs2 hb3 hv3 hs3_def hs2_pc hs2_mem hs2_15 hs2_14 hs2_10 hs2_12
      hs2_1 hs2_2 hs2_pr hCond1 ev0 ev1 ev2 hWalk3 hR3 hW3 hC3 hSp3
  · -- Branch 1 taken (`stateSlotVal ≤ slotVal`)
    have hout : ¬inWindow m a := by unfold inWindow; exact fun h => hlt h.1
    have htk : (s2.reg 15#5).toNat ≤ (s2.reg 14#5).toNat := hCond1.mpr (by omega)
    have hs3_eq : s3 = { s2 with pc := s2.pc + BitVec.ofNat 64 (match a.preset with | .mainnet => 64 | .minimal => 66) } := by
      rw [hs3_def]; cases hp : a.preset
      · simp [iBgeu, hp, cpuStep_imBgeu, ite_eq_left htk]
      · simp [iBgeu, hp, cpuStep_inBgeu, ite_eq_left htk]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (errOff a.preset) := by
      rw [hs3_eq, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; cases a.preset <;> rfl
    have hs3_mem : s3.mem = m := by rw [hs3_eq, hs2_mem]
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq]; exact hs2_2
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_eq]; exact hs2_pr r hr
    have hlt' : ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) := hlt
    exact finish_err_branch e m a hImgCopy hAdm hSlFits hStateSlotFit hout
      m3 s3 hb3 hv3 hs3_pc hs3_mem hs3_1 hs3_2 hs3_pr
      [ev0, ev1, ev2] hWalk3 hSp3 hR3 hW3 hC3 5 rfl
      (by unfold stepBound; cases a.preset <;> decide) (by simp [hlt']) (by simp [hlt'])

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hImg, hAdm⟩
  have hEval := eval_fn e m a hent hImg hAdm
  dsimp only [EvalPost] at hEval
  obtain ⟨mf, f, evs, hExec, hGuar, hRet, _⟩ := hEval
  have hExec0 : e.execRun e.sail e.cpu mf f evs := hImg.2.2.2.2.2.2.symm ▸ hExec
  refine ⟨⟨⟨mf, f⟩, Contract.project e f evs, ⟨evs, hExec0, rfl⟩⟩, ?_⟩
  rintro ⟨mf', f'⟩ run ⟨evs', hExec', rfl⟩
  have hExec'' : SailWalk e.canRead e.sail e.cpu mf' f' evs' := hImg.2.2.2.2.2.2 ▸ hExec'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hExec hExec''
  exact ⟨hGuar, hRet⟩

private theorem readLE_eq_of_bytes (m₁ m₂ : Lantern.Reference.Memory) (base : Nat) :
    ∀ (w off : Nat),
      (∀ j < w, byteAt m₁ (base + off + j) = byteAt m₂ (base + off + j)) →
      readLE m₁ (base + off) w = readLE m₂ (base + off) w
  | 0, _, _ => rfl
  | w + 1, off, hb => by
    have ih := readLE_eq_of_bytes m₁ m₂ base w (off + 1) (fun j hj => by
      have h1 := hb (j + 1) (by omega)
      rwa [show base + off + (j + 1) = base + (off + 1) + j by omega] at h1)
    have h0 := hb 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [readLE, Nat.add_assoc, h0, ih]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hImg1, hAdm1⟩ ⟨hImg2, hAdm2⟩ hpub hsame hex1 hex2
  have hEval1 := eval_fn e₁ m₁ a hent1 hImg1 hAdm1
  have hEval2 := eval_fn e₂ m₂ a hent2 hImg2 hAdm2
  dsimp only [EvalPost] at hEval1 hEval2
  obtain ⟨mf1, f1', evs1', hEx1', _, _, hrds1, hwrs1, hcls1, heff1, hstp1⟩ := hEval1
  obtain ⟨mf2, f2', evs2', hEx2', _, _, hrds2, hwrs2, hcls2, heff2, hstp2⟩ := hEval2
  rcases hex1 with ⟨evs1, hEx1, rfl⟩
  rcases hex2 with ⟨evs2, hEx2, rfl⟩
  have hEx1'' : SailWalk e₁.canRead e₁.sail e₁.cpu f₁.sail f₁.cpu evs1 := hImg1.2.2.2.2.2.2 ▸ hEx1
  have hEx2'' : SailWalk e₂.canRead e₂.sail e₂.cpu f₂.sail f₂.cpu evs2 := hImg2.2.2.2.2.2.2 ▸ hEx2
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hEx1' hEx1''
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hEx2' hEx2''
  have hpf := pubFilter_eq hpub
  have hslot : u64At m₁ a.slot = u64At m₂ a.slot := by
    have hbytes : ∀ j < 8, byteAt m₁ (a.slot + 0 + j) = byteAt m₂ (a.slot + 0 + j) := fun j hj => by
      have hp : spec.readable m₁ a (addr (a.slot + 0 + j)) := Or.inr (by
        change entry m₁ a at hent1; unfold entry Fits at hent1
        have hlt : a.slot + 0 + j < 2 ^ 64 := by omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
      have hm := hsame _ hp id
      simp only [byteAt]; exact congrArg UInt8.ofBitVec hm
    have hle := readLE_eq_of_bytes m₁ m₂ a.slot 8 0 hbytes
    rw [Nat.add_zero] at hle
    dsimp only [u64At]; rw [hle]
  have hsslot : u64At m₁ (a.state + beaconStateSlotOffset) = u64At m₂ (a.state + beaconStateSlotOffset) := by
    have hbytes : ∀ j < 8, byteAt m₁ (a.state + beaconStateSlotOffset + 0 + j) = byteAt m₂ (a.state + beaconStateSlotOffset + 0 + j) := fun j hj => by
      have hp : spec.readable m₁ a (addr (a.state + beaconStateSlotOffset + 0 + j)) := Or.inl (by
        change entry m₁ a at hent1; unfold entry Fits at hent1
        have hbb := (block_bounds a.preset).2
        have hlt : a.state + beaconStateSlotOffset + 0 + j < 2 ^ 64 := by omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
      have hm := hsame _ hp id
      simp only [byteAt]; exact congrArg UInt8.ofBitVec hm
    have hle := readLE_eq_of_bytes m₁ m₂ (a.state + beaconStateSlotOffset) 8 0 hbytes
    rw [Nat.add_zero] at hle
    dsimp only [u64At]; rw [hle]
  have hwinEq : inWindow m₁ a ↔ inWindow m₂ a := by simp only [inWindow, hslot, hsslot]
  refine ⟨?_, ?_, hcls1.trans hcls2.symm, heff1.trans heff2.symm, ?_⟩
  · rw [hrds1, hrds2, hpf, hslot, hsslot]
  · simp only [hwrs1, hwrs2, hwinEq, hpf]
  · rw [hstp1, hstp2, hslot, hsslot]

namespace Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80008000#64
private def wArgs : Args := ⟨.minimal, 0x80010000, 0x80030000, 0x80040000⟩

private def wCanRead : Addr → Nat → Bool
  | p, 1 =>
      (0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000104c) ||
      (0x80010000 ≤ p.toNat ∧ p.toNat < 0x80011be8) ||
      (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008) ||
      (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040020)
  | _, _ => false

private def wCanWrite : Addr → Nat → Bool
  | p, 1 => (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040020)
  | _, _ => false

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000104a then
    rawByte .minimal (p.toNat - 0x80001000)
  else 0#8

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (rawByte .minimal n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  insertZeros (insertZeros (insertZeros (insertZeros (insertCode {} 0x80001000 74) 0x8000104a 2)
    0x80010000 0x1be8) 0x80030000 8) 0x80040000 32

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n)[k]? =
      if base ≤ k ∧ k < base + n then some (rawByte .minimal (k - base)) else m[k]?
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode, Std.ExtHashMap.getElem?_insert, insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      simp [hk, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n)[k]? =
      if base ≤ k ∧ k < base + n then some 0#8 else m[k]?
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros, Std.ExtHashMap.getElem?_insert, insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  change wInitMem[p.toNat]? = some (wRefMem p)
  simp only [wInitMem, insertZeros_get, insertCode_get]
  simp only [wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with ((hCode | hState) | hSlot) | hOut
  · have h4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 32) := by omega
    have h3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
    have h2 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x1be8) := by omega
    by_cases h74 : p.toNat < 0x8000104a
    · have h1 : ¬(0x8000104a ≤ p.toNat ∧ p.toNat < 0x8000104a + 2) := by omega
      have h0 : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 74 := by omega
      simp only [h4, h3, h2, h1, h0, and_self, ↓reduceIte]
      dsimp only [wRefMem]
      simp only [hCode.1, h74, and_self, ↓reduceDIte]
    · have h1 : 0x8000104a ≤ p.toNat ∧ p.toNat < 0x8000104a + 2 := by omega
      simp only [h4, h3, h2, h1, and_self, ↓reduceIte]
      dsimp only [wRefMem]
      simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000104a) by omega, ↓reduceDIte]
  · have h4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 32) := by omega
    have h3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
    have h2 : 0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x1be8 := hState
    simp only [h4, h3, h2, and_self, ↓reduceIte]
    dsimp only [wRefMem]
    simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000104a) by omega, ↓reduceDIte]
  · have h4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 32) := by omega
    have h3 : 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 := hSlot
    simp only [h4, h3, and_self, ↓reduceIte]
    dsimp only [wRefMem]
    simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000104a) by omega, ↓reduceDIte]
  · have h4 : 0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 32 := hOut
    simp only [h4, and_self, ↓reduceIte]
    dsimp only [wRefMem]
    simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000104a) by omega, ↓reduceDIte]

private def wRegs : Reg → Addr
  | 1#5  => 0x80002000#64
  | 2#5  => wSp
  | 10#5 => addr wArgs.state
  | 11#5 => addr wArgs.slot
  | 12#5 => addr wArgs.out
  | _    => 0#64

private def wCpu : CPU :=
  { pc := wBase, regs := wRegs, mem := wRefMem }

private def wSail : SailMachine :=
  scalarStateInit wCpu.pc wCpu.reg wInitMem

private theorem wSail_board : ScalarBoard wSail :=
  scalarStateInit_board wCpu.pc wCpu.reg wInitMem

private theorem wSail_regs : RegistersAgree wSail wCpu :=
  scalarStateInit_regsAgree wCpu wInitMem

private def wEnv : Env :=
  { sail := wSail
    cpu := wCpu
    base := wBase
    textBytes := 74
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCpu
    board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
    placed := CodePlaced .minimal wBase wCpu.mem
    imageRead := ∀ q, Within wBase.toNat (fetchTextBytes .minimal) q → wCanRead q 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨Witness.wEnv, Witness.wRefMem, Witness.wArgs, ?_, ?_⟩
  · refine ⟨by decide, by simp [Fits, beaconStateMinBytes, Witness.wArgs], by decide,
      by simp [Fits, Witness.wArgs], by decide, by simp [Fits, Witness.wArgs],
      by simp [Apart, Witness.wArgs, beaconStateMinBytes],
      by simp [Apart, Witness.wArgs]⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { board := ⟨Witness.wSail_board, fun q hq => by
          simp only [Witness.wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hq
          unfold RAMWindow
          omega⟩
        view := ⟨Witness.wSail_regs, Witness.wInitMem_get⟩
        placed := ⟨⟨by decide, by decide⟩, by decide, fun i hi => by
          change Witness.wRefMem (Witness.wBase + BitVec.ofNat 64 i) = rawByte .minimal i
          have hhi : i < 74 := hi
          have hnat : (Witness.wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
            simp only [Witness.wBase, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by decide : 0x80001000 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
          dsimp only [Witness.wRefMem]
          rw [hnat]
          split
          · simp
          · omega⟩
        imageRead := fun q hq => by
          simp only [Within, Witness.wBase, fetchTextBytes,
            show (0x80001000#64 : Addr).toNat = 0x80001000 from by decide] at hq
          simp [Witness.wCanRead]; omega
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := fun i hi => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | n + 3 => exfalso; revert hi; simp [argsList]
        argFit := fun x hx => by
          simp only [argsList, Witness.wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, CPU.reg,
            Witness.wSp] at hp
          omega
        dataApart := fun p hw hi => by
          change Within Witness.wArgs.out 32 p at hw
          simp only [Within, Contract.image, Witness.wEnv, Witness.wBase, Witness.wArgs,
            show (0x80001000#64 : Addr).toNat = 0x80001000 from by decide] at hw hi
          omega
        stackPerm := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, CPU.reg,
            Witness.wSp] at hp
          omega
        readPerm := fun p hp => by
          change Within Witness.wArgs.state (beaconStateMinBytes Witness.wArgs.preset) p ∨
            Within Witness.wArgs.slot 8 p at hp
          simp only [Within, Witness.wArgs, beaconStateMinBytes] at hp
          change Witness.wCanRead p 1 = true
          simp only [Witness.wCanRead, Bool.or_eq_true, decide_eq_true_eq]; omega
        writePerm := fun p hp => by
          change Within Witness.wArgs.out 32 p at hp
          simp only [Within, Witness.wArgs] at hp
          change Witness.wCanRead p 1 = true ∧ Witness.wCanWrite p 1 = true
          simp only [Witness.wCanRead, Witness.wCanWrite, Bool.or_eq_true, decide_eq_true_eq]; omega }

end Lantern.RISCV64.lantern_get_block_root_at_slot
end
