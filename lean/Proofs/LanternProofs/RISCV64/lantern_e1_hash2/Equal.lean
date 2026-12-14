import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_e1_hash2Image
import LanternReference.E1Hash2
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.CryptoCall

/-!
Formal `Lantern.Contract.Spec.Equal`, `PublicTrace`, and `NonVacuity` proofs for
`lantern_e1_hash2` (`docs/reference/eth1.md`, Role L0, `common`, calls `crypto_sha256`)
on RISC-V RV64GC (`LeanRV64D`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_e1_hash2

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_e1_hash2
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Reference.E1Hash2
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.CryptoCall

/-! ## Section 1: Relocated Code Image (`caller` 112B + `crypto_sha256` 1344B) -/

def codeSize : Nat := 112
def shaOffset : Nat := 112
def shaImageSize : Nat := 0x540
def textSize : Nat := 112 + 1344

set_option maxRecDepth 16384 in
private theorem sha_image_size : Crypto.RISCV64.image.size = shaImageSize := by decide

private theorem sha_code_end : Crypto.RISCV64.codeEnd = 0x416 := rfl

def rawCodeBytes : List (BitVec 8) :=
  bytes0.data.toList.map UInt8.toBitVec

private theorem rawCodeBytes_length : rawCodeBytes.length = codeSize := by decide

private def patch32 (bs : List (BitVec 8)) (off : Nat) (w : BitVec 32) : List (BitVec 8) :=
  (((bs.set off (w.extractLsb' 0 8))
    |>.set (off + 1) (w.extractLsb' 8 8))
    |>.set (off + 2) (w.extractLsb' 16 8))
    |>.set (off + 3) (w.extractLsb' 24 8)

/-- Relocated caller machine bytes:
- `0x62..0x69` (`R_RISCV_CALL_PLT` -> `crypto_sha256` at `+112`):
  `auipc ra, 0` (`0x00000097#32`) + `jalr ra, 14(ra)` (`0x00e080e7#32`). -/
def patchedCallerBytes : List (BitVec 8) :=
  let b1 := patch32 rawCodeBytes 0x62 0x00000097#32
  patch32 b1 0x66 0x00e080e7#32

private theorem patchedCallerBytes_length : patchedCallerBytes.length = codeSize := by
  simp only [patchedCallerBytes, patch32, List.length_set, rawCodeBytes_length]

def shaCodeBytes : List (BitVec 8) :=
  Crypto.RISCV64.image.toList.map UInt8.toBitVec

private theorem shaCodeBytes_length : shaCodeBytes.length = shaImageSize := by
  simp only [shaCodeBytes, List.length_map, Array.length_toList, sha_image_size]

def imageCodeBytes : List (BitVec 8) :=
  patchedCallerBytes ++ shaCodeBytes

theorem imageCodeBytes_length : imageCodeBytes.length = textSize := by
  simp only [imageCodeBytes, List.length_append, patchedCallerBytes_length, shaCodeBytes_length]
  rfl

def CodeLoaded (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  ∀ j, j < textSize → mem (base + BitVec.ofNat 64 j) = imageCodeBytes[j]!

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j => simpa using ih j (Nat.lt_of_succ_lt_succ hi)

private theorem imageCodeBytes_lt_codeSize (i : Nat) (hi : i < codeSize) :
    imageCodeBytes[i]! = patchedCallerBytes[i]! := by
  have hi_tot : i < imageCodeBytes.length := by
    rw [imageCodeBytes_length]; unfold textSize codeSize at *; omega
  have hi_c : i < patchedCallerBytes.length := by rw [patchedCallerBytes_length]; exact hi
  rw [list_getElem!_eq _ i hi_tot, list_getElem!_eq _ i hi_c]
  simp only [imageCodeBytes, List.getElem_append_left hi_c]

private theorem imageCodeBytes_sha (j : Nat) (hj : j < shaImageSize) :
    imageCodeBytes[shaOffset + j]! = Crypto.RISCV64.image[j]!.toBitVec := by
  have hpre : patchedCallerBytes.length = shaOffset := by
    rw [patchedCallerBytes_length]; rfl
  have hi_tot : shaOffset + j < (patchedCallerBytes ++ shaCodeBytes).length := by
    change shaOffset + j < imageCodeBytes.length
    rw [imageCodeBytes_length]; unfold shaOffset shaImageSize textSize at *; omega
  have hge : patchedCallerBytes.length ≤ shaOffset + j := by omega
  dsimp only [imageCodeBytes]
  rw [list_getElem!_eq _ (shaOffset + j) hi_tot]
  rw [List.getElem_append_right hge]
  simp only [hpre, Nat.add_sub_cancel_left, shaCodeBytes, List.getElem_map, Array.getElem_toList]
  have hj' : j < Crypto.RISCV64.image.size := by rw [sha_image_size]; exact hj
  rw [getElem!_pos Crypto.RISCV64.image j hj']

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem bv_ofNat_add_one (off : Nat) :
    BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) := by
  simpa using bv_ofNat_add off 1

def expectedHalfAt (off : Nat) : BitVec 16 :=
  patchedCallerBytes[off + 1]! ++ patchedCallerBytes[off]!

def expectedWordAt (off : Nat) : BitVec 32 :=
  patchedCallerBytes[off + 3]! ++ patchedCallerBytes[off + 2]! ++
    patchedCallerBytes[off + 1]! ++ patchedCallerBytes[off]!

private theorem append4_eq (b3 b2 b1 b0 : BitVec 8) :
    ((b3.append b2).append b1).append b0 = b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_toNat_eq; rfl

private theorem readValue2_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base mem) (hfit : off + 2 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt off := by
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have hc : codeSize ≤ textSize := by decide
  rw [readValue, readValue, h1,
    hload off (by omega), hload (off + 1) (by omega),
    imageCodeBytes_lt_codeSize off (by omega),
    imageCodeBytes_lt_codeSize (off + 1) (by omega)]
  rfl

private theorem readValue4_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = expectedWordAt off := by
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have h2 : base + BitVec.ofNat 64 (off + 1) + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have h3 : base + BitVec.ofNat 64 (off + 2) + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have hc : codeSize ≤ textSize := by decide
  rw [readValue, readValue, readValue, readValue, h1, h2, h3,
    hload off (by omega), hload (off + 1) (by omega),
    hload (off + 2) (by omega), hload (off + 3) (by omega),
    imageCodeBytes_lt_codeSize off (by omega),
    imageCodeBytes_lt_codeSize (off + 1) (by omega),
    imageCodeBytes_lt_codeSize (off + 2) (by omega),
    imageCodeBytes_lt_codeSize (off + 3) (by omega),
    append4_eq]
  rfl

private theorem readValue2_of_word {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt off :=
  readValue2_at hload (by omega)

/-! ## Section 2: Instruction Constants & Exact Sail Decodes -/

abbrev i00 : instruction := .Make_instruction_C (.C_ADDI16SP 0x39#6)
abbrev i02 : instruction := .Make_instruction_C (.C_SDSP (0x0c#6, .Regidx 1#5))
abbrev i04 : instruction := .Make_instruction_C (.C_SDSP (0x00#6, .Regidx 12#5))
abbrev i06 : instruction := .Make_instruction_I (.ITYPE (0x058#12, .Regidx 0#5, .Regidx 5#5, .ADDI))
abbrev i0a : instruction := .Make_instruction_C (.C_SDSP (0x01#6, .Regidx 5#5))
abbrev i0c : instruction := .Make_instruction_C (.C_LI (0x18#6, .Regidx 5#5))
abbrev i0e : instruction := .Make_instruction_C (.C_SDSP (0x02#6, .Regidx 5#5))
abbrev i10 : instruction := .Make_instruction_I (.ITYPE (0x040#12, .Regidx 0#5, .Regidx 5#5, .ADDI))
abbrev i14 : instruction := .Make_instruction_C (.C_SDSP (0x03#6, .Regidx 5#5))
abbrev i16 : instruction := .Make_instruction_I (.ITYPE (0x020#12, .Regidx 2#5, .Regidx 5#5, .ADDI))
abbrev i1a : instruction := .Make_instruction_L (.LOAD (0x000#12, .Regidx 10#5, .Regidx 16#5, false, 8))
abbrev i1e : instruction := .Make_instruction_L (.LOAD (0x008#12, .Regidx 10#5, .Regidx 17#5, false, 8))
abbrev i22 : instruction := .Make_instruction_S (.STORE (0x000#12, .Regidx 16#5, .Regidx 5#5, 8))
abbrev i26 : instruction := .Make_instruction_S (.STORE (0x008#12, .Regidx 17#5, .Regidx 5#5, 8))
abbrev i2a : instruction := .Make_instruction_L (.LOAD (0x010#12, .Regidx 10#5, .Regidx 16#5, false, 8))
abbrev i2e : instruction := .Make_instruction_L (.LOAD (0x018#12, .Regidx 10#5, .Regidx 17#5, false, 8))
abbrev i32 : instruction := .Make_instruction_S (.STORE (0x010#12, .Regidx 16#5, .Regidx 5#5, 8))
abbrev i36 : instruction := .Make_instruction_S (.STORE (0x018#12, .Regidx 17#5, .Regidx 5#5, 8))
abbrev i3a : instruction := .Make_instruction_I (.ITYPE (0x040#12, .Regidx 2#5, .Regidx 5#5, .ADDI))
abbrev i3e : instruction := .Make_instruction_L (.LOAD (0x000#12, .Regidx 11#5, .Regidx 16#5, false, 8))
abbrev i42 : instruction := .Make_instruction_L (.LOAD (0x008#12, .Regidx 11#5, .Regidx 17#5, false, 8))
abbrev i4e : instruction := .Make_instruction_L (.LOAD (0x010#12, .Regidx 11#5, .Regidx 16#5, false, 8))
abbrev i52 : instruction := .Make_instruction_L (.LOAD (0x018#12, .Regidx 11#5, .Regidx 17#5, false, 8))
abbrev i5e : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 2#3, 0x02#8))
abbrev i60 : instruction := .Make_instruction_C (.C_LDSP (0x00#6, .Regidx 11#5))
abbrev i62 : instruction := .Make_instruction_U (.UTYPE (0x00000#20, .Regidx 1#5, .AUIPC))
abbrev i66 : instruction := .Make_instruction_J (.JALR (0x00e#12, .Regidx 1#5, .Regidx 1#5))
abbrev i6a : instruction := .Make_instruction_C (.C_LDSP (0x0c#6, .Regidx 1#5))
abbrev i6c : instruction := .Make_instruction_C (.C_ADDI16SP 0x07#6)
abbrev i6e : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem hhalf_00 : expectedHalfAt 0x00 = 0x7159#16 := by decide
private theorem hhalf_02 : expectedHalfAt 0x02 = 0xf086#16 := by decide
private theorem hhalf_04 : expectedHalfAt 0x04 = 0xe032#16 := by decide
private theorem hword_06 : expectedWordAt 0x06 = 0x05800293#32 := by decide
private theorem hhalf_0a : expectedHalfAt 0x0a = 0xe416#16 := by decide
private theorem hhalf_0c : expectedHalfAt 0x0c = 0x42e1#16 := by decide
private theorem hhalf_0e : expectedHalfAt 0x0e = 0xe816#16 := by decide
private theorem hword_10 : expectedWordAt 0x10 = 0x04000293#32 := by decide
private theorem hhalf_14 : expectedHalfAt 0x14 = 0xec16#16 := by decide
private theorem hword_16 : expectedWordAt 0x16 = 0x02010293#32 := by decide
private theorem hword_1a : expectedWordAt 0x1a = 0x00053803#32 := by decide
private theorem hword_1e : expectedWordAt 0x1e = 0x00853883#32 := by decide
private theorem hword_22 : expectedWordAt 0x22 = 0x0102b023#32 := by decide
private theorem hword_26 : expectedWordAt 0x26 = 0x0112b423#32 := by decide
private theorem hword_2a : expectedWordAt 0x2a = 0x01053803#32 := by decide
private theorem hword_2e : expectedWordAt 0x2e = 0x01853883#32 := by decide
private theorem hword_32 : expectedWordAt 0x32 = 0x0102b823#32 := by decide
private theorem hword_36 : expectedWordAt 0x36 = 0x0112bc23#32 := by decide
private theorem hword_3a : expectedWordAt 0x3a = 0x04010293#32 := by decide
private theorem hword_3e : expectedWordAt 0x3e = 0x0005b803#32 := by decide
private theorem hword_42 : expectedWordAt 0x42 = 0x0085b883#32 := by decide
private theorem hword_46 : expectedWordAt 0x46 = 0x0102b023#32 := by decide
private theorem hword_4a : expectedWordAt 0x4a = 0x0112b423#32 := by decide
private theorem hword_4e : expectedWordAt 0x4e = 0x0105b803#32 := by decide
private theorem hword_52 : expectedWordAt 0x52 = 0x0185b883#32 := by decide
private theorem hword_56 : expectedWordAt 0x56 = 0x0102b823#32 := by decide
private theorem hword_5a : expectedWordAt 0x5a = 0x0112bc23#32 := by decide
private theorem hhalf_5e : expectedHalfAt 0x5e = 0x0028#16 := by decide
private theorem hhalf_60 : expectedHalfAt 0x60 = 0x6582#16 := by decide
private theorem hword_62 : expectedWordAt 0x62 = 0x00000097#32 := by decide
private theorem hword_66 : expectedWordAt 0x66 = 0x00e080e7#32 := by decide
private theorem hhalf_6a : expectedHalfAt 0x6a = 0x7086#16 := by decide
private theorem hhalf_6c : expectedHalfAt 0x6c = 0x6165#16 := by decide
private theorem hhalf_6e : expectedHalfAt 0x6e = 0x8082#16 := by decide

private theorem hrvc_true (w : BitVec 16)
    (h : w = 0x7159#16 ∨ w = 0xf086#16 ∨ w = 0xe032#16 ∨ w = 0xe416#16 ∨
         w = 0x42e1#16 ∨ w = 0xe816#16 ∨ w = 0xec16#16 ∨ w = 0x0028#16 ∨
         w = 0x6582#16 ∨ w = 0x7086#16 ∨ w = 0x6165#16 ∨ w = 0x8082#16) :
    isRVC w = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hbase_06 : isRVC (expectedHalfAt 0x06) = false := by decide
private theorem hbase_10 : isRVC (expectedHalfAt 0x10) = false := by decide
private theorem hbase_16 : isRVC (expectedHalfAt 0x16) = false := by decide
private theorem hbase_1a : isRVC (expectedHalfAt 0x1a) = false := by decide
private theorem hbase_1e : isRVC (expectedHalfAt 0x1e) = false := by decide
private theorem hbase_22 : isRVC (expectedHalfAt 0x22) = false := by decide
private theorem hbase_26 : isRVC (expectedHalfAt 0x26) = false := by decide
private theorem hbase_2a : isRVC (expectedHalfAt 0x2a) = false := by decide
private theorem hbase_2e : isRVC (expectedHalfAt 0x2e) = false := by decide
private theorem hbase_32 : isRVC (expectedHalfAt 0x32) = false := by decide
private theorem hbase_36 : isRVC (expectedHalfAt 0x36) = false := by decide
private theorem hbase_3a : isRVC (expectedHalfAt 0x3a) = false := by decide
private theorem hbase_3e : isRVC (expectedHalfAt 0x3e) = false := by decide
private theorem hbase_42 : isRVC (expectedHalfAt 0x42) = false := by decide
private theorem hbase_46 : isRVC (expectedHalfAt 0x46) = false := by decide
private theorem hbase_4a : isRVC (expectedHalfAt 0x4a) = false := by decide
private theorem hbase_4e : isRVC (expectedHalfAt 0x4e) = false := by decide
private theorem hbase_52 : isRVC (expectedHalfAt 0x52) = false := by decide
private theorem hbase_56 : isRVC (expectedHalfAt 0x56) = false := by decide
private theorem hbase_5a : isRVC (expectedHalfAt 0x5a) = false := by decide
private theorem hbase_62 : isRVC (expectedHalfAt 0x62) = false := by decide
private theorem hbase_66 : isRVC (expectedHalfAt 0x66) = false := by decide

private theorem reg_dec (w : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards w).run s = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) s := rfl

private theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl
private theorem decode_reg_beq (r q : BitVec 5) : ((.Regidx r : regidx) == .Regidx q) = (r == q) := rfl
private theorem decode_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

private theorem run_currentlyEnabled_zca (s : SailMachine)
    (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  have hc : (currentlyEnabled .Ext_C).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports, run_map, run_andM, Functions.xlen, Functions.not, run_readRegister s hm]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hc, hartSupports, run_andM, run_map]

private theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_currentlyEnabled_zicfilp (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]; simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run s = .ok false s := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readRegister s hs, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, run_readRegister s hp, hartSupports, run_andM]

set_option linter.unusedSimpArgs false in
private theorem dec16_part1 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x7159#16).run s = .ok i00 s ∧
    (ext_decode_compressed 0xf086#16).run s = .ok i02 s ∧
    (ext_decode_compressed 0xe032#16).run s = .ok i04 s ∧
    (ext_decode_compressed 0xe416#16).run s = .ok i0a s ∧
    (ext_decode_compressed 0x42e1#16).run s = .ok i0c s ∧
    (ext_decode_compressed 0xe816#16).run s = .ok i0e s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])

set_option linter.unusedSimpArgs false in
private theorem dec16_part2 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0xec16#16).run s = .ok i14 s ∧
    (ext_decode_compressed 0x0028#16).run s = .ok i5e s ∧
    (ext_decode_compressed 0x6582#16).run s = .ok i60 s ∧
    (ext_decode_compressed 0x7086#16).run s = .ok i6a s ∧
    (ext_decode_compressed 0x6165#16).run s = .ok i6c s ∧
    (ext_decode_compressed 0x8082#16).run s = .ok i6e s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_part1 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x05800293#32).run s = .ok i06 s ∧
    (ext_decode 0x04000293#32).run s = .ok i10 s ∧
    (ext_decode 0x02010293#32).run s = .ok i16 s ∧
    (ext_decode 0x04010293#32).run s = .ok i3a s ∧
    (ext_decode 0x00000097#32).run s = .ok i62 s ∧
    (ext_decode 0x00e080e7#32).run s = .ok i66 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_backwards _).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_part2 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00053803#32).run s = .ok i1a s ∧
    (ext_decode 0x00853883#32).run s = .ok i1e s ∧
    (ext_decode 0x01053803#32).run s = .ok i2a s ∧
    (ext_decode 0x01853883#32).run s = .ok i2e s ∧
    (ext_decode 0x0005b803#32).run s = .ok i3e s ∧
    (ext_decode 0x0085b883#32).run s = .ok i42 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_backwards _).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_part3 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x0105b803#32).run s = .ok i4e s ∧
    (ext_decode 0x0185b883#32).run s = .ok i52 s ∧
    (ext_decode 0x0102b023#32).run s = .ok i22 s ∧
    (ext_decode 0x0112b423#32).run s = .ok i26 s ∧
    (ext_decode 0x0102b823#32).run s = .ok i32 s ∧
    (ext_decode 0x0112bc23#32).run s = .ok i36 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_backwards _).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])

/-! ## Section 3: Retire & Step Wrappers + Symbolic CPU Semantics -/

private theorem retire_load_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s bytes) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s bytes).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem mask_lsb_zero (v : Addr) (hv : v.toNat % 2 = 0) :
    Sail.BitVec.update v 0 0#1 = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have hmaskBit : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hmaskBit]

private theorem and_not_one_eq_self (v : Addr) (hv : v.toNat % 2 = 0) :
    v &&& (~~~1#64) = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi hne; revert i; decide
    simp [hmaskBit]

private theorem run_JALR_imm (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (imm : BitVec 12) (x d : Reg) (link : Addr) (hlink : m.regs.get? .nextPC = some link)
    (ht2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  have hMask := mask_lsb_zero (s.reg x + imm.signExtend 64) ht2
  have hJump := run_jump_to m (s.reg x + imm.signExtend 64) board.bare (access0_of_mod2 ht2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr]

private theorem retire_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (imm : BitVec 12) (x d : Reg)
    (ht2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let target := s.reg x + imm.signExtend 64
    let link := (cpuAdvance s 4).pc
    ∃ m', (retireScalar 4 (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut { s with pc := target } d link) := by
  intro target link
  let next := setNextPC m link
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have regsNext := agree.regs.next link
  have hexec := run_JALR_imm next s regsNext boardNext imm x d link (lookup_setNextPC m link) ht2
  let after := writeGpr (setNextPC next target) d link
  have hmem : (cpuPut { s with pc := target } d link).mem = s.mem := by
    unfold cpuPut writeRegCpu; split <;> rfl
  refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, link, target] at hexec ⊢
    simp only [hexec, run_bind, run_pure]
    dsimp only [after]
    rw [run_tick_pc (writeGpr (setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.reg x + imm.signExtend 64)) d (cpuAdvance s 4).pc) (s.reg x + imm.signExtend 64) (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m link).trans
      (SystemRegistersAgree.setNextPC next target)).trans
      ((SystemRegistersAgree.writeGpr (setNextPC next target) d link).trans
        (SystemRegistersAgree.setPC after target)))
  · have hregsAfter := (RegistersAgree.put ((agree.regs.next link).next target) d link).setPC target
    by_cases hd : d = 0#5 <;> simpa [cpuPut, writeRegCpu, hd, after] using hregsAfter
  · rw [hmem]; exact agree.ram.of_mem_eq (by dsimp only [after, next]; simp [setPC, writeGpr]; split <;> rfl)

private abbrev store8Fun (mem : Lantern.Reference.Memory) (a v : BitVec 64) : Lantern.Reference.Memory :=
  fun p =>
    if p = a + 7#64 then v.extractLsb' 56 8
    else if p = a + 6#64 then v.extractLsb' 48 8
    else if p = a + 5#64 then v.extractLsb' 40 8
    else if p = a + 4#64 then v.extractLsb' 32 8
    else if p = a + 3#64 then v.extractLsb' 24 8
    else if p = a + 2#64 then v.extractLsb' 16 8
    else if p = a + 1#64 then v.extractLsb' 8 8
    else if p = a then v.extractLsb' 0 8
    else mem p

private theorem store8Fun_eq_store64Mem (mem : Lantern.Reference.Memory) (a v : BitVec 64) :
    store8Fun mem a v = store64Mem mem a v := rfl

def cregReg (rs : cregidx) : Reg :=
  match creg2reg_idx rs with
  | .Regidx r => r

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) rd (s.pc + (imm ++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd)) =>
      cpuPut { s with pc := (s.reg rs1 + imm.signExtend 64) &&& (~~~1#64) } rd (cpuAdvance s 4).pc
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))
  | .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8)) =>
      { cpuAdvance s 4 with mem := store8Fun s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) }
  | .Make_instruction_C (.C_ADDI16SP nzimm) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (nzimm +++ 0#4).signExtend 64)
  | .Make_instruction_C (.C_ADDI4SPN (rd, imm)) =>
      cpuPut (cpuAdvance s 2) (cregReg rd) (s.reg 2#5 + (imm +++ 0#2).zeroExtend 64)
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_LDSP (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64))
  | .Make_instruction_C (.C_SDSP (imm, .Regidx rs2)) =>
      { cpuAdvance s 2 with mem := store8Fun s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.reg rs2) }
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
      { s with pc := s.reg rs1 }
  | _ => s

private theorem cpuStep_utype (s : CPU) (imm : BitVec 20) (rd : Reg) :
    cpuStep s (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC))) =
      cpuPut (cpuAdvance s 4) rd (s.pc + (imm ++ 0#12).signExtend 64) := rfl
private theorem cpuStep_itype (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64) := rfl
private theorem cpuStep_jalr (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd))) =
      cpuPut { s with pc := (s.reg rs1 + imm.signExtend 64) &&& (~~~1#64) } rd (cpuAdvance s 4).pc := rfl
private theorem cpuStep_load8 (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))) =
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64)) := rfl
private theorem cpuStep_store8 (s : CPU) (imm : BitVec 12) (rs2 rs1 : Reg) :
    cpuStep s (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))) =
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) } := rfl
private theorem cpuStep_c_addi16sp (s : CPU) (nzimm : BitVec 6) :
    cpuStep s (.Make_instruction_C (.C_ADDI16SP nzimm)) =
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (nzimm +++ 0#4).signExtend 64) := rfl
private theorem cpuStep_c_addi4spn (s : CPU) (rd : cregidx) (imm : BitVec 8) :
    cpuStep s (.Make_instruction_C (.C_ADDI4SPN (rd, imm))) =
      cpuPut (cpuAdvance s 2) (cregReg rd) (s.reg 2#5 + (imm +++ 0#2).zeroExtend 64) := rfl
private theorem cpuStep_c_li (s : CPU) (imm : BitVec 6) (rd : Reg) :
    cpuStep s (.Make_instruction_C (.C_LI (imm, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64) := rfl
private theorem cpuStep_c_ldsp (s : CPU) (imm : BitVec 6) (rd : Reg) :
    cpuStep s (.Make_instruction_C (.C_LDSP (imm, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64)) := rfl
private theorem cpuStep_c_sdsp (s : CPU) (imm : BitVec 6) (rs2 : Reg) :
    cpuStep s (.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))) =
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.reg rs2) } := rfl
private theorem cpuStep_c_jr (s : CPU) (rs1 : Reg) :
    cpuStep s (.Make_instruction_C (.C_JR (.Regidx rs1))) = { s with pc := s.reg rs1 } := rfl

def isRetInst : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def instrAccesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, _, false, 8)) =>
      [⟨false, s.reg rs1 + imm.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm, _, .Regidx rs1, 8)) =>
      [⟨true, s.reg rs1 + imm.signExtend 64, 8⟩]
  | .Make_instruction_C (.C_LDSP (imm, _)) =>
      [⟨false, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_SDSP (imm, _)) =>
      [⟨true, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | _ => []

def instrTarget (s : CPU) : instruction → Option Addr
  | .Make_instruction_J (.JALR (imm, .Regidx rs1, _)) =>
      some ((s.reg rs1 + imm.signExtend 64) &&& (~~~1#64))
  | _ => none

def mkEvent (s : CPU) (i : instruction) : Event :=
  { pc := s.pc, sp := s.reg 2#5, accesses := instrAccesses s i, target := instrTarget s i }

private theorem cpuPut_reg_self (s : CPU) {d : Reg} (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := by
  simp [cpuPut, writeRegCpu, CPU.reg, hd]

private theorem cpuPut_reg_ne (s : CPU) {d r : Reg} (hne : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := by
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · by_cases hd0 : d = 0#5 <;> simp [cpuPut, writeRegCpu, CPU.reg, hr0, hne, hd0]

private theorem cpuPut_mem (s : CPU) (r : Reg) (v : Addr) :
    (cpuPut s r v).mem = s.mem := by
  unfold cpuPut writeRegCpu; split <;> rfl

private theorem cpuAdvance_mem (s : CPU) (n : Nat) :
    (cpuAdvance s n).mem = s.mem := rfl

private theorem cpuAdvance_reg (s : CPU) (n : Nat) (r : Reg) :
    (cpuAdvance s n).reg r = s.reg r := rfl

private theorem cpuPut_pc (s : CPU) (r : Reg) (v : Addr) :
    (cpuPut s r v).pc = s.pc := by
  unfold cpuPut writeRegCpu; split <;> rfl

/-! ## Section 4: `crypto_sha256` Permission Map, `SailWalk`, and `fixEnv` -/

def shaPerm (eBase a : Addr) : Option Arm64.Perm :=
  if RAMWindow a 1 then
    if eBase.toNat ≤ a.toNat ∧ a.toNat < eBase.toNat + textSize then
      some Arm64.Perm.rx
    else
      some Arm64.Perm.rw
  else
    none

private theorem shaPerm_isSome_iff (eBase a : Addr) :
    (shaPerm eBase a).isSome = ramWindowPred a 1 := by
  unfold shaPerm ramWindowPred
  by_cases hw : RAMWindow a 1
  · simp [hw]; split <;> rfl
  · simp [hw]

private theorem perm_rwx_rx : Arm64.Perm.rx.rwx = Arm64.Perm.rx := rfl
private theorem perm_rwx_rw : Arm64.Perm.rw.rwx = Arm64.Perm.rw := rfl

private theorem shaPerm_mem_perm_rx (eBase : Addr) (s : CPU) (a : Addr)
    (hw : RAMWindow a 1) (hin : eBase.toNat ≤ a.toNat ∧ a.toNat < eBase.toNat + textSize) :
    (toCryptoCPU s (shaPerm eBase)).mem.perm a = some Arm64.Perm.rx := by
  unfold toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn
  simp [shaPerm, hw, hin, perm_rwx_rx]

def cryptoAccessToEvent (spSha : Addr) : Crypto.RISCV64.Access → Event
  | .fetch pc _ => { pc := pc, sp := spSha, accesses := [], target := none }
  | .read a w => { pc := 0#64, sp := spSha, accesses := [⟨false, a, w.bytes⟩], target := none }
  | .write a w => { pc := 0#64, sp := spSha, accesses := [⟨true, a, w.bytes⟩], target := none }

def cryptoEvents (eBase : Addr) (s : CPU) (n : Nat) : List Event :=
  let spSha := s.reg 2#5 - 480#64
  (Crypto.RISCV64.accessTrace (Crypto.RISCV64.callCode n) (toCryptoCPU s (shaPerm eBase))).map
    (cryptoAccessToEvent spSha)

def shaCallCount (s : CPU) : Nat :=
  (read64Mem s.mem (s.reg 10#5 + 16#64)).toNat

def shaAfterCPU (eBase : Addr) (s : CPU) : CPU :=
  ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount s)) (toCryptoCPU s (shaPerm eBase)))

private theorem crypto_to_scalarBoard {m : SailMachine}
    (bc : Crypto.RISCV64.SailPort.ScalarBoard m) : ScalarBoard m :=
  ⟨bc.misa, bc.privilege, bc.status, bc.security, bc.pmpConfig, bc.pmpAddresses, bc.htif, bc.pma⟩

private theorem sailRunToReturn_det : ∀ (k1 k2 : Nat) (m m1 m2 : SailMachine),
    (sailRunToReturn k1).run m = .ok true m1 →
    (sailRunToReturn k2).run m = .ok true m2 →
    m1 = m2
  | 0, _, _, _, _, h1, _ => by simp [sailRunToReturn] at h1
  | _, 0, _, _, _, _, h2 => by simp [sailRunToReturn] at h2
  | k1 + 1, k2 + 1, m, m1, m2, h1, h2 => by
    unfold sailRunToReturn at h1 h2
    rw [run_bind] at h1 h2
    cases hs : Lantern.Models.RISCV64.stepScalar.run m with
    | error _ _ => rw [hs] at h1; cases h1
    | ok opt mMid =>
      rw [hs] at h1 h2
      dsimp only at h1 h2
      cases opt with
      | none => simp at h1
      | some ast =>
        by_cases hret : Crypto.RISCV64.SailPort.scalarOp ast = some .ret
        · simp only [hret, ↓reduceIte, run_pure, EStateM.Result.ok.injEq] at h1 h2
          exact h1.2.symm.trans h2.2
        · simp only [hret, ↓reduceIte] at h1 h2
          exact sailRunToReturn_det k1 k2 mMid m1 m2 h1 h2

private theorem step_perm (i : Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) (p : Addr) :
    (i.step s).mem.perm p = s.mem.perm p := by
  unfold Crypto.RISCV64.Instruction.step
  cases i.op with
  | store w _ _ _ =>
    cases w <;> simp [Crypto.RISCV64.Width.store, Crypto.RISCV64.CPU.write, Arm64.Memory.write32, Arm64.Memory.write64]
  | branch test lhs rhs _ =>
    dsimp only
    cases test.taken (s.reg lhs) (s.reg rhs) <;> rfl
  | _ => rfl

private theorem run_perm (code : List Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) (p : Addr) :
    (Crypto.RISCV64.run code s).mem.perm p = s.mem.perm p := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => exact (ih (i.step s)).trans (step_perm i s p)

inductive SailWalk (eBase shaBase : Addr) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {inst : instruction} :
      s.pc ≠ shaBase →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = true →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk eBase shaBase m s m' (cpuStep s inst) [mkEvent s inst]
  | step {m m' mf : SailMachine} {s sf : CPU} {inst : instruction} {evs : List Event} :
      s.pc ≠ shaBase →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = false →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk eBase shaBase m' (cpuStep s inst) mf sf evs →
      SailWalk eBase shaBase m s mf sf (mkEvent s inst :: evs)
  | callSha {m m' mf : SailMachine} {s sf : CPU} {evs : List Event} :
      s.pc = shaBase →
      (sailRunToReturn (Crypto.RISCV64.callSteps (shaCallCount s))).run m = .ok true m' →
      StateAgrees ramWindowPred m' (shaAfterCPU eBase s) →
      SailWalk eBase shaBase m' (shaAfterCPU eBase s) mf sf evs →
      SailWalk eBase shaBase m s mf sf (cryptoEvents eBase s (shaCallCount s) ++ evs)

private theorem SailWalk.last' {eBase shaBase : Addr} {m m' : SailMachine} {s s1 : CPU} {inst : instruction}
    (hne : s.pc ≠ shaBase)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = true)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1) :
    SailWalk eBase shaBase m s m' s1 [mkEvent s inst] :=
  heq ▸ SailWalk.last hne hs hr (heq ▸ hag)

private theorem SailWalk.step' {eBase shaBase : Addr} {m m' mf : SailMachine} {s s1 sf : CPU} {inst : instruction} {evs : List Event}
    (hne : s.pc ≠ shaBase)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = false)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1)
    (rest : SailWalk eBase shaBase m' s1 mf sf evs) :
    SailWalk eBase shaBase m s mf sf (mkEvent s inst :: evs) :=
  SailWalk.step hne hs hr (heq ▸ hag) (heq ▸ rest)

theorem SailWalk.unique {eBase shaBase : Addr} {m mf1 mf2 : SailMachine}
    {s sf1 sf2 : CPU} {evs1 evs2 : List Event}
    (w1 : SailWalk eBase shaBase m s mf1 sf1 evs1)
    (w2 : SailWalk eBase shaBase m s mf2 sf2 evs2) :
    mf1 = mf2 ∧ sf1 = sf2 ∧ evs1 = evs2 := by
  induction w1 generalizing mf2 sf2 evs2 with
  | last hne1 hs1 hr1 _ =>
    cases w2 with
    | last _ hs2 _ _ => rw [hs1] at hs2; cases hs2; exact ⟨rfl, rfl, rfl⟩
    | step _ hs2 hr2 _ _ => rw [hs1] at hs2; cases hs2; exact absurd hr1 (by rw [hr2]; decide)
    | callSha heq2 _ _ _ => exact absurd heq2 hne1
  | step hne1 hs1 hr1 _ rest1 ih =>
    cases w2 with
    | last _ hs2 hr2 _ => rw [hs1] at hs2; cases hs2; exact absurd hr2 (by rw [hr1]; decide)
    | step _ hs2 _ _ rest2 =>
      rw [hs1] at hs2; cases hs2
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩
    | callSha heq2 _ _ _ => exact absurd heq2 hne1
  | callSha heq1 hrun1 _ rest1 ih =>
    cases w2 with
    | last hne2 _ _ _ => exact absurd heq1 hne2
    | step hne2 _ _ _ _ => exact absurd heq1 hne2
    | callSha _ hrun2 _ rest2 =>
      have hm : _ = _ := sailRunToReturn_det _ _ _ _ _ hrun1 hrun2
      subst hm
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩

def fixEnv (e : Lantern.Proofs.RISCV64.Contract.Env) : Prop :=
  e.entryOffset = 0 ∧
  e.textBytes = textSize ∧
  e.base.toNat % 8 = 0 ∧
  e.calleeName = (fun a => if a == e.base + 112#64 then "crypto_sha256" else "") ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees ramWindowPred e.sail e.cpu ∧
  e.placed = RAMWindow e.base textSize ∧
  e.imageRead = CodeLoaded e.base e.cpu.mem ∧
  e.canRead = ramWindowPred ∧
  e.canWrite = ramWindowPred ∧
  e.execRun = SailWalk e.base (e.base + 112#64)

/-! ## Section 5: Address / Fetch / Memory Alignment Helpers -/

private theorem pc_mod2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hoff : off < textSize) (hoff2 : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hplaced.noWrap
  have hts : textSize = 1456 := rfl
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  omega

private theorem win2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hfit : off + 4 ≤ textSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 2 :=
  hplaced.offset (k := off) (size := 2) (by omega)

private theorem win4_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hfit : off + 4 ≤ textSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 4 :=
  hplaced.offset (k := off) (size := 4) (by omega)

private theorem rvc_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    readValue s.mem s.pc 2 = hw ∧
    isRVC hw = true := by
  have hct : off + 4 ≤ textSize := by unfold codeSize textSize at *; omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win2_at hplaced hct,
    fun _ => win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    ?_, hrvc⟩
  simpa only [hhw] using readValue2_at hload hfit

private theorem base_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred (s.pc + 2#64) 2 = true) ∧
    readValue s.mem s.pc 4 = w ∧
    isRVC (readValue s.mem s.pc 2) = false := by
  have hct : off + 4 ≤ textSize := by unfold codeSize textSize at *; omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (by
      rw [BitVec.add_assoc, bv_ofNat_add]
      exact hplaced.offset (k := off + 2) (size := 2) (by omega)),
    ?_, ?_⟩
  · simpa only [hw] using readValue4_at hload hfit
  · rw [readValue2_of_word hload hfit]; exact hrvc

/-! ## Section 6: Generic Instruction Step Helpers (Opaque Boundaries) -/

private theorem step_rvc_gpr {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true)
    (inst : instruction)
    (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) dst val)) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuPut (cpuAdvance s 2) dst val) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s agree board 2 inst expanded dst val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', hag'⟩

private theorem step_rvc_sdsp {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true)
    (inst : instruction) (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (src : Reg) (imm6 : BitVec 6) (imm12 : BitVec 12)
    (himm12 : imm12.signExtend 64 = (imm6 +++ 0#3).zeroExtend 64)
    (himm12z : (imm6 +++ 0#3).zeroExtend 12 = imm12)
    (hinst : inst = .Make_instruction_C (.C_SDSP (imm6, .Regidx src)))
    (hwin : RAMWindow (s.reg 2#5 + (imm6 +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm6 +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  have hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm12, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    subst hinst himm12z; rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_expanded m s agree board 2 inst src 2#5 imm12
    (by simpa only [himm12] using hwin) (by simpa only [himm12] using hal) hexpand
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr inst hdec hret, hb', ?_⟩
  subst hinst
  simpa only [cpuStep, cpuAdvance, himm12, store8Fun] using hag'

private theorem step_rvc_ldsp {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true)
    (inst : instruction) (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (dst : Reg) (imm6 : BitVec 6) (imm12 : BitVec 12)
    (himm12 : imm12.signExtend 64 = (imm6 +++ 0#3).zeroExtend 64)
    (himm12z : (imm6 +++ 0#3).zeroExtend 12 = imm12)
    (hinst : inst = .Make_instruction_C (.C_LDSP (imm6, .Regidx dst)))
    (hwin : RAMWindow (s.reg 2#5 + (imm6 +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm6 +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  have hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm12, .Regidx 2#5, .Regidx dst, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    subst hinst himm12z; rfl
  have hwin' : RAMWindow (s.reg 2#5 + imm12.signExtend 64) 8 := by simpa only [himm12] using hwin
  obtain ⟨m', hret, hb', hag'⟩ := retire_load_8_expanded m s agree board 2 inst 2#5 dst imm12
    hwin' (by simpa only [himm12] using hal) (canReadSpan_of_ramWindow _ 8 hwin') hexpand
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr inst hdec hret, hb', ?_⟩
  subst hinst
  simpa only [cpuStep, himm12] using hag'

private theorem step_base_addi {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : expectedWordAt off = w) (hnrvc : isRVC (expectedHalfAt off) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))) m) :
    let inst : instruction := .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnrvc
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) imm rs1 rd .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 inst rd _ hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr inst hdec hret, hb', hag'⟩

private theorem step_base_load8 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : expectedWordAt off = w) (hnrvc : isRVC (expectedHalfAt off) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))) m)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0) :
    let inst : instruction := .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnrvc
  have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s rs1 rd imm
    (board.of_system (SystemRegistersAgree.setNextPC m _)) (agree.regs.next _)
    (agree.ram.of_mem_eq rfl) hwin hal (canReadSpan_of_ramWindow _ 8 hwin)
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 inst rd _ hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr inst hdec hret, hb', hag'⟩

private theorem step_base_store8 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : expectedWordAt off = w) (hnrvc : isRVC (expectedHalfAt off) = false)
    (imm : BitVec 12) (rs2 rs1 : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))) m)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0) :
    let inst : instruction := .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnrvc
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s agree board rs2 rs1 imm hwin hal
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr inst hdec hret, hb', ?_⟩
  change StateAgrees ramWindowPred m' (cpuStep s (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))))
  simpa only [cpuStep, cpuAdvance, store8Fun] using hag'

private theorem step_i00 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 0#64) :
    ∃ m', stepScalar.run m = .ok (some i00) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i00) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 0 hpc (by decide) (by decide)
    0x7159#16 hhalf_00 (hrvc_true _ (by left; rfl)) i00 (dec16_part1 m board.misa).1
    (.Make_instruction_I (.ITYPE (0xf90#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s.reg 2#5 + (0xf90#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0xf90#12 2#5 2#5 .ADDI)
  simpa only [cpuStep, show ((0x39#6 : BitVec 6) +++ 0#4).signExtend 64 = (0xf90#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i0c {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 12#64) :
    ∃ m', stepScalar.run m = .ok (some i0c) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i0c) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 12 hpc (by decide) (by decide)
    0x42e1#16 hhalf_0c (hrvc_true _ (by right; right; right; right; left; rfl)) i0c
    (dec16_part1 m board.misa).2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x018#12, .Regidx 0#5, .Regidx 5#5, .ADDI))) 5#5 24#64 rfl
    (by simpa [CPU.reg] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x018#12 0#5 5#5 .ADDI)
  simpa only [cpuStep, show (0x18#6 : BitVec 6).signExtend 64 = 24#64 from by decide] using hs

private theorem step_i5e {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 94#64) :
    ∃ m', stepScalar.run m = .ok (some i5e) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i5e) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 94 hpc (by decide) (by decide)
    0x0028#16 hhalf_5e (hrvc_true _ (by right; right; right; right; right; right; right; left; rfl)) i5e
    (dec16_part2 m board.misa).2.1
    (.Make_instruction_I (.ITYPE (0x008#12, .Regidx 2#5, .Regidx 10#5, .ADDI))) 10#5
    (s.reg 2#5 + (0x008#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x008#12 2#5 10#5 .ADDI)
  simpa only [cpuStep, cregReg, creg2reg_idx,
    show zero_extend (1#1 +++ (2#3 : BitVec 3)) = (10#5 : Reg) from rfl,
    show ((0x02#8 : BitVec 8) +++ 0#2).zeroExtend 64 = (0x008#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i62 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 98#64) :
    ∃ m', stepScalar.run m = .ok (some i62) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i62) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_62 hbase_62
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 1#5 0x00000#20
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 i62 1#5 _ hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i62
    (dec32_part1 m board.privilege board.security).2.2.2.2.1 hret, hb', hag'⟩

private theorem step_i66 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 102#64)
    (ht2 : (s.reg 1#5 + (0x00e#12 : BitVec 12).signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i66) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i66) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_66 hbase_66
  obtain ⟨m', hret, hb', hag'⟩ := retire_jalr m s agree board 0x00e#12 1#5 1#5 ht2
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i66
    (dec32_part1 m board.privilege board.security).2.2.2.2.2 hret, hb', ?_⟩
  have hlsb := and_not_one_eq_self (s.reg 1#5 + (0x00e#12 : BitVec 12).signExtend 64) ht2
  simpa only [cpuStep, hlsb] using hag'

private theorem step_i6c {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 108#64) :
    ∃ m', stepScalar.run m = .ok (some i6c) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i6c) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 108 hpc (by decide) (by decide)
    0x6165#16 hhalf_6c (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; left; rfl)) i6c
    (dec16_part2 m board.misa).2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x070#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s.reg 2#5 + (0x070#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x070#12 2#5 2#5 .ADDI)
  simpa only [cpuStep, show ((0x07#6 : BitVec 6) +++ 0#4).signExtend 64 = (0x070#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i6e {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 110#64)
    (hra2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i6e) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i6e) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_6e
      (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; rfl))
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 (cpuAdvance s 2).pc
    (lookup_setNextPC m _) hra2
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s agree board 2 i6e
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) (s.reg 1#5) rfl
    (by simpa only [show (0#12 : BitVec 12) = 0#12 from rfl] using hexec)
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i6e
    (dec16_part2 m board.misa).2.2.2.2.2 hret, hb', hag'⟩

/-! ## Section 7: `RunEnv` Helpers, Stack Disjointness, and Byte Extraction -/

structure RunEnv (e : Lantern.Proofs.RISCV64.Contract.Env)
    (m : Lantern.Reference.Memory) (a : Args) : Prop where
  hfix : fixEnv e
  hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
    (spec.readable m a) (spec.writable m a) e m
  hentry : spec.entry m a

private theorem stack_sub_toNat (sp0 : Addr) (k : Nat) (hk : k ≤ sp0.toNat) :
    (sp0 - BitVec.ofNat 64 k).toNat = sp0.toNat - k := by
  have hlt := sp0.isLt
  have hklt : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  have hle : BitVec.ofNat 64 k ≤ sp0 := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat, hklt]; exact hk
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem stack_sub_add_toNat (sp0 : Addr) (k off : Nat)
    (hk : k ≤ sp0.toNat) (hoff : off ≤ k) :
    (sp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 off).toNat = sp0.toNat - k + off := by
  have hlt := sp0.isLt
  rw [BitVec.toNat_add, stack_sub_toNat sp0 k hk, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem addr_sub_add_eq (sp0 : Addr) (k off : Nat)
    (hk : k ≤ sp0.toNat) (hoff : off ≤ k) :
    sp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 off = addr (sp0.toNat - k + off) := by
  apply BitVec.eq_of_toNat_eq
  rw [stack_sub_add_toNat sp0 k off hk hoff]
  unfold addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := sp0.isLt; omega)]

private theorem runEnv_stackRAM {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    0x80000000 + 592 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
  have hsb : spec.stackBound .riscv64 m a = 592 := rfl
  simpa [hsb] using hr.hadm.stackRAM

private theorem runEnv_stack112_win {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) (off size : Nat)
    (h1 : off + size ≤ 112) (hpos : 0 < size) :
    RAMWindow (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off) size := by
  obtain ⟨hlo, hhi⟩ := runEnv_stackRAM hr
  have hto : (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off).toNat =
      (e.cpu.reg 2#5).toNat - 112 + off :=
    stack_sub_add_toNat _ 112 off (by omega) (by omega)
  refine ⟨by omega, by omega⟩

private theorem runEnv_stack_aligned {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) (off : Nat)
    (hoff : off ≤ 112) (hoff8 : off % 8 = 0) :
    (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  obtain ⟨hlo, hhi⟩ := runEnv_stackRAM hr
  have hsp16 := hr.hadm.spAligned
  change (e.cpu.reg 2#5).toNat % 16 = 0 at hsp16
  rw [stack_sub_add_toNat _ 112 off (by omega) hoff]
  omega

private theorem buf_ptr_win {base : Nat} (hwin : RAMWindow (addr base) 32)
    (off : Nat) (hoff : off + 8 ≤ 32) :
    RAMWindow (addr base + BitVec.ofNat 64 off) 8 :=
  hwin.offset (k := off) (size := 8) hoff

private theorem buf_ptr_aligned {base : Nat} (hal : base % 8 = 0) (_hwin : RAMWindow (addr base) 32)
    (hfit : Fits base 32) (off : Nat) (hoff : off + 8 ≤ 32) (hoff8 : off % 8 = 0) :
    (addr base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  unfold Fits at hfit
  have hlt : base + off < 2 ^ 64 := by omega
  have h1 := addr_add_nat base off hlt
  rw [h1, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem store64Mem_outside_nat (mem : Lantern.Reference.Memory) (sp0 : Addr) (k : Nat)
    (hlo : 112 ≤ sp0.toNat) (hk : k + 8 ≤ 112) (v : BitVec 64)
    (p : Addr) (hp : ∀ j : Nat, j < 8 → sp0 - 112#64 + BitVec.ofNat 64 (k + j) ≠ p) :
    store64Mem mem (sp0 - 112#64 + BitVec.ofNat 64 k) v p = mem p := by
  rw [show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl, addr_sub_add_eq sp0 112 k hlo (by omega)]
  apply store64Mem_outside
  · have := sp0.isLt; unfold Fits; omega
  · intro hw
    rcases hw with ⟨h1, h2⟩
    have hj : p.toNat - (sp0.toNat - 112 + k) < 8 := by omega
    apply hp (p.toNat - (sp0.toNat - 112 + k)) hj
    apply BitVec.eq_of_toNat_eq
    rw [show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl,
        stack_sub_add_toNat _ 112 (k + (p.toNat - (sp0.toNat - 112 + k))) hlo (by omega)]
    omega

private theorem outside_stack_store64Mem {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m mem : Lantern.Reference.Memory} (hbd : e.bound = 592) (hlo : 592 ≤ (e.cpu.reg 2#5).toNat)
    (hout : ∀ p, ¬stack e p → mem p = m p)
    (k : Nat) (hk : k + 8 ≤ 112) (v : BitVec 64) :
    ∀ p, ¬stack e p → store64Mem mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 k) v p = m p := by
  intro p hnp
  rw [store64Mem_outside_nat mem (e.cpu.reg 2#5) k (by omega) hk v p]
  · exact hout p hnp
  · intro j hj heq
    apply hnp
    unfold stack
    rw [hbd, show (2 : Reg) = 2#5 from rfl, ← heq,
        stack_sub_add_toNat _ 112 (k + j) (by omega) (by omega)]
    omega

private theorem codeLoaded_write64_pres {base : Addr} {sp0 : Addr} {mem : Lantern.Reference.Memory}
    (hload : CodeLoaded base mem) (hlo : 592 ≤ sp0.toNat)
    (hstkApart : ∀ p, (sp0.toNat - 592 ≤ p.toNat ∧ p.toNat < sp0.toNat) → ¬Within base.toNat textSize p)
    (hplaced : RAMWindow base textSize) (k : Nat) (hk : k + 8 ≤ 112) (v : BitVec 64) :
    CodeLoaded base (store64Mem mem (sp0 - 112#64 + BitVec.ofNat 64 k) v) := by
  intro i hi
  rw [store64Mem_outside_nat mem sp0 k (by omega) hk v]
  · exact hload i hi
  · intro j hj heq
    have hno := hplaced.noWrap
    have hts : textSize = 1456 := rfl
    have hmem_to : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    apply hstkApart (base + BitVec.ofNat 64 i) _ (by unfold Within; rw [hmem_to]; omega)
    rw [← heq, stack_sub_add_toNat _ 112 (k + j) (by omega) (by omega)]
    omega

private theorem read64Mem_store64Mem_disjoint_sub (mem : Lantern.Reference.Memory) (sp0 : Addr)
    (k1 k2 : Nat) (hlo : 112 ≤ sp0.toNat) (hk1 : k1 + 8 ≤ 112) (hk2 : k2 + 8 ≤ 112)
    (hdisj : k1 + 8 ≤ k2 ∨ k2 + 8 ≤ k1) (v : BitVec 64) :
    read64Mem (store64Mem mem (sp0 - 112#64 + BitVec.ofNat 64 k1) v)
      (sp0 - 112#64 + BitVec.ofNat 64 k2) =
      read64Mem mem (sp0 - 112#64 + BitVec.ofNat 64 k2) := by
  have hbyte (j : Nat) (hj : j < 8) :
      store64Mem mem (sp0 - 112#64 + BitVec.ofNat 64 k1) v
        (sp0 - 112#64 + BitVec.ofNat 64 k2 + BitVec.ofNat 64 j) =
      mem (sp0 - 112#64 + BitVec.ofNat 64 k2 + BitVec.ofNat 64 j) := by
    apply store64Mem_outside_nat mem sp0 k1 hlo hk1 v
    intro i hi heq
    have hto := congrArg BitVec.toNat heq
    rw [BitVec.add_assoc, bv_ofNat_add,
        stack_sub_add_toNat _ 112 (k1 + i) hlo (by omega),
        stack_sub_add_toNat _ 112 (k2 + j) hlo (by omega)] at hto
    omega
  have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
  have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
  have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b0
  simp only [read64Mem]
  rw [b7, b6, b5, b4, b3, b2, b1, b0]

private theorem read64Mem_store64Mem_hit (mem : Lantern.Reference.Memory) (a : Addr)
    (hwin : RAMWindow a 8) (v : BitVec 64) :
    read64Mem (store64Mem mem a v) a = v := by
  have hfit : Fits a.toNat 8 := hwin.noWrap
  have ha : addr a.toNat = a := by simp [addr]
  have hbyte (j : Nat) (hj : j < 8) :
      store64Mem mem a v (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
    have h1 := store64Mem_byte mem a.toNat v hfit j hj
    rw [ha, ← addr_add_nat a.toNat j (by unfold Fits at hfit; omega), ha] at h1
    exact h1
  have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
  have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
  have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b0
  simp only [read64Mem]
  rw [b7, b6, b5, b4, b3, b2, b1, b0]
  apply BitVec.eq_of_getElem_eq
  intro k hk
  change (((((((v.extractLsb' 56 8 ++ v.extractLsb' 48 8) ++ v.extractLsb' 40 8) ++
    v.extractLsb' 32 8) ++ v.extractLsb' 24 8) ++ v.extractLsb' 16 8) ++
    v.extractLsb' 8 8) ++ v.extractLsb' 0 8)[k] = v[k]
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  repeat (first | split | (rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega))

private theorem read64Mem_outside_eq {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m mem : Lantern.Reference.Memory} {ptr off : Nat}
    (hout : ∀ p, ¬stack e p → mem p = m p)
    (hfit : Fits ptr 32) (hoff : off + 8 ≤ 32)
    (hnstk : ∀ p, Within ptr 32 p → ¬stack e p) :
    read64Mem mem (addr ptr + BitVec.ofNat 64 off) =
      read64Mem m (addr ptr + BitVec.ofNat 64 off) := by
  have hbyte (j : Nat) (hj : j < 8) :
      mem (addr ptr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        m (addr ptr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    apply hout
    apply hnstk
    rw [BitVec.add_assoc, bv_ofNat_add, addr_add_nat ptr (off + j) (by unfold Fits at hfit; omega)]
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    omega
  have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
  have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
  have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b0
  simp only [read64Mem]
  rw [b7, b6, b5, b4, b3, b2, b1, b0]

private theorem read64Mem_extractLsb_eq (mem : Lantern.Reference.Memory) (p : Addr)
    (j : Nat) (hj : j < 8) :
    (read64Mem mem p).extractLsb' (8 * j) 8 = mem (p + BitVec.ofNat 64 j) := by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  change ((((((((mem (p + 7#64) ++ mem (p + 6#64)) ++ mem (p + 5#64)) ++
    mem (p + 4#64)) ++ mem (p + 3#64)) ++ mem (p + 2#64)) ++
    mem (p + 1#64)) ++ mem p).extractLsb' (8 * j) 8)[k] = (mem (p + BitVec.ofNat 64 j))[k]
  simp only [BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_eq_getElem (by omega)]
  simp only [BitVec.getElem_append]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  repeat (first | split | (exfalso; omega) | (simp [BitVec.add_zero]; (congr 1; omega)))

private theorem read64Mem_byte_eq (m1 m2 : Lantern.Reference.Memory) (p1 p2 : Addr)
    (h : read64Mem m1 p1 = read64Mem m2 p2) (j : Nat) (hj : j < 8) :
    m1 (p1 + BitVec.ofNat 64 j) = m2 (p2 + BitVec.ofNat 64 j) := by
  rw [← read64Mem_extractLsb_eq m1 p1 j hj, ← read64Mem_extractLsb_eq m2 p2 j hj, h]

/-! ## Section 8: Pre-Call Execution (`0x00..0x66`, 31 Straight-Line Instructions) -/

def phaseAEvents (base sp0 : Addr) : List Event :=
  let sp1 := sp0 - 112#64
  [ { pc := base + 0#64,  sp := sp0, accesses := [], target := none },
    { pc := base + 2#64,  sp := sp1, accesses := [⟨true, sp1 + 96#64, 8⟩], target := none },
    { pc := base + 4#64,  sp := sp1, accesses := [⟨true, sp1 + 0#64, 8⟩], target := none },
    { pc := base + 6#64,  sp := sp1, accesses := [], target := none },
    { pc := base + 10#64, sp := sp1, accesses := [⟨true, sp1 + 8#64, 8⟩], target := none },
    { pc := base + 12#64, sp := sp1, accesses := [], target := none },
    { pc := base + 14#64, sp := sp1, accesses := [⟨true, sp1 + 16#64, 8⟩], target := none },
    { pc := base + 16#64, sp := sp1, accesses := [], target := none },
    { pc := base + 20#64, sp := sp1, accesses := [⟨true, sp1 + 24#64, 8⟩], target := none },
    { pc := base + 22#64, sp := sp1, accesses := [], target := none } ]

def phaseBEvents (base sp0 : Addr) (leftPtr : Nat) : List Event :=
  let sp1 := sp0 - 112#64
  let lp := addr leftPtr
  [ { pc := base + 26#64, sp := sp1, accesses := [⟨false, lp + 0#64, 8⟩], target := none },
    { pc := base + 30#64, sp := sp1, accesses := [⟨false, lp + 8#64, 8⟩], target := none },
    { pc := base + 34#64, sp := sp1, accesses := [⟨true, sp1 + 32#64 + 0#64, 8⟩], target := none },
    { pc := base + 38#64, sp := sp1, accesses := [⟨true, sp1 + 32#64 + 8#64, 8⟩], target := none },
    { pc := base + 42#64, sp := sp1, accesses := [⟨false, lp + 16#64, 8⟩], target := none },
    { pc := base + 46#64, sp := sp1, accesses := [⟨false, lp + 24#64, 8⟩], target := none },
    { pc := base + 50#64, sp := sp1, accesses := [⟨true, sp1 + 32#64 + 16#64, 8⟩], target := none },
    { pc := base + 54#64, sp := sp1, accesses := [⟨true, sp1 + 32#64 + 24#64, 8⟩], target := none },
    { pc := base + 58#64, sp := sp1, accesses := [], target := none } ]

def phaseCEvents (base sp0 : Addr) (rightPtr : Nat) : List Event :=
  let sp1 := sp0 - 112#64
  let rp := addr rightPtr
  [ { pc := base + 62#64,  sp := sp1, accesses := [⟨false, rp + 0#64, 8⟩], target := none },
    { pc := base + 66#64,  sp := sp1, accesses := [⟨false, rp + 8#64, 8⟩], target := none },
    { pc := base + 70#64,  sp := sp1, accesses := [⟨true, sp1 + 64#64 + 0#64, 8⟩], target := none },
    { pc := base + 74#64,  sp := sp1, accesses := [⟨true, sp1 + 64#64 + 8#64, 8⟩], target := none },
    { pc := base + 78#64,  sp := sp1, accesses := [⟨false, rp + 16#64, 8⟩], target := none },
    { pc := base + 82#64,  sp := sp1, accesses := [⟨false, rp + 24#64, 8⟩], target := none },
    { pc := base + 86#64,  sp := sp1, accesses := [⟨true, sp1 + 64#64 + 16#64, 8⟩], target := none },
    { pc := base + 90#64,  sp := sp1, accesses := [⟨true, sp1 + 64#64 + 24#64, 8⟩], target := none },
    { pc := base + 94#64,  sp := sp1, accesses := [], target := none },
    { pc := base + 96#64,  sp := sp1, accesses := [⟨false, sp1 + 0#64, 8⟩], target := none },
    { pc := base + 98#64,  sp := sp1, accesses := [], target := none },
    { pc := base + 102#64, sp := sp1, accesses := [], target := some (base + 112#64) } ]

def preShaEvents (base sp0 : Addr) (leftPtr rightPtr : Nat) : List Event :=
  phaseAEvents base sp0 ++ phaseBEvents base sp0 leftPtr ++ phaseCEvents base sp0 rightPtr

structure PhaseAPost (e : Lantern.Proofs.RISCV64.Contract.Env) (m : Lantern.Reference.Memory)
    (a : Args) (s : CPU) : Prop where
  pc : s.pc = e.base + 26#64
  ra : s.reg 1#5 = e.cpu.reg 1#5
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 112#64
  t0 : s.reg 5#5 = e.cpu.reg 2#5 - 112#64 + 32#64
  a0 : s.reg 10#5 = addr a.left
  a1 : s.reg 11#5 = addr a.right
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded e.base s.mem
  outside : ∀ p, ¬stack e p → s.mem p = m p
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5
  slotOut : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 0#64) = addr a.out
  slotSize : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 8#64) = 88#64
  slotOff : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 16#64) = 24#64
  slotCnt : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 24#64) = 64#64

structure PhaseBPost (e : Lantern.Proofs.RISCV64.Contract.Env) (m : Lantern.Reference.Memory)
    (a : Args) (s : CPU) : Prop where
  pc : s.pc = e.base + 62#64
  ra : s.reg 1#5 = e.cpu.reg 1#5
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 112#64
  t0 : s.reg 5#5 = e.cpu.reg 2#5 - 112#64 + 64#64
  a1 : s.reg 11#5 = addr a.right
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded e.base s.mem
  outside : ∀ p, ¬stack e p → s.mem p = m p
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5
  slotOut : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 0#64) = addr a.out
  slotSize : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 8#64) = 88#64
  slotOff : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 16#64) = 24#64
  slotCnt : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 24#64) = 64#64
  left0 : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 32#64) = read64Mem m (addr a.left + 0#64)
  left1 : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 40#64) = read64Mem m (addr a.left + 8#64)
  left2 : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 48#64) = read64Mem m (addr a.left + 16#64)
  left3 : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 56#64) = read64Mem m (addr a.left + 24#64)

structure ShaEntryState (e : Lantern.Proofs.RISCV64.Contract.Env) (m : Lantern.Reference.Memory)
    (a : Args) (s : CPU) : Prop where
  pc : s.pc = e.base + 112#64
  ra : s.reg 1#5 = e.base + 106#64
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 112#64
  a0 : s.reg 10#5 = e.cpu.reg 2#5 - 112#64 + 8#64
  a1 : s.reg 11#5 = addr a.out
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded e.base s.mem
  outside : ∀ p, ¬stack e p → s.mem p = m p
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5
  slotSize : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 8#64) = 88#64
  slotOff : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 16#64) = 24#64
  slotCnt : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 24#64) = 64#64
  left0 : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 32#64) = read64Mem m (addr a.left + 0#64)
  left1 : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 40#64) = read64Mem m (addr a.left + 8#64)
  left2 : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 48#64) = read64Mem m (addr a.left + 16#64)
  left3 : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 56#64) = read64Mem m (addr a.left + 24#64)
  right0 : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 64#64) = read64Mem m (addr a.right + 0#64)
  right1 : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 72#64) = read64Mem m (addr a.right + 8#64)
  right2 : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 80#64) = read64Mem m (addr a.right + 16#64)
  right3 : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 88#64) = read64Mem m (addr a.right + 24#64)

private theorem run_hne_off {e : Lantern.Proofs.RISCV64.Contract.Env}
    (hplaced : RAMWindow e.base textSize) (off : Nat) (hoff : off < 112) :
    e.base + BitVec.ofNat 64 off ≠ e.base + 112#64 := by
  have hno := hplaced.noWrap
  have hts : textSize = 1456 := rfl
  intro heq; have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  omega

private theorem run_stkApart {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∀ p, (e.cpu.reg 2#5).toNat - 592 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat →
      ¬Within e.base.toNat textSize p := by
  have hf := hr.hfix; have ha := hr.hadm; have hbd : e.bound = 592 := ha.stackBound
  intro p hp hw
  apply (ha.stackApart p (by unfold stack; rw [hbd]; exact hp)).1
  unfold image; rw [hf.2.1]; exact hw

set_option linter.unusedSimpArgs false in
private theorem run_phaseA {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∃ m10 s10, ScalarBoard m10 ∧ StateAgrees ramWindowPred m10 s10 ∧
      PhaseAPost e m a s10 ∧
      (∀ mf sf evsTail, SailWalk e.base (e.base + 112#64) m10 s10 mf sf evsTail →
        SailWalk e.base (e.base + 112#64) e.sail e.cpu mf sf
          (phaseAEvents e.base (e.cpu.reg 2#5) ++ evsTail)) := by
  have hf := hr.hfix; have ha := hr.hadm
  have hboard0 : ScalarBoard e.sail := by rw [← hf.2.2.2.2.1]; exact ha.board
  have hview0 : StateAgrees ramWindowPred e.sail e.cpu := by rw [← hf.2.2.2.2.2.1]; exact ha.view
  have hplaced : RAMWindow e.base textSize := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hload0 : CodeLoaded e.base e.cpu.mem := by rw [← hf.2.2.2.2.2.2.2.1]; exact ha.imageRead
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hbd : e.bound = 592 := ha.stackBound
  have hstkRam := runEnv_stackRAM hr
  have hstkApart := run_stkApart hr
  have hne := run_hne_off hplaced
  have hpc0 : e.cpu.pc = e.base + 0#64 := by
    have hp := ha.pc; rw [hf.1] at hp; simpa using hp
  have ha0_0 : e.cpu.reg 10#5 = addr a.left := by
    simpa [argsList] using ha.argRegs 0 (by simp [argsList])
  have ha1_0 : e.cpu.reg 11#5 = addr a.right := by
    simpa [argsList] using ha.argRegs 1 (by simp [argsList])
  have ha2_0 : e.cpu.reg 12#5 = addr a.out := by
    simpa [argsList] using ha.argRegs 2 (by simp [argsList])
  -- 1. i00 @ 0x00: sp := sp0 - 112
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_i00 hboard0 hview0 hplaced hbase8 hload0 hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 2#64 := by rw [hs1_eq, cpuStep_c_addi16sp, cpuPut_pc]; simp [cpuAdvance, hpc0]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 - 112#64 := by
    rw [hs1_eq, cpuStep_c_addi16sp, cpuPut_reg_self _ (by decide)]
    rw [show ((0x39#6 : BitVec 6) +++ 0#4).signExtend 64 = -112#64 from by decide,
        ← BitVec.sub_eq_add_neg]
  have hs1_reg {r : Reg} (hr2 : r ≠ 2#5) : s1.reg r = e.cpu.reg r := by
    rw [hs1_eq, cpuStep_c_addi16sp, cpuPut_reg_ne _ hr2]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_c_addi16sp, cpuPut_mem]; rfl
  have hs1_out : ∀ p, ¬stack e p → s1.mem p = m p := by
    intro p hnp; rw [hs1_mem]; exact ha.memory p
  have hs1_load : CodeLoaded e.base s1.mem := by rw [hs1_mem]; exact hload0
  have hev1 : mkEvent e.cpu i00 = { pc := e.base + 0#64, sp := e.cpu.reg 2#5, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hpc0]
  -- 2. i02 @ 0x02: sd ra, 96(sp)
  have hwin96 : RAMWindow (s1.reg 2#5 + ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hs1_sp, show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 96#64 from by decide]
    exact runEnv_stack112_win hr 96 8 (by omega) (by omega)
  have hal96 : (s1.reg 2#5 + ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs1_sp, show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 96#64 from by decide]
    exact runEnv_stack_aligned hr 96 (by omega) (by decide)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_rvc_sdsp hb1 hag1 hplaced hbase8 hs1_load 2 hs1_pc (by decide) (by decide) 0xf086#16 hhalf_02 (hrvc_true _ (by right; left; rfl))
    i02 (dec16_part1 m1 hb1.misa).2.1 1#5 0x0c#6 0x060#12 rfl rfl rfl hwin96 hal96
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i02 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 4#64 := by rw [hs2_eq, cpuStep_c_sdsp]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_reg (r : Reg) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep_c_sdsp]; rfl
  have hs2_mem : s2.mem = store64Mem s1.mem (e.cpu.reg 2#5 - 112#64 + 96#64) (e.cpu.reg 1#5) := by
    rw [hs2_eq, cpuStep_c_sdsp, hs1_sp, hs1_reg (by decide)]; rfl
  have hs2_load : CodeLoaded e.base s2.mem := by
    rw [hs2_mem]; exact codeLoaded_write64_pres hs1_load (by omega) hstkApart hplaced 96 (by omega) _
  have hs2_out : ∀ p, ¬stack e p → s2.mem p = m p := by
    rw [hs2_mem]; exact outside_stack_store64Mem hbd (by omega) hs1_out 96 (by omega) _
  have hslot2_ra : read64Mem s2.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5 := by
    rw [hs2_mem]; exact read64Mem_store64Mem_hit s1.mem _ (runEnv_stack112_win hr 96 8 (by omega) (by omega)) _
  have hev2 : mkEvent s1 i02 = { pc := e.base + 2#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 96#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs1_pc, hs1_sp,
      show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 96#64 from by decide]
  -- 3. i04 @ 0x04: sd a2, 0(sp)
  have hwin0 : RAMWindow (s2.reg 2#5 + ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hs2_reg, hs1_sp, show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from rfl]
    exact runEnv_stack112_win hr 0 8 (by omega) (by omega)
  have hal0 : (s2.reg 2#5 + ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs2_reg, hs1_sp, show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from rfl]
    exact runEnv_stack_aligned hr 0 (by omega) (by decide)
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_rvc_sdsp hb2 hag2 hplaced hbase8 hs2_load 4 hs2_pc (by decide) (by decide) 0xe032#16 hhalf_04 (hrvc_true _ (by right; right; left; rfl))
    i04 (dec16_part1 m2 hb2.misa).2.2.1 12#5 0x00#6 0x000#12 rfl rfl rfl hwin0 hal0
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i04 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 6#64 := by rw [hs3_eq, cpuStep_c_sdsp]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_c_sdsp]; rfl
  have hs3_mem : s3.mem = store64Mem s2.mem (e.cpu.reg 2#5 - 112#64 + 0#64) (addr a.out) := by
    rw [hs3_eq, cpuStep_c_sdsp, hs2_reg, hs1_sp, hs2_reg, hs1_reg (by decide), ha2_0]; rfl
  have hs3_load : CodeLoaded e.base s3.mem := by
    rw [hs3_mem]; exact codeLoaded_write64_pres hs2_load (by omega) hstkApart hplaced 0 (by omega) _
  have hs3_out : ∀ p, ¬stack e p → s3.mem p = m p := by
    rw [hs3_mem]; exact outside_stack_store64Mem hbd (by omega) hs2_out 0 (by omega) _
  have hslot3_ra : read64Mem s3.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5 := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s2.mem _ 0 96 (by omega) (by omega) (by omega) (by omega) _]
    exact hslot2_ra
  have hslot3_out : read64Mem s3.mem (e.cpu.reg 2#5 - 112#64 + 0#64) = addr a.out := by
    rw [hs3_mem]; exact read64Mem_store64Mem_hit s2.mem _ (runEnv_stack112_win hr 0 8 (by omega) (by omega)) _
  have hev3 : mkEvent s2 i04 = { pc := e.base + 4#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 0#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs2_pc, hs2_reg, hs1_sp]
  -- 4. i06 @ 0x06: addi t0, zero, 88
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_base_addi hb3 hag3 hplaced hbase8 hs3_load 6 hs3_pc (by decide) (by decide) 0x05800293#32 hword_06 hbase_06 0x058#12 0#5 5#5
    (dec32_part1 m3 hb3.privilege hb3.security).1
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 i06 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + 10#64 := by rw [hs4_eq, cpuStep_itype, cpuPut_pc]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
  have hs4_t0 : s4.reg 5#5 = 88#64 := by
    rw [hs4_eq, cpuStep_itype, cpuPut_reg_self _ (by decide), show s3.reg 0#5 = 0#64 from rfl]; rfl
  have hs4_reg {r : Reg} (hr5 : r ≠ 5#5) : s4.reg r = s3.reg r := by
    rw [hs4_eq, cpuStep_itype, cpuPut_reg_ne _ hr5]; rfl
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq, cpuStep_itype, cpuPut_mem]; rfl
  have hev4 : mkEvent s3 i06 = { pc := e.base + 6#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs3_pc, hs3_reg, hs2_reg, hs1_sp]
  -- 5. i0a @ 0x0a: sd t0, 8(sp)
  have hwin8 : RAMWindow (s4.reg 2#5 + ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp, show ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 8#64 from rfl]
    exact runEnv_stack112_win hr 8 8 (by omega) (by omega)
  have hal8 : (s4.reg 2#5 + ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp, show ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 8#64 from rfl]
    exact runEnv_stack_aligned hr 8 (by omega) (by decide)
  obtain ⟨m5, hs5, hb5, hag5⟩ := step_rvc_sdsp hb4 hag4 hplaced hbase8 (by rw [hs4_mem]; exact hs3_load) 10 hs4_pc (by decide) (by decide) 0xe416#16 hhalf_0a (hrvc_true _ (by right; right; right; left; rfl))
    i0a (dec16_part1 m4 hb4.misa).2.2.2.1 5#5 0x01#6 0x008#12 rfl rfl rfl hwin8 hal8
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 i0a := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.base + 12#64 := by rw [hs5_eq, cpuStep_c_sdsp]; simp [cpuAdvance, hs4_pc, BitVec.add_assoc]
  have hs5_reg (r : Reg) : s5.reg r = s4.reg r := by rw [hs5_eq, cpuStep_c_sdsp]; rfl
  have hs5_mem : s5.mem = store64Mem s3.mem (e.cpu.reg 2#5 - 112#64 + 8#64) 88#64 := by
    rw [hs5_eq, cpuStep_c_sdsp, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp, hs4_t0, hs4_mem]; rfl
  have hs5_load : CodeLoaded e.base s5.mem := by
    rw [hs5_mem]; exact codeLoaded_write64_pres hs3_load (by omega) hstkApart hplaced 8 (by omega) _
  have hs5_out : ∀ p, ¬stack e p → s5.mem p = m p := by
    rw [hs5_mem]; exact outside_stack_store64Mem hbd (by omega) hs3_out 8 (by omega) _
  have hslot5_ra : read64Mem s5.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5 := by
    rw [hs5_mem, read64Mem_store64Mem_disjoint_sub s3.mem _ 8 96 (by omega) (by omega) (by omega) (by omega) _]
    exact hslot3_ra
  have hslot5_out : read64Mem s5.mem (e.cpu.reg 2#5 - 112#64 + 0#64) = addr a.out := by
    rw [hs5_mem, read64Mem_store64Mem_disjoint_sub s3.mem _ 8 0 (by omega) (by omega) (by omega) (by omega) _]
    exact hslot3_out
  have hslot5_size : read64Mem s5.mem (e.cpu.reg 2#5 - 112#64 + 8#64) = 88#64 := by
    rw [hs5_mem]; exact read64Mem_store64Mem_hit s3.mem _ (runEnv_stack112_win hr 8 8 (by omega) (by omega)) _
  have hev5 : mkEvent s4 i0a = { pc := e.base + 10#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 8#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs4_pc, hs4_reg, hs3_reg, hs2_reg, hs1_sp,
      show ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 8#64 from rfl]
  -- 6. i0c @ 0x0c: c.li t0, 24
  obtain ⟨m6, hs6, hb6, hag6⟩ := step_i0c hb5 hag5 hplaced hbase8 hs5_load hs5_pc
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 i0c := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hs6_pc : s6.pc = e.base + 14#64 := by rw [hs6_eq, cpuStep_c_li, cpuPut_pc]; simp [cpuAdvance, hs5_pc, BitVec.add_assoc]
  have hs6_t0 : s6.reg 5#5 = 24#64 := by rw [hs6_eq, cpuStep_c_li, cpuPut_reg_self _ (by decide)]; rfl
  have hs6_reg {r : Reg} (hr5 : r ≠ 5#5) : s6.reg r = s5.reg r := by
    rw [hs6_eq, cpuStep_c_li, cpuPut_reg_ne _ hr5]; rfl
  have hs6_mem : s6.mem = s5.mem := by rw [hs6_eq, cpuStep_c_li, cpuPut_mem]; rfl
  have hev6 : mkEvent s5 i0c = { pc := e.base + 12#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs5_pc, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  -- 7. i0e @ 0x0e: sd t0, 16(sp)
  have hwin16 : RAMWindow (s6.reg 2#5 + ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp,
        show ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 16#64 from rfl]
    exact runEnv_stack112_win hr 16 8 (by omega) (by omega)
  have hal16 : (s6.reg 2#5 + ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp,
        show ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 16#64 from rfl]
    exact runEnv_stack_aligned hr 16 (by omega) (by decide)
  obtain ⟨m7, hs7, hb7, hag7⟩ := step_rvc_sdsp hb6 hag6 hplaced hbase8 (by rw [hs6_mem]; exact hs5_load) 14 hs6_pc (by decide) (by decide) 0xe816#16 hhalf_0e (hrvc_true _ (by right; right; right; right; right; left; rfl))
    i0e (dec16_part1 m6 hb6.misa).2.2.2.2.2 5#5 0x02#6 0x010#12 rfl rfl rfl hwin16 hal16
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 i0e := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  have hs7_pc : s7.pc = e.base + 16#64 := by rw [hs7_eq, cpuStep_c_sdsp]; simp [cpuAdvance, hs6_pc, BitVec.add_assoc]
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by rw [hs7_eq, cpuStep_c_sdsp]; rfl
  have hs7_mem : s7.mem = store64Mem s5.mem (e.cpu.reg 2#5 - 112#64 + 16#64) 24#64 := by
    rw [hs7_eq, cpuStep_c_sdsp, hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp, hs6_t0, hs6_mem]; rfl
  have hs7_load : CodeLoaded e.base s7.mem := by
    rw [hs7_mem]; exact codeLoaded_write64_pres hs5_load (by omega) hstkApart hplaced 16 (by omega) _
  have hs7_out : ∀ p, ¬stack e p → s7.mem p = m p := by
    rw [hs7_mem]; exact outside_stack_store64Mem hbd (by omega) hs5_out 16 (by omega) _
  have hslot7_ra : read64Mem s7.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5 := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s5.mem _ 16 96 (by omega) (by omega) (by omega) (by omega) _]
    exact hslot5_ra
  have hslot7_out : read64Mem s7.mem (e.cpu.reg 2#5 - 112#64 + 0#64) = addr a.out := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s5.mem _ 16 0 (by omega) (by omega) (by omega) (by omega) _]
    exact hslot5_out
  have hslot7_size : read64Mem s7.mem (e.cpu.reg 2#5 - 112#64 + 8#64) = 88#64 := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s5.mem _ 16 8 (by omega) (by omega) (by omega) (by omega) _]
    exact hslot5_size
  have hslot7_off : read64Mem s7.mem (e.cpu.reg 2#5 - 112#64 + 16#64) = 24#64 := by
    rw [hs7_mem]; exact read64Mem_store64Mem_hit s5.mem _ (runEnv_stack112_win hr 16 8 (by omega) (by omega)) _
  have hev7 : mkEvent s6 i0e = { pc := e.base + 14#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 16#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs6_pc, hs6_reg, hs5_reg, hs4_reg,
      hs3_reg, hs2_reg, hs1_sp, show ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 16#64 from rfl]
  -- 8. i10 @ 0x10: addi t0, zero, 64
  obtain ⟨m8, hs8, hb8, hag8⟩ := step_base_addi hb7 hag7 hplaced hbase8 hs7_load 16 hs7_pc (by decide) (by decide) 0x04000293#32 hword_10 hbase_10 0x040#12 0#5 5#5
    (dec32_part1 m7 hb7.privilege hb7.security).2.1
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 i10 := ⟨_, rfl⟩
  rw [← hs8_eq] at hag8
  have hs8_pc : s8.pc = e.base + 20#64 := by rw [hs8_eq, cpuStep_itype, cpuPut_pc]; simp [cpuAdvance, hs7_pc, BitVec.add_assoc]
  have hs8_t0 : s8.reg 5#5 = 64#64 := by
    rw [hs8_eq, cpuStep_itype, cpuPut_reg_self _ (by decide), show s7.reg 0#5 = 0#64 from rfl]; rfl
  have hs8_reg {r : Reg} (hr5 : r ≠ 5#5) : s8.reg r = s7.reg r := by
    rw [hs8_eq, cpuStep_itype, cpuPut_reg_ne _ hr5]; rfl
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq, cpuStep_itype, cpuPut_mem]; rfl
  have hev8 : mkEvent s7 i10 = { pc := e.base + 16#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs7_pc, hs7_reg, hs6_reg, hs5_reg,
      hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  -- 9. i14 @ 0x14: sd t0, 24(sp)
  have hwin24 : RAMWindow (s8.reg 2#5 + ((0x03#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hs8_reg (by decide), hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp,
        show ((0x03#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 24#64 from rfl]
    exact runEnv_stack112_win hr 24 8 (by omega) (by omega)
  have hal24 : (s8.reg 2#5 + ((0x03#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs8_reg (by decide), hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp,
        show ((0x03#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 24#64 from rfl]
    exact runEnv_stack_aligned hr 24 (by omega) (by decide)
  obtain ⟨m9, hs9, hb9, hag9⟩ := step_rvc_sdsp hb8 hag8 hplaced hbase8 (by rw [hs8_mem]; exact hs7_load) 20 hs8_pc (by decide) (by decide) 0xec16#16 hhalf_14 (hrvc_true _ (by right; right; right; right; right; right; left; rfl))
    i14 (dec16_part2 m8 hb8.misa).1 5#5 0x03#6 0x018#12 rfl rfl rfl hwin24 hal24
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 i14 := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs9_pc : s9.pc = e.base + 22#64 := by rw [hs9_eq, cpuStep_c_sdsp]; simp [cpuAdvance, hs8_pc, BitVec.add_assoc]
  have hs9_reg (r : Reg) : s9.reg r = s8.reg r := by rw [hs9_eq, cpuStep_c_sdsp]; rfl
  have hs9_mem : s9.mem = store64Mem s7.mem (e.cpu.reg 2#5 - 112#64 + 24#64) 64#64 := by
    rw [hs9_eq, cpuStep_c_sdsp, hs8_reg (by decide), hs7_reg, hs6_reg (by decide), hs5_reg,
        hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp, hs8_t0, hs8_mem]; rfl
  have hs9_load : CodeLoaded e.base s9.mem := by
    rw [hs9_mem]; exact codeLoaded_write64_pres hs7_load (by omega) hstkApart hplaced 24 (by omega) _
  have hs9_out : ∀ p, ¬stack e p → s9.mem p = m p := by
    rw [hs9_mem]; exact outside_stack_store64Mem hbd (by omega) hs7_out 24 (by omega) _
  have hslot9_ra : read64Mem s9.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5 := by
    rw [hs9_mem, read64Mem_store64Mem_disjoint_sub s7.mem _ 24 96 (by omega) (by omega) (by omega) (by omega) _]
    exact hslot7_ra
  have hslot9_out : read64Mem s9.mem (e.cpu.reg 2#5 - 112#64 + 0#64) = addr a.out := by
    rw [hs9_mem, read64Mem_store64Mem_disjoint_sub s7.mem _ 24 0 (by omega) (by omega) (by omega) (by omega) _]
    exact hslot7_out
  have hslot9_size : read64Mem s9.mem (e.cpu.reg 2#5 - 112#64 + 8#64) = 88#64 := by
    rw [hs9_mem, read64Mem_store64Mem_disjoint_sub s7.mem _ 24 8 (by omega) (by omega) (by omega) (by omega) _]
    exact hslot7_size
  have hslot9_off : read64Mem s9.mem (e.cpu.reg 2#5 - 112#64 + 16#64) = 24#64 := by
    rw [hs9_mem, read64Mem_store64Mem_disjoint_sub s7.mem _ 24 16 (by omega) (by omega) (by omega) (by omega) _]
    exact hslot7_off
  have hslot9_cnt : read64Mem s9.mem (e.cpu.reg 2#5 - 112#64 + 24#64) = 64#64 := by
    rw [hs9_mem]; exact read64Mem_store64Mem_hit s7.mem _ (runEnv_stack112_win hr 24 8 (by omega) (by omega)) _
  have hev9 : mkEvent s8 i14 = { pc := e.base + 20#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 24#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs8_pc, hs8_reg, hs7_reg, hs6_reg,
      hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp,
      show ((0x03#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 24#64 from rfl]
  -- 10. i16 @ 0x16: addi t0, sp, 32
  obtain ⟨m10, hs10, hb10, hag10⟩ := step_base_addi hb9 hag9 hplaced hbase8 hs9_load 22 hs9_pc (by decide) (by decide) 0x02010293#32 hword_16 hbase_16 0x020#12 2#5 5#5
    (dec32_part1 m9 hb9.privilege hb9.security).2.2.1
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = cpuStep s9 i16 := ⟨_, rfl⟩
  rw [← hs10_eq] at hag10
  have hs10_pc : s10.pc = e.base + 26#64 := by rw [hs10_eq, cpuStep_itype, cpuPut_pc]; simp [cpuAdvance, hs9_pc, BitVec.add_assoc]
  have hs10_t0 : s10.reg 5#5 = e.cpu.reg 2#5 - 112#64 + 32#64 := by
    rw [hs10_eq, cpuStep_itype, cpuPut_reg_self _ (by decide), hs9_reg, hs8_reg (by decide), hs7_reg,
        hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp]; rfl
  have hs10_reg {r : Reg} (hr5 : r ≠ 5#5) : s10.reg r = s9.reg r := by
    rw [hs10_eq, cpuStep_itype, cpuPut_reg_ne _ hr5]; rfl
  have hs10_mem : s10.mem = s9.mem := by rw [hs10_eq, cpuStep_itype, cpuPut_mem]; rfl
  have hev10 : mkEvent s9 i16 = { pc := e.base + 22#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs9_pc, hs9_reg, hs8_reg, hs7_reg,
      hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  have hpres10 : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs10_reg (by decide), hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg (by decide),
          hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp]; rfl
    all_goals
      (simp (discharger := decide) only [hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg,
         hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg]; rfl)
  have hpost : PhaseAPost e m a s10 :=
    { pc := hs10_pc
      ra := by rw [hs10_reg (by decide), hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg (by decide),
          hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_reg (by decide)]
      sp := by rw [hs10_reg (by decide), hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg (by decide),
          hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp]
      t0 := hs10_t0
      a0 := by rw [hs10_reg (by decide), hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg (by decide),
          hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_reg (by decide), ha0_0]
      a1 := by rw [hs10_reg (by decide), hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg (by decide),
          hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_reg (by decide), ha1_0]
      pres := hpres10
      loaded := by rw [hs10_mem]; exact hs9_load
      outside := fun p hnp => by rw [hs10_mem]; exact hs9_out p hnp
      slotRa := by rw [hs10_mem]; exact hslot9_ra
      slotOut := by rw [hs10_mem]; exact hslot9_out
      slotSize := by rw [hs10_mem]; exact hslot9_size
      slotOff := by rw [hs10_mem]; exact hslot9_off
      slotCnt := by rw [hs10_mem]; exact hslot9_cnt }
  refine ⟨m10, s10, hb10, hag10, hpost, fun mf sf evsTail htail => ?_⟩
  have w9 := SailWalk.step' (by rw [hs9_pc]; exact hne 22 (by omega)) hs10 rfl hs10_eq hag10 htail
  have w8 := SailWalk.step' (by rw [hs8_pc]; exact hne 20 (by omega)) hs9 rfl hs9_eq hag9 w9
  have w7 := SailWalk.step' (by rw [hs7_pc]; exact hne 16 (by omega)) hs8 rfl hs8_eq hag8 w8
  have w6 := SailWalk.step' (by rw [hs6_pc]; exact hne 14 (by omega)) hs7 rfl hs7_eq hag7 w7
  have w5 := SailWalk.step' (by rw [hs5_pc]; exact hne 12 (by omega)) hs6 rfl hs6_eq hag6 w6
  have w4 := SailWalk.step' (by rw [hs4_pc]; exact hne 10 (by omega)) hs5 rfl hs5_eq hag5 w5
  have w3 := SailWalk.step' (by rw [hs3_pc]; exact hne 6 (by omega)) hs4 rfl hs4_eq hag4 w4
  have w2 := SailWalk.step' (by rw [hs2_pc]; exact hne 4 (by omega)) hs3 rfl hs3_eq hag3 w3
  have w1 := SailWalk.step' (by rw [hs1_pc]; exact hne 2 (by omega)) hs2 rfl hs2_eq hag2 w2
  have w0 := SailWalk.step' (by rw [hpc0]; exact hne 0 (by omega)) hs1 rfl hs1_eq hag1 w1
  simpa only [phaseAEvents, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10,
    List.cons_append, List.nil_append] using w0

set_option linter.unusedSimpArgs false in
private theorem run_phaseB {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} (hb0 : ScalarBoard m0) (hag0 : StateAgrees ramWindowPred m0 s0)
    (hp : PhaseAPost e m a s0) :
    ∃ m9 s9, ScalarBoard m9 ∧ StateAgrees ramWindowPred m9 s9 ∧
      PhaseBPost e m a s9 ∧
      (∀ mf sf evsTail, SailWalk e.base (e.base + 112#64) m9 s9 mf sf evsTail →
        SailWalk e.base (e.base + 112#64) m0 s0 mf sf
          (phaseBEvents e.base (e.cpu.reg 2#5) a.left ++ evsTail)) := by
  have hf := hr.hfix; have ha := hr.hadm; have he := hr.hentry
  have hplaced : RAMWindow e.base textSize := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hbd : e.bound = 592 := ha.stackBound
  have hstkRam := runEnv_stackRAM hr
  have hstkApart := run_stkApart hr
  have hne := run_hne_off hplaced
  have hleft_al : a.left % 8 = 0 := he.1
  have hleft_fit : Fits a.left 32 := he.2.1
  have hleft_nstk : ∀ p, Within a.left 32 p → ¬stack e p := fun p hw hs =>
    (ha.stackApart p hs).2.1 (by unfold spec readable; exact Or.inl hw)
  have hleft_win32 : RAMWindow (addr a.left) 32 := by
    have hwp (i : Nat) (hi : i < 32) : RAMWindow (addr (a.left + i)) 1 := by
      have h1 := ha.readPerm (addr (a.left + i)) (by
        refine Or.inl ?_
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hleft_fit; omega)]
        omega)
      rw [hf.2.2.2.2.2.2.2.2.1, ramWindowPred, decide_eq_true_eq] at h1; exact h1
    have h0 := hwp 0 (by omega); have h31 := hwp 31 (by omega)
    unfold RAMWindow addr at h0 h31 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hleft_fit; omega)] at h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hleft_fit; omega)] at h31
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hleft_fit; omega)]
    exact ⟨h0.1, by omega⟩
  have hleft_win (off : Nat) (hoff : off + 8 ≤ 32) : RAMWindow (addr a.left + BitVec.ofNat 64 off) 8 :=
    buf_ptr_win hleft_win32 off hoff
  have hleft_a8 (off : Nat) (hoff : off + 8 ≤ 32) (hoff8 : off % 8 = 0) :
      (addr a.left + BitVec.ofNat 64 off).toNat % 8 = 0 :=
    buf_ptr_aligned hleft_al hleft_win32 hleft_fit off hoff hoff8
  -- 1. i1a @ 0x1a: ld a6, 0(a0)
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_base_load8 hb0 hag0 hplaced hbase8 hp.loaded 26 hp.pc (by decide) (by decide) 0x00053803#32 hword_1a hbase_1a 0x000#12 10#5 16#5
    (dec32_part2 m0 hb0.privilege hb0.security).1
    (by rw [hp.a0]; simpa only [show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl] using hleft_win 0 (by omega))
    (by rw [hp.a0]; simpa only [show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl] using hleft_a8 0 (by omega) (by decide))
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s0 i1a := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 30#64 := by rw [hs1_eq, cpuStep_load8, cpuPut_pc]; simp [cpuAdvance, hp.pc, BitVec.add_assoc]
  have hs1_a6 : s1.reg 16#5 = read64Mem m (addr a.left + 0#64) := by
    rw [hs1_eq, cpuStep_load8, cpuPut_reg_self _ (by decide), hp.a0,
        show (0x000#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 0 from rfl]
    exact read64Mem_outside_eq hp.outside hleft_fit (off := 0) (by omega) hleft_nstk
  have hs1_reg {r : Reg} (hr16 : r ≠ 16#5) : s1.reg r = s0.reg r := by
    rw [hs1_eq, cpuStep_load8, cpuPut_reg_ne _ hr16]; rfl
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_eq, cpuStep_load8, cpuPut_mem]; rfl
  have hev1 : mkEvent s0 i1a = { pc := e.base + 26#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨false, addr a.left + 0#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hp.pc, hp.sp, hp.a0]
  -- 2. i1e @ 0x1e: ld a7, 8(a0)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_base_load8 hb1 hag1 hplaced hbase8 (by rw [hs1_mem]; exact hp.loaded) 30 hs1_pc (by decide) (by decide) 0x00853883#32 hword_1e hbase_1e 0x008#12 10#5 17#5
    (dec32_part2 m1 hb1.privilege hb1.security).2.1
    (by rw [hs1_reg (by decide), hp.a0]; exact hleft_win 8 (by omega))
    (by rw [hs1_reg (by decide), hp.a0]; exact hleft_a8 8 (by omega) (by decide))
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i1e := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 34#64 := by rw [hs2_eq, cpuStep_load8, cpuPut_pc]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_a7 : s2.reg 17#5 = read64Mem m (addr a.left + 8#64) := by
    rw [hs2_eq, cpuStep_load8, cpuPut_reg_self _ (by decide), hs1_reg (by decide), hp.a0, hs1_mem, show (0x008#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 8 from rfl]
    exact read64Mem_outside_eq hp.outside hleft_fit (off := 8) (by omega) hleft_nstk
  have hs2_reg {r : Reg} (hr17 : r ≠ 17#5) : s2.reg r = s1.reg r := by
    rw [hs2_eq, cpuStep_load8, cpuPut_reg_ne _ hr17]; rfl
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_eq, cpuStep_load8, cpuPut_mem]; exact hs1_mem
  have hev2 : mkEvent s1 i1e = { pc := e.base + 30#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨false, addr a.left + 8#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs1_pc, hs1_reg, hp.sp, hp.a0]
  -- 3. i22 @ 0x22: sd a6, 0(t0) -> sp1 + 32
  have hwin32 : RAMWindow (s2.reg 5#5 + (0x000#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs2_reg (by decide), hs1_reg (by decide), hp.t0, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact runEnv_stack112_win hr 32 8 (by omega) (by omega)
  have hal32 : (s2.reg 5#5 + (0x000#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs2_reg (by decide), hs1_reg (by decide), hp.t0, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact runEnv_stack_aligned hr 32 (by omega) (by decide)
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_base_store8 hb2 hag2 hplaced hbase8 (by rw [hs2_mem]; exact hp.loaded) 34 hs2_pc (by decide) (by decide) 0x0102b023#32 hword_22 hbase_22 0x000#12 16#5 5#5
    (dec32_part3 m2 hb2.privilege hb2.security).2.2.1 hwin32 hal32
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i22 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 38#64 := by rw [hs3_eq, cpuStep_store8]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_store8]; rfl
  have hs3_mem : s3.mem = store64Mem s0.mem (e.cpu.reg 2#5 - 112#64 + 32#64) (read64Mem m (addr a.left + 0#64)) := by
    rw [hs3_eq, cpuStep_store8, hs2_reg (by decide), hs1_reg (by decide), hp.t0, hs2_reg (by decide), hs1_a6, hs2_mem]
    simp
  have hs3_load : CodeLoaded e.base s3.mem := by
    rw [hs3_mem]; exact codeLoaded_write64_pres hp.loaded (by omega) hstkApart hplaced 32 (by omega) _
  have hs3_out : ∀ p, ¬stack e p → s3.mem p = m p := by
    rw [hs3_mem]; exact outside_stack_store64Mem hbd (by omega) hp.outside 32 (by omega) _
  have hslot3_l0 : read64Mem s3.mem (e.cpu.reg 2#5 - 112#64 + 32#64) = read64Mem m (addr a.left + 0#64) := by
    rw [hs3_mem]; exact read64Mem_store64Mem_hit s0.mem _ (runEnv_stack112_win hr 32 8 (by omega) (by omega)) _
  have hev3 : mkEvent s2 i22 = { pc := e.base + 34#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 32#64 + 0#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs2_pc, hs2_reg, hs1_reg, hp.sp, hp.t0]
  -- 4. i26 @ 0x26: sd a7, 8(t0) -> sp1 + 40
  have hwin40 : RAMWindow (s3.reg 5#5 + (0x008#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.t0, show (0x008#12 : BitVec 12).signExtend 64 = 8#64 from rfl, BitVec.add_assoc, show 32#64 + 8#64 = 40#64 from rfl]
    exact runEnv_stack112_win hr 40 8 (by omega) (by omega)
  have hal40 : (s3.reg 5#5 + (0x008#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.t0, show (0x008#12 : BitVec 12).signExtend 64 = 8#64 from rfl, BitVec.add_assoc, show 32#64 + 8#64 = 40#64 from rfl]
    exact runEnv_stack_aligned hr 40 (by omega) (by decide)
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_base_store8 hb3 hag3 hplaced hbase8 hs3_load 38 hs3_pc (by decide) (by decide) 0x0112b423#32 hword_26 hbase_26 0x008#12 17#5 5#5
    (dec32_part3 m3 hb3.privilege hb3.security).2.2.2.1 hwin40 hal40
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 i26 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + 42#64 := by rw [hs4_eq, cpuStep_store8]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_store8]; rfl
  have hs4_mem : s4.mem = store64Mem s3.mem (e.cpu.reg 2#5 - 112#64 + 40#64) (read64Mem m (addr a.left + 8#64)) := by
    rw [hs4_eq, cpuStep_store8, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.t0,
        hs3_reg, hs2_a7, BitVec.add_assoc]; rfl
  have hs4_load : CodeLoaded e.base s4.mem := by
    rw [hs4_mem]; exact codeLoaded_write64_pres hs3_load (by omega) hstkApart hplaced 40 (by omega) _
  have hs4_out : ∀ p, ¬stack e p → s4.mem p = m p := by
    rw [hs4_mem]; exact outside_stack_store64Mem hbd (by omega) hs3_out 40 (by omega) _
  have hslot4_l1 : read64Mem s4.mem (e.cpu.reg 2#5 - 112#64 + 40#64) = read64Mem m (addr a.left + 8#64) := by
    rw [hs4_mem]; exact read64Mem_store64Mem_hit s3.mem _ (runEnv_stack112_win hr 40 8 (by omega) (by omega)) _
  have hev4 : mkEvent s3 i26 = { pc := e.base + 38#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 32#64 + 8#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs3_pc, hs3_reg, hs2_reg, hs1_reg, hp.sp, hp.t0]
  -- 5. i2a @ 0x2a: ld a6, 16(a0)
  obtain ⟨m5, hs5, hb5, hag5⟩ := step_base_load8 hb4 hag4 hplaced hbase8 hs4_load 42 hs4_pc (by decide) (by decide) 0x01053803#32 hword_2a hbase_2a 0x010#12 10#5 16#5
    (dec32_part2 m4 hb4.privilege hb4.security).2.2.1
    (by rw [hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.a0]; exact hleft_win 16 (by omega))
    (by rw [hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.a0]; exact hleft_a8 16 (by omega) (by decide))
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 i2a := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.base + 46#64 := by rw [hs5_eq, cpuStep_load8, cpuPut_pc]; simp [cpuAdvance, hs4_pc, BitVec.add_assoc]
  have hs5_a6 : s5.reg 16#5 = read64Mem m (addr a.left + 16#64) := by
    rw [hs5_eq, cpuStep_load8, cpuPut_reg_self _ (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.a0, show (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 16 from rfl]
    exact read64Mem_outside_eq hs4_out hleft_fit (off := 16) (by omega) hleft_nstk
  have hs5_reg {r : Reg} (hr16 : r ≠ 16#5) : s5.reg r = s4.reg r := by
    rw [hs5_eq, cpuStep_load8, cpuPut_reg_ne _ hr16]; rfl
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq, cpuStep_load8, cpuPut_mem]; rfl
  have hev5 : mkEvent s4 i2a = { pc := e.base + 42#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨false, addr a.left + 16#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs4_pc, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hp.sp, hp.a0]
  -- 6. i2e @ 0x2e: ld a7, 24(a0)
  obtain ⟨m6, hs6, hb6, hag6⟩ := step_base_load8 hb5 hag5 hplaced hbase8 (by rw [hs5_mem]; exact hs4_load) 46 hs5_pc (by decide) (by decide) 0x01853883#32 hword_2e hbase_2e 0x018#12 10#5 17#5
    (dec32_part2 m5 hb5.privilege hb5.security).2.2.2.1
    (by rw [hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.a0]; exact hleft_win 24 (by omega))
    (by rw [hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.a0]; exact hleft_a8 24 (by omega) (by decide))
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 i2e := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hs6_pc : s6.pc = e.base + 50#64 := by rw [hs6_eq, cpuStep_load8, cpuPut_pc]; simp [cpuAdvance, hs5_pc, BitVec.add_assoc]
  have hs6_a7 : s6.reg 17#5 = read64Mem m (addr a.left + 24#64) := by
    rw [hs6_eq, cpuStep_load8, cpuPut_reg_self _ (by decide), hs5_reg (by decide), hs4_reg, hs3_reg,
        hs2_reg (by decide), hs1_reg (by decide), hp.a0, hs5_mem, show (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 from rfl]
    exact read64Mem_outside_eq hs4_out hleft_fit (off := 24) (by omega) hleft_nstk
  have hs6_reg {r : Reg} (hr17 : r ≠ 17#5) : s6.reg r = s5.reg r := by
    rw [hs6_eq, cpuStep_load8, cpuPut_reg_ne _ hr17]; rfl
  have hs6_mem : s6.mem = s4.mem := by rw [hs6_eq, cpuStep_load8, cpuPut_mem]; exact hs5_mem
  have hev6 : mkEvent s5 i2e = { pc := e.base + 46#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨false, addr a.left + 24#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs5_pc, hs5_reg, hs4_reg, hs3_reg,
      hs2_reg, hs1_reg, hp.sp, hp.a0]
  -- 7. i32 @ 0x32: sd a6, 16(t0) -> sp1 + 48
  have hwin48 : RAMWindow (s6.reg 5#5 + (0x010#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hp.t0, show (0x010#12 : BitVec 12).signExtend 64 = 16#64 from rfl, BitVec.add_assoc, show 32#64 + 16#64 = 48#64 from rfl]
    exact runEnv_stack112_win hr 48 8 (by omega) (by omega)
  have hal48 : (s6.reg 5#5 + (0x010#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hp.t0, show (0x010#12 : BitVec 12).signExtend 64 = 16#64 from rfl, BitVec.add_assoc, show 32#64 + 16#64 = 48#64 from rfl]
    exact runEnv_stack_aligned hr 48 (by omega) (by decide)
  obtain ⟨m7, hs7, hb7, hag7⟩ := step_base_store8 hb6 hag6 hplaced hbase8 (by rw [hs6_mem]; exact hs4_load) 50 hs6_pc (by decide) (by decide) 0x0102b823#32 hword_32 hbase_32 0x010#12 16#5 5#5
    (dec32_part3 m6 hb6.privilege hb6.security).2.2.2.2.1 hwin48 hal48
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 i32 := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  have hs7_pc : s7.pc = e.base + 54#64 := by rw [hs7_eq, cpuStep_store8]; simp [cpuAdvance, hs6_pc, BitVec.add_assoc]
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by rw [hs7_eq, cpuStep_store8]; rfl
  have hs7_mem : s7.mem = store64Mem s4.mem (e.cpu.reg 2#5 - 112#64 + 48#64) (read64Mem m (addr a.left + 16#64)) := by
    rw [hs7_eq, cpuStep_store8, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg,
        hs2_reg (by decide), hs1_reg (by decide), hp.t0, hs6_reg (by decide), hs5_a6, hs6_mem, BitVec.add_assoc]; rfl
  have hs7_load : CodeLoaded e.base s7.mem := by
    rw [hs7_mem]; exact codeLoaded_write64_pres hs4_load (by omega) hstkApart hplaced 48 (by omega) _
  have hs7_out : ∀ p, ¬stack e p → s7.mem p = m p := by
    rw [hs7_mem]; exact outside_stack_store64Mem hbd (by omega) hs4_out 48 (by omega) _
  have hslot7_l2 : read64Mem s7.mem (e.cpu.reg 2#5 - 112#64 + 48#64) = read64Mem m (addr a.left + 16#64) := by
    rw [hs7_mem]; exact read64Mem_store64Mem_hit s4.mem _ (runEnv_stack112_win hr 48 8 (by omega) (by omega)) _
  have hev7 : mkEvent s6 i32 = { pc := e.base + 50#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 32#64 + 16#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs6_pc, hs6_reg, hs5_reg, hs4_reg,
      hs3_reg, hs2_reg, hs1_reg, hp.sp, hp.t0]
  -- 8. i36 @ 0x36: sd a7, 24(t0) -> sp1 + 56
  have hwin56 : RAMWindow (s7.reg 5#5 + (0x018#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide),
        hs1_reg (by decide), hp.t0, show (0x018#12 : BitVec 12).signExtend 64 = 24#64 from rfl, BitVec.add_assoc, show 32#64 + 24#64 = 56#64 from rfl]
    exact runEnv_stack112_win hr 56 8 (by omega) (by omega)
  have hal56 : (s7.reg 5#5 + (0x018#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide),
        hs1_reg (by decide), hp.t0, show (0x018#12 : BitVec 12).signExtend 64 = 24#64 from rfl, BitVec.add_assoc, show 32#64 + 24#64 = 56#64 from rfl]
    exact runEnv_stack_aligned hr 56 (by omega) (by decide)
  obtain ⟨m8, hs8, hb8, hag8⟩ := step_base_store8 hb7 hag7 hplaced hbase8 hs7_load 54 hs7_pc (by decide) (by decide) 0x0112bc23#32 hword_36 hbase_36 0x018#12 17#5 5#5
    (dec32_part3 m7 hb7.privilege hb7.security).2.2.2.2.2 hwin56 hal56
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 i36 := ⟨_, rfl⟩
  rw [← hs8_eq] at hag8
  have hs8_pc : s8.pc = e.base + 58#64 := by rw [hs8_eq, cpuStep_store8]; simp [cpuAdvance, hs7_pc, BitVec.add_assoc]
  have hs8_reg (r : Reg) : s8.reg r = s7.reg r := by rw [hs8_eq, cpuStep_store8]; rfl
  have hs8_mem : s8.mem = store64Mem s7.mem (e.cpu.reg 2#5 - 112#64 + 56#64) (read64Mem m (addr a.left + 24#64)) := by
    rw [hs8_eq, cpuStep_store8, hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg,
        hs2_reg (by decide), hs1_reg (by decide), hp.t0, hs7_reg, hs6_a7, BitVec.add_assoc]; rfl
  have hs8_load : CodeLoaded e.base s8.mem := by
    rw [hs8_mem]; exact codeLoaded_write64_pres hs7_load (by omega) hstkApart hplaced 56 (by omega) _
  have hs8_out : ∀ p, ¬stack e p → s8.mem p = m p := by
    rw [hs8_mem]; exact outside_stack_store64Mem hbd (by omega) hs7_out 56 (by omega) _
  have hev8 : mkEvent s7 i36 = { pc := e.base + 54#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 32#64 + 24#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs7_pc, hs7_reg, hs6_reg, hs5_reg,
      hs4_reg, hs3_reg, hs2_reg, hs1_reg, hp.sp, hp.t0]
  -- 9. i3a @ 0x3a: addi t0, sp, 64
  obtain ⟨m9, hs9, hb9, hag9⟩ := step_base_addi hb8 hag8 hplaced hbase8 hs8_load 58 hs8_pc (by decide) (by decide) 0x04010293#32 hword_3a hbase_3a 0x040#12 2#5 5#5
    (dec32_part1 m8 hb8.privilege hb8.security).2.2.2.1
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 i3a := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs9_pc : s9.pc = e.base + 62#64 := by rw [hs9_eq, cpuStep_itype, cpuPut_pc]; simp [cpuAdvance, hs8_pc, BitVec.add_assoc]
  have hs9_t0 : s9.reg 5#5 = e.cpu.reg 2#5 - 112#64 + 64#64 := by
    rw [hs9_eq, cpuStep_itype, cpuPut_reg_self _ (by decide), hs8_reg, hs7_reg, hs6_reg (by decide),
        hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.sp]; rfl
  have hs9_reg {r : Reg} (hr5 : r ≠ 5#5) : s9.reg r = s8.reg r := by
    rw [hs9_eq, cpuStep_itype, cpuPut_reg_ne _ hr5]; rfl
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_eq, cpuStep_itype, cpuPut_mem]; rfl
  have hev9 : mkEvent s8 i3a = { pc := e.base + 58#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs8_pc, hs8_reg, hs7_reg, hs6_reg,
      hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hp.sp]
  -- Disjointness across writes at {32, 40, 48, 56}
  have disj_s9 (k : Nat) (hk : k + 8 ≤ 112) (d1 : 32 + 8 ≤ k ∨ k + 8 ≤ 32)
      (d2 : 40 + 8 ≤ k ∨ k + 8 ≤ 40) (d3 : 48 + 8 ≤ k ∨ k + 8 ≤ 48) (d4 : 56 + 8 ≤ k ∨ k + 8 ≤ 56) :
      read64Mem s9.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 k) =
        read64Mem s0.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 k) := by
    rw [hs9_mem, hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem _ 56 k (by omega) (by omega) hk d4 _]
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem _ 48 k (by omega) (by omega) hk d3 _]
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem _ 40 k (by omega) (by omega) hk d2 _]
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s0.mem _ 32 k (by omega) (by omega) hk d1 _]
  have hpres9 : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    have hinv := hp.pres r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa (discharger := decide) only [hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg,
        hs3_reg, hs2_reg, hs1_reg] using hinv
  have hpost : PhaseBPost e m a s9 :=
    { pc := hs9_pc
      ra := by rw [hs9_reg (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide),
          hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.ra]
      sp := by rw [hs9_reg (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide),
          hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.sp]
      t0 := hs9_t0
      a1 := by rw [hs9_reg (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide),
          hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.a1]
      pres := hpres9
      loaded := by rw [hs9_mem]; exact hs8_load
      outside := fun p hnp => by rw [hs9_mem]; exact hs8_out p hnp
      slotRa := by rw [disj_s9 96 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.slotRa
      slotOut := by rw [disj_s9 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.slotOut
      slotSize := by rw [disj_s9 8 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.slotSize
      slotOff := by rw [disj_s9 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.slotOff
      slotCnt := by rw [disj_s9 24 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.slotCnt
      left0 := by
        rw [hs9_mem, hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem _ 56 32 (by omega) (by omega) (by omega) (by omega) _]
        rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem _ 48 32 (by omega) (by omega) (by omega) (by omega) _]
        rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem _ 40 32 (by omega) (by omega) (by omega) (by omega) _]
        exact hslot3_l0
      left1 := by
        rw [hs9_mem, hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem _ 56 40 (by omega) (by omega) (by omega) (by omega) _]
        rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem _ 48 40 (by omega) (by omega) (by omega) (by omega) _]
        exact hslot4_l1
      left2 := by
        rw [hs9_mem, hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem _ 56 48 (by omega) (by omega) (by omega) (by omega) _]
        exact hslot7_l2
      left3 := by
        rw [hs9_mem, hs8_mem]; exact read64Mem_store64Mem_hit s7.mem _ (runEnv_stack112_win hr 56 8 (by omega) (by omega)) _ }
  refine ⟨m9, s9, hb9, hag9, hpost, fun mf sf evsTail htail => ?_⟩
  have w8 := SailWalk.step' (by rw [hs8_pc]; exact hne 58 (by omega)) hs9 rfl hs9_eq hag9 htail
  have w7 := SailWalk.step' (by rw [hs7_pc]; exact hne 54 (by omega)) hs8 rfl hs8_eq hag8 w8
  have w6 := SailWalk.step' (by rw [hs6_pc]; exact hne 50 (by omega)) hs7 rfl hs7_eq hag7 w7
  have w5 := SailWalk.step' (by rw [hs5_pc]; exact hne 46 (by omega)) hs6 rfl hs6_eq hag6 w6
  have w4 := SailWalk.step' (by rw [hs4_pc]; exact hne 42 (by omega)) hs5 rfl hs5_eq hag5 w5
  have w3 := SailWalk.step' (by rw [hs3_pc]; exact hne 38 (by omega)) hs4 rfl hs4_eq hag4 w4
  have w2 := SailWalk.step' (by rw [hs2_pc]; exact hne 34 (by omega)) hs3 rfl hs3_eq hag3 w3
  have w1 := SailWalk.step' (by rw [hs1_pc]; exact hne 30 (by omega)) hs2 rfl hs2_eq hag2 w2
  have w0 := SailWalk.step' (by rw [hp.pc]; exact hne 26 (by omega)) hs1 rfl hs1_eq hag1 w1
  simpa only [phaseBEvents, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9,
    List.cons_append, List.nil_append] using w0

set_option linter.unusedSimpArgs false in
private theorem run_phaseC {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} (hb0 : ScalarBoard m0) (hag0 : StateAgrees ramWindowPred m0 s0)
    (hp : PhaseBPost e m a s0) :
    ∃ m12 s12, ScalarBoard m12 ∧ StateAgrees ramWindowPred m12 s12 ∧
      ShaEntryState e m a s12 ∧
      (∀ mf sf evsTail, SailWalk e.base (e.base + 112#64) m12 s12 mf sf evsTail →
        SailWalk e.base (e.base + 112#64) m0 s0 mf sf
          (phaseCEvents e.base (e.cpu.reg 2#5) a.right ++ evsTail)) := by
  have hf := hr.hfix; have ha := hr.hadm; have he := hr.hentry
  have hplaced : RAMWindow e.base textSize := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hbd : e.bound = 592 := ha.stackBound
  have hstkRam := runEnv_stackRAM hr
  have hstkApart := run_stkApart hr
  have hne := run_hne_off hplaced
  have hright_al : a.right % 8 = 0 := he.2.2.1
  have hright_fit : Fits a.right 32 := he.2.2.2.1
  have hright_nstk : ∀ p, Within a.right 32 p → ¬stack e p := fun p hw hs =>
    (ha.stackApart p hs).2.1 (by unfold spec readable; exact Or.inr hw)
  have hright_win32 : RAMWindow (addr a.right) 32 := by
    have hwp (i : Nat) (hi : i < 32) : RAMWindow (addr (a.right + i)) 1 := by
      have h1 := ha.readPerm (addr (a.right + i)) (by
        refine Or.inr ?_
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hright_fit; omega)]
        omega)
      rw [hf.2.2.2.2.2.2.2.2.1, ramWindowPred, decide_eq_true_eq] at h1; exact h1
    have h0 := hwp 0 (by omega); have h31 := hwp 31 (by omega)
    unfold RAMWindow addr at h0 h31 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hright_fit; omega)] at h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hright_fit; omega)] at h31
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hright_fit; omega)]
    exact ⟨h0.1, by omega⟩
  have hright_win (off : Nat) (hoff : off + 8 ≤ 32) : RAMWindow (addr a.right + BitVec.ofNat 64 off) 8 :=
    buf_ptr_win hright_win32 off hoff
  have hright_a8 (off : Nat) (hoff : off + 8 ≤ 32) (hoff8 : off % 8 = 0) :
      (addr a.right + BitVec.ofNat 64 off).toNat % 8 = 0 :=
    buf_ptr_aligned hright_al hright_win32 hright_fit off hoff hoff8
  -- 1. i3e @ 0x3e: ld a6, 0(a1)
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_base_load8 hb0 hag0 hplaced hbase8 hp.loaded 62 hp.pc (by decide) (by decide) 0x0005b803#32 hword_3e hbase_3e 0x000#12 11#5 16#5
    (dec32_part2 m0 hb0.privilege hb0.security).2.2.2.2.1
    (by rw [hp.a1]; simpa only [show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl] using hright_win 0 (by omega))
    (by rw [hp.a1]; simpa only [show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl] using hright_a8 0 (by omega) (by decide))
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s0 i3e := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 66#64 := by rw [hs1_eq, cpuStep_load8, cpuPut_pc]; simp [cpuAdvance, hp.pc, BitVec.add_assoc]
  have hs1_a6 : s1.reg 16#5 = read64Mem m (addr a.right + 0#64) := by
    rw [hs1_eq, cpuStep_load8, cpuPut_reg_self _ (by decide), hp.a1,
        show (0x000#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 0 from rfl]
    exact read64Mem_outside_eq hp.outside hright_fit (off := 0) (by omega) hright_nstk
  have hs1_reg {r : Reg} (hr16 : r ≠ 16#5) : s1.reg r = s0.reg r := by
    rw [hs1_eq, cpuStep_load8, cpuPut_reg_ne _ hr16]; rfl
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_eq, cpuStep_load8, cpuPut_mem]; rfl
  have hev1 : mkEvent s0 i3e = { pc := e.base + 62#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨false, addr a.right + 0#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hp.pc, hp.sp, hp.a1]
  -- 2. i42 @ 0x42: ld a7, 8(a1)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_base_load8 hb1 hag1 hplaced hbase8 (by rw [hs1_mem]; exact hp.loaded) 66 hs1_pc (by decide) (by decide) 0x0085b883#32 hword_42 hbase_42 0x008#12 11#5 17#5
    (dec32_part2 m1 hb1.privilege hb1.security).2.2.2.2.2
    (by rw [hs1_reg (by decide), hp.a1]; exact hright_win 8 (by omega))
    (by rw [hs1_reg (by decide), hp.a1]; exact hright_a8 8 (by omega) (by decide))
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i42 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 70#64 := by rw [hs2_eq, cpuStep_load8, cpuPut_pc]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_a7 : s2.reg 17#5 = read64Mem m (addr a.right + 8#64) := by
    rw [hs2_eq, cpuStep_load8, cpuPut_reg_self _ (by decide), hs1_reg (by decide), hp.a1, hs1_mem, show (0x008#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 8 from rfl]
    exact read64Mem_outside_eq hp.outside hright_fit (off := 8) (by omega) hright_nstk
  have hs2_reg {r : Reg} (hr17 : r ≠ 17#5) : s2.reg r = s1.reg r := by
    rw [hs2_eq, cpuStep_load8, cpuPut_reg_ne _ hr17]; rfl
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_eq, cpuStep_load8, cpuPut_mem]; exact hs1_mem
  have hev2 : mkEvent s1 i42 = { pc := e.base + 66#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨false, addr a.right + 8#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs1_pc, hs1_reg, hp.sp, hp.a1]
  -- 3. i46 @ 0x46: sd a6, 0(t0) -> sp1 + 64
  have hwin64 : RAMWindow (s2.reg 5#5 + (0x000#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs2_reg (by decide), hs1_reg (by decide), hp.t0, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact runEnv_stack112_win hr 64 8 (by omega) (by omega)
  have hal64 : (s2.reg 5#5 + (0x000#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs2_reg (by decide), hs1_reg (by decide), hp.t0, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact runEnv_stack_aligned hr 64 (by omega) (by decide)
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_base_store8 hb2 hag2 hplaced hbase8 (by rw [hs2_mem]; exact hp.loaded) 70 hs2_pc (by decide) (by decide) 0x0102b023#32 hword_46 hbase_46 0x000#12 16#5 5#5
    (dec32_part3 m2 hb2.privilege hb2.security).2.2.1 hwin64 hal64
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i22 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 74#64 := by rw [hs3_eq, cpuStep_store8]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_store8]; rfl
  have hs3_mem : s3.mem = store64Mem s0.mem (e.cpu.reg 2#5 - 112#64 + 64#64) (read64Mem m (addr a.right + 0#64)) := by
    rw [hs3_eq, cpuStep_store8, hs2_reg (by decide), hs1_reg (by decide), hp.t0, hs2_reg (by decide), hs1_a6, hs2_mem]; simp
  have hs3_load : CodeLoaded e.base s3.mem := by
    rw [hs3_mem]; exact codeLoaded_write64_pres hp.loaded (by omega) hstkApart hplaced 64 (by omega) _
  have hs3_out : ∀ p, ¬stack e p → s3.mem p = m p := by
    rw [hs3_mem]; exact outside_stack_store64Mem hbd (by omega) hp.outside 64 (by omega) _
  have hslot3_r0 : read64Mem s3.mem (e.cpu.reg 2#5 - 112#64 + 64#64) = read64Mem m (addr a.right + 0#64) := by
    rw [hs3_mem]; exact read64Mem_store64Mem_hit s0.mem _ (runEnv_stack112_win hr 64 8 (by omega) (by omega)) _
  have hev3 : mkEvent s2 i22 = { pc := e.base + 70#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 64#64 + 0#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs2_pc, hs2_reg, hs1_reg, hp.sp, hp.t0]
  -- 4. i4a @ 0x4a: sd a7, 8(t0) -> sp1 + 72
  have hwin72 : RAMWindow (s3.reg 5#5 + (0x008#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.t0, show (0x008#12 : BitVec 12).signExtend 64 = 8#64 from rfl, BitVec.add_assoc, show 64#64 + 8#64 = 72#64 from rfl]
    exact runEnv_stack112_win hr 72 8 (by omega) (by omega)
  have hal72 : (s3.reg 5#5 + (0x008#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.t0, show (0x008#12 : BitVec 12).signExtend 64 = 8#64 from rfl, BitVec.add_assoc, show 64#64 + 8#64 = 72#64 from rfl]
    exact runEnv_stack_aligned hr 72 (by omega) (by decide)
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_base_store8 hb3 hag3 hplaced hbase8 hs3_load 74 hs3_pc (by decide) (by decide) 0x0112b423#32 hword_4a hbase_4a 0x008#12 17#5 5#5
    (dec32_part3 m3 hb3.privilege hb3.security).2.2.2.1 hwin72 hal72
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 i26 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + 78#64 := by rw [hs4_eq, cpuStep_store8]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_store8]; rfl
  have hs4_mem : s4.mem = store64Mem s3.mem (e.cpu.reg 2#5 - 112#64 + 72#64) (read64Mem m (addr a.right + 8#64)) := by
    rw [hs4_eq, cpuStep_store8, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.t0,
        hs3_reg, hs2_a7, BitVec.add_assoc]; rfl
  have hs4_load : CodeLoaded e.base s4.mem := by
    rw [hs4_mem]; exact codeLoaded_write64_pres hs3_load (by omega) hstkApart hplaced 72 (by omega) _
  have hs4_out : ∀ p, ¬stack e p → s4.mem p = m p := by
    rw [hs4_mem]; exact outside_stack_store64Mem hbd (by omega) hs3_out 72 (by omega) _
  have hslot4_r1 : read64Mem s4.mem (e.cpu.reg 2#5 - 112#64 + 72#64) = read64Mem m (addr a.right + 8#64) := by
    rw [hs4_mem]; exact read64Mem_store64Mem_hit s3.mem _ (runEnv_stack112_win hr 72 8 (by omega) (by omega)) _
  have hev4 : mkEvent s3 i26 = { pc := e.base + 74#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 64#64 + 8#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs3_pc, hs3_reg, hs2_reg, hs1_reg, hp.sp, hp.t0]
  -- 5. i4e @ 0x4e: ld a6, 16(a1)
  obtain ⟨m5, hs5, hb5, hag5⟩ := step_base_load8 hb4 hag4 hplaced hbase8 hs4_load 78 hs4_pc (by decide) (by decide) 0x0105b803#32 hword_4e hbase_4e 0x010#12 11#5 16#5
    (dec32_part3 m4 hb4.privilege hb4.security).1
    (by rw [hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.a1]; exact hright_win 16 (by omega))
    (by rw [hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.a1]; exact hright_a8 16 (by omega) (by decide))
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 i4e := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.base + 82#64 := by rw [hs5_eq, cpuStep_load8, cpuPut_pc]; simp [cpuAdvance, hs4_pc, BitVec.add_assoc]
  have hs5_a6 : s5.reg 16#5 = read64Mem m (addr a.right + 16#64) := by
    rw [hs5_eq, cpuStep_load8, cpuPut_reg_self _ (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.a1, show (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 16 from rfl]
    exact read64Mem_outside_eq hs4_out hright_fit (off := 16) (by omega) hright_nstk
  have hs5_reg {r : Reg} (hr16 : r ≠ 16#5) : s5.reg r = s4.reg r := by
    rw [hs5_eq, cpuStep_load8, cpuPut_reg_ne _ hr16]; rfl
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq, cpuStep_load8, cpuPut_mem]; rfl
  have hev5 : mkEvent s4 i4e = { pc := e.base + 78#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨false, addr a.right + 16#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs4_pc, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hp.sp, hp.a1]
  -- 6. i52 @ 0x52: ld a7, 24(a1)
  obtain ⟨m6, hs6, hb6, hag6⟩ := step_base_load8 hb5 hag5 hplaced hbase8 (by rw [hs5_mem]; exact hs4_load) 82 hs5_pc (by decide) (by decide) 0x0185b883#32 hword_52 hbase_52 0x018#12 11#5 17#5
    (dec32_part3 m5 hb5.privilege hb5.security).2.1
    (by rw [hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.a1]; exact hright_win 24 (by omega))
    (by rw [hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.a1]; exact hright_a8 24 (by omega) (by decide))
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 i52 := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hs6_pc : s6.pc = e.base + 86#64 := by rw [hs6_eq, cpuStep_load8, cpuPut_pc]; simp [cpuAdvance, hs5_pc, BitVec.add_assoc]
  have hs6_a7 : s6.reg 17#5 = read64Mem m (addr a.right + 24#64) := by
    rw [hs6_eq, cpuStep_load8, cpuPut_reg_self _ (by decide), hs5_reg (by decide), hs4_reg, hs3_reg,
        hs2_reg (by decide), hs1_reg (by decide), hp.a1, hs5_mem, show (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 from rfl]
    exact read64Mem_outside_eq hs4_out hright_fit (off := 24) (by omega) hright_nstk
  have hs6_reg {r : Reg} (hr17 : r ≠ 17#5) : s6.reg r = s5.reg r := by
    rw [hs6_eq, cpuStep_load8, cpuPut_reg_ne _ hr17]; rfl
  have hs6_mem : s6.mem = s4.mem := by rw [hs6_eq, cpuStep_load8, cpuPut_mem]; exact hs5_mem
  have hev6 : mkEvent s5 i52 = { pc := e.base + 82#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨false, addr a.right + 24#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs5_pc, hs5_reg, hs4_reg, hs3_reg,
      hs2_reg, hs1_reg, hp.sp, hp.a1]
  -- 7. i56 @ 0x56: sd a6, 16(t0) -> sp1 + 80
  have hwin80 : RAMWindow (s6.reg 5#5 + (0x010#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hp.t0, show (0x010#12 : BitVec 12).signExtend 64 = 16#64 from rfl, BitVec.add_assoc, show 64#64 + 16#64 = 80#64 from rfl]
    exact runEnv_stack112_win hr 80 8 (by omega) (by omega)
  have hal80 : (s6.reg 5#5 + (0x010#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hp.t0, show (0x010#12 : BitVec 12).signExtend 64 = 16#64 from rfl, BitVec.add_assoc, show 64#64 + 16#64 = 80#64 from rfl]
    exact runEnv_stack_aligned hr 80 (by omega) (by decide)
  obtain ⟨m7, hs7, hb7, hag7⟩ := step_base_store8 hb6 hag6 hplaced hbase8 (by rw [hs6_mem]; exact hs4_load) 86 hs6_pc (by decide) (by decide) 0x0102b823#32 hword_56 hbase_56 0x010#12 16#5 5#5
    (dec32_part3 m6 hb6.privilege hb6.security).2.2.2.2.1 hwin80 hal80
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 i32 := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  have hs7_pc : s7.pc = e.base + 90#64 := by rw [hs7_eq, cpuStep_store8]; simp [cpuAdvance, hs6_pc, BitVec.add_assoc]
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by rw [hs7_eq, cpuStep_store8]; rfl
  have hs7_mem : s7.mem = store64Mem s4.mem (e.cpu.reg 2#5 - 112#64 + 80#64) (read64Mem m (addr a.right + 16#64)) := by
    rw [hs7_eq, cpuStep_store8, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg,
        hs2_reg (by decide), hs1_reg (by decide), hp.t0, hs6_reg (by decide), hs5_a6, hs6_mem, BitVec.add_assoc]; rfl
  have hs7_load : CodeLoaded e.base s7.mem := by
    rw [hs7_mem]; exact codeLoaded_write64_pres hs4_load (by omega) hstkApart hplaced 80 (by omega) _
  have hs7_out : ∀ p, ¬stack e p → s7.mem p = m p := by
    rw [hs7_mem]; exact outside_stack_store64Mem hbd (by omega) hs4_out 80 (by omega) _
  have hslot7_r2 : read64Mem s7.mem (e.cpu.reg 2#5 - 112#64 + 80#64) = read64Mem m (addr a.right + 16#64) := by
    rw [hs7_mem]; exact read64Mem_store64Mem_hit s4.mem _ (runEnv_stack112_win hr 80 8 (by omega) (by omega)) _
  have hev7 : mkEvent s6 i32 = { pc := e.base + 86#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 64#64 + 16#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs6_pc, hs6_reg, hs5_reg, hs4_reg,
      hs3_reg, hs2_reg, hs1_reg, hp.sp, hp.t0]
  -- 8. i5a @ 0x5a: sd a7, 24(t0) -> sp1 + 88
  have hwin88 : RAMWindow (s7.reg 5#5 + (0x018#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide),
        hs1_reg (by decide), hp.t0, show (0x018#12 : BitVec 12).signExtend 64 = 24#64 from rfl, BitVec.add_assoc, show 64#64 + 24#64 = 88#64 from rfl]
    exact runEnv_stack112_win hr 88 8 (by omega) (by omega)
  have hal88 : (s7.reg 5#5 + (0x018#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide),
        hs1_reg (by decide), hp.t0, show (0x018#12 : BitVec 12).signExtend 64 = 24#64 from rfl, BitVec.add_assoc, show 64#64 + 24#64 = 88#64 from rfl]
    exact runEnv_stack_aligned hr 88 (by omega) (by decide)
  obtain ⟨m8, hs8, hb8, hag8⟩ := step_base_store8 hb7 hag7 hplaced hbase8 hs7_load 90 hs7_pc (by decide) (by decide) 0x0112bc23#32 hword_5a hbase_5a 0x018#12 17#5 5#5
    (dec32_part3 m7 hb7.privilege hb7.security).2.2.2.2.2 hwin88 hal88
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 i36 := ⟨_, rfl⟩
  rw [← hs8_eq] at hag8
  have hs8_pc : s8.pc = e.base + 94#64 := by rw [hs8_eq, cpuStep_store8]; simp [cpuAdvance, hs7_pc, BitVec.add_assoc]
  have hs8_reg (r : Reg) : s8.reg r = s7.reg r := by rw [hs8_eq, cpuStep_store8]; rfl
  have hs8_mem : s8.mem = store64Mem s7.mem (e.cpu.reg 2#5 - 112#64 + 88#64) (read64Mem m (addr a.right + 24#64)) := by
    rw [hs8_eq, cpuStep_store8, hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg,
        hs2_reg (by decide), hs1_reg (by decide), hp.t0, hs7_reg, hs6_a7, BitVec.add_assoc]; rfl
  have hs8_load : CodeLoaded e.base s8.mem := by
    rw [hs8_mem]; exact codeLoaded_write64_pres hs7_load (by omega) hstkApart hplaced 88 (by omega) _
  have hs8_out : ∀ p, ¬stack e p → s8.mem p = m p := by
    rw [hs8_mem]; exact outside_stack_store64Mem hbd (by omega) hs7_out 88 (by omega) _
  have hev8 : mkEvent s7 i36 = { pc := e.base + 90#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨true, e.cpu.reg 2#5 - 112#64 + 64#64 + 24#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs7_pc, hs7_reg, hs6_reg, hs5_reg,
      hs4_reg, hs3_reg, hs2_reg, hs1_reg, hp.sp, hp.t0]
  -- Disjointness across writes at {64, 72, 80, 88}
  have disj_s8 (k : Nat) (hk : k + 8 ≤ 112) (d1 : 64 + 8 ≤ k ∨ k + 8 ≤ 64)
      (d2 : 72 + 8 ≤ k ∨ k + 8 ≤ 72) (d3 : 80 + 8 ≤ k ∨ k + 8 ≤ 80) (d4 : 88 + 8 ≤ k ∨ k + 8 ≤ 88) :
      read64Mem s8.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 k) =
        read64Mem s0.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 k) := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem _ 88 k (by omega) (by omega) hk d4 _]
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem _ 80 k (by omega) (by omega) hk d3 _]
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem _ 72 k (by omega) (by omega) hk d2 _]
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s0.mem _ 64 k (by omega) (by omega) hk d1 _]
  -- 9. i5e @ 0x5e: c.addi4spn a0, sp, 8
  obtain ⟨m9, hs9, hb9, hag9⟩ := step_i5e hb8 hag8 hplaced hbase8 hs8_load hs8_pc
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 i5e := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs9_pc : s9.pc = e.base + 96#64 := by rw [hs9_eq, cpuStep_c_addi4spn, cpuPut_pc]; simp [cpuAdvance, hs8_pc, BitVec.add_assoc]
  have hs9_a0 : s9.reg 10#5 = e.cpu.reg 2#5 - 112#64 + 8#64 := by
    rw [hs9_eq, cpuStep_c_addi4spn, show cregReg (cregidx.Cregidx 2#3) = 10#5 from rfl,
        cpuPut_reg_self _ (by decide), hs8_reg, hs7_reg, hs6_reg (by decide),
        hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.sp]; rfl
  have hs9_reg {r : Reg} (hr10 : r ≠ 10#5) : s9.reg r = s8.reg r := by
    rw [hs9_eq, cpuStep_c_addi4spn, show cregReg (cregidx.Cregidx 2#3) = 10#5 from rfl,
        cpuPut_reg_ne _ hr10]; rfl
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_eq, cpuStep_c_addi4spn, cpuPut_mem]; rfl
  have hev9 : mkEvent s8 i5e = { pc := e.base + 94#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs8_pc, hs8_reg, hs7_reg, hs6_reg,
      hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hp.sp]
  -- 10. i60 @ 0x60: c.ld a1, 0(sp)
  have hwin0 : RAMWindow (s9.reg 2#5 + ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hs9_reg (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg,
        hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.sp,
        show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from rfl]
    exact runEnv_stack112_win hr 0 8 (by omega) (by omega)
  have hal0 : (s9.reg 2#5 + ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs9_reg (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg,
        hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hp.sp,
        show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from rfl]
    exact runEnv_stack_aligned hr 0 (by omega) (by decide)
  obtain ⟨m10, hs10, hb10, hag10⟩ := step_rvc_ldsp hb9 hag9 hplaced hbase8 (by rw [hs9_mem]; exact hs8_load) 96 hs9_pc (by decide) (by decide) 0x6582#16 hhalf_60 (hrvc_true _ (by right; right; right; right; right; right; right; right; left; rfl))
    i60 (dec16_part2 m9 hb9.misa).2.2.1 11#5 0x00#6 0x000#12 rfl rfl rfl hwin0 hal0
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = cpuStep s9 i60 := ⟨_, rfl⟩
  rw [← hs10_eq] at hag10
  have hs10_pc : s10.pc = e.base + 98#64 := by rw [hs10_eq, cpuStep_c_ldsp, cpuPut_pc]; simp [cpuAdvance, hs9_pc, BitVec.add_assoc]
  have hs10_a1 : s10.reg 11#5 = addr a.out := by
    rw [hs10_eq, cpuStep_c_ldsp, cpuPut_reg_self _ (by decide), hs9_reg (by decide), hs8_reg, hs7_reg,
        hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hp.sp, hs9_mem, show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from rfl,
        disj_s8 0 (by omega) (by omega) (by omega) (by omega) (by omega), hp.slotOut]
  have hs10_reg {r : Reg} (hr11 : r ≠ 11#5) : s10.reg r = s9.reg r := by
    rw [hs10_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr11]; rfl
  have hs10_mem : s10.mem = s8.mem := by rw [hs10_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs9_mem
  have hev10 : mkEvent s9 i60 = { pc := e.base + 96#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨false, e.cpu.reg 2#5 - 112#64 + 0#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs9_pc, hs9_reg, hs8_reg, hs7_reg,
      hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hp.sp]
  -- 11. i62 @ 0x62: auipc ra, 0
  obtain ⟨m11, hs11, hb11, hag11⟩ := step_i62 hb10 hag10 hplaced hbase8 (by rw [hs10_mem]; exact hs8_load) hs10_pc
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = cpuStep s10 i62 := ⟨_, rfl⟩
  rw [← hs11_eq] at hag11
  have hs11_pc : s11.pc = e.base + 102#64 := by rw [hs11_eq, cpuStep_utype, cpuPut_pc]; simp [cpuAdvance, hs10_pc, BitVec.add_assoc]
  have hs11_ra : s11.reg 1#5 = e.base + 98#64 := by
    rw [hs11_eq, cpuStep_utype, cpuPut_reg_self _ (by decide), hs10_pc]; simp
  have hs11_reg {r : Reg} (hr1 : r ≠ 1#5) : s11.reg r = s10.reg r := by
    rw [hs11_eq, cpuStep_utype, cpuPut_reg_ne _ hr1]; rfl
  have hs11_mem : s11.mem = s8.mem := by rw [hs11_eq, cpuStep_utype, cpuPut_mem]; exact hs10_mem
  have hev11 : mkEvent s10 i62 = { pc := e.base + 98#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs10_pc, hs10_reg, hs9_reg, hs8_reg, hs7_reg,
      hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hp.sp]
  -- 12. i66 @ 0x66: jalr ra, 14(ra) -> e.base + 112
  have ht2 : (s11.reg 1#5 + (0x00e#12 : BitVec 12).signExtend 64).toNat % 2 = 0 := by
    rw [hs11_ra, BitVec.add_assoc, show (98#64 + (0x00e#12 : BitVec 12).signExtend 64 : Addr) = 112#64 from rfl]
    exact pc_mod2_at hplaced hbase8 (by decide) (by decide)
  obtain ⟨m12, hs12, hb12, hag12⟩ := step_i66 hb11 hag11 hplaced hbase8 (by rw [hs11_mem]; exact hs8_load) hs11_pc ht2
  obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = cpuStep s11 i66 := ⟨_, rfl⟩
  rw [← hs12_eq] at hag12
  have hs12_pc : s12.pc = e.base + 112#64 := by
    rw [hs12_eq, cpuStep_jalr]
    have hlsb := and_not_one_eq_self (s11.reg 1#5 + 14#64) ht2
    change (cpuPut { s11 with pc := (s11.reg 1#5 + 14#64) &&& (~~~1#64) } 1#5 (cpuAdvance s11 4).pc).pc = _
    rw [cpuPut_pc, hlsb, hs11_ra, BitVec.add_assoc]; rfl
  have hs12_ra : s12.reg 1#5 = e.base + 106#64 := by
    rw [hs12_eq, cpuStep_jalr, cpuPut_reg_self _ (by decide), cpuAdvance, hs11_pc, BitVec.add_assoc]; rfl
  have hs12_reg {r : Reg} (hr1 : r ≠ 1#5) : s12.reg r = s11.reg r := by
    rw [hs12_eq, cpuStep_jalr, cpuPut_reg_ne _ hr1]; rfl
  have hs12_mem : s12.mem = s8.mem := by rw [hs12_eq, cpuStep_jalr, cpuPut_mem, hs11_mem]
  have hev12 : mkEvent s11 i66 = { pc := e.base + 102#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [], target := some (e.base + 112#64) } := by
    have hlsb := and_not_one_eq_self (s11.reg 1#5 + 14#64) ht2
    have hsp11 : s11.reg 2#5 = e.cpu.reg 2#5 - 112#64 := by
      rw [hs11_reg (by decide), hs10_reg (by decide), hs9_reg (by decide), hs8_reg, hs7_reg,
          hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide),
          hs1_reg (by decide), hp.sp]
    have htar : (s11.reg 1#5 + (0x00e#12 : BitVec 12).signExtend 64) &&& (~~~1#64) = e.base + 112#64 := by
      rw [show (0x00e#12 : BitVec 12).signExtend 64 = 14#64 from rfl, hlsb, hs11_ra, BitVec.add_assoc]; rfl
    simp only [mkEvent, instrAccesses, instrTarget, hs11_pc, hsp11, htar]
  have hpres12 : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    have hinv := hp.pres r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa (discharger := decide) only [hs12_reg, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg,
        hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg] using hinv
  have hst : ShaEntryState e m a s12 :=
    { pc := hs12_pc
      ra := hs12_ra
      sp := by rw [hs12_reg (by decide), hs11_reg (by decide), hs10_reg (by decide), hs9_reg (by decide),
          hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg,
          hs2_reg (by decide), hs1_reg (by decide), hp.sp]
      a0 := by rw [hs12_reg (by decide), hs11_reg (by decide), hs10_reg (by decide), hs9_a0]
      a1 := by rw [hs12_reg (by decide), hs11_reg (by decide), hs10_a1]
      pres := hpres12
      loaded := by rw [hs12_mem]; exact hs8_load
      outside := fun p hnp => by rw [hs12_mem]; exact hs8_out p hnp
      slotRa := by rw [hs12_mem, disj_s8 96 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.slotRa
      slotSize := by rw [hs12_mem, disj_s8 8 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.slotSize
      slotOff := by rw [hs12_mem, disj_s8 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.slotOff
      slotCnt := by rw [hs12_mem, disj_s8 24 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.slotCnt
      left0 := by rw [hs12_mem, disj_s8 32 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.left0
      left1 := by rw [hs12_mem, disj_s8 40 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.left1
      left2 := by rw [hs12_mem, disj_s8 48 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.left2
      left3 := by rw [hs12_mem, disj_s8 56 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp.left3
      right0 := by
        rw [hs12_mem, hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem _ 88 64 (by omega) (by omega) (by omega) (by omega) _]
        rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem _ 80 64 (by omega) (by omega) (by omega) (by omega) _]
        rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem _ 72 64 (by omega) (by omega) (by omega) (by omega) _]
        exact hslot3_r0
      right1 := by
        rw [hs12_mem, hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem _ 88 72 (by omega) (by omega) (by omega) (by omega) _]
        rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem _ 80 72 (by omega) (by omega) (by omega) (by omega) _]
        exact hslot4_r1
      right2 := by
        rw [hs12_mem, hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem _ 88 80 (by omega) (by omega) (by omega) (by omega) _]
        exact hslot7_r2
      right3 := by
        rw [hs12_mem, hs8_mem]; exact read64Mem_store64Mem_hit s7.mem _ (runEnv_stack112_win hr 88 8 (by omega) (by omega)) _ }
  refine ⟨m12, s12, hb12, hag12, hst, fun mf sf evsTail htail => ?_⟩
  have w11 := SailWalk.step' (by rw [hs11_pc]; exact hne 102 (by omega)) hs12 rfl hs12_eq hag12 htail
  have w10 := SailWalk.step' (by rw [hs10_pc]; exact hne 98 (by omega)) hs11 rfl hs11_eq hag11 w11
  have w9 := SailWalk.step' (by rw [hs9_pc]; exact hne 96 (by omega)) hs10 rfl hs10_eq hag10 w10
  have w8 := SailWalk.step' (by rw [hs8_pc]; exact hne 94 (by omega)) hs9 rfl hs9_eq hag9 w9
  have w7 := SailWalk.step' (by rw [hs7_pc]; exact hne 90 (by omega)) hs8 rfl hs8_eq hag8 w8
  have w6 := SailWalk.step' (by rw [hs6_pc]; exact hne 86 (by omega)) hs7 rfl hs7_eq hag7 w7
  have w5 := SailWalk.step' (by rw [hs5_pc]; exact hne 82 (by omega)) hs6 rfl hs6_eq hag6 w6
  have w4 := SailWalk.step' (by rw [hs4_pc]; exact hne 78 (by omega)) hs5 rfl hs5_eq hag5 w5
  have w3 := SailWalk.step' (by rw [hs3_pc]; exact hne 74 (by omega)) hs4 rfl hs4_eq hag4 w4
  have w2 := SailWalk.step' (by rw [hs2_pc]; exact hne 70 (by omega)) hs3 rfl hs3_eq hag3 w3
  have w1 := SailWalk.step' (by rw [hs1_pc]; exact hne 66 (by omega)) hs2 rfl hs2_eq hag2 w2
  have w0 := SailWalk.step' (by rw [hp.pc]; exact hne 62 (by omega)) hs1 rfl hs1_eq hag1 w1
  simpa only [phaseCEvents, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12,
    List.cons_append, List.nil_append] using w0

private theorem run_to_shaEntry {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∃ ms ss, ScalarBoard ms ∧ StateAgrees ramWindowPred ms ss ∧
      ShaEntryState e m a ss ∧
      (∀ mf sf evsTail, SailWalk e.base (e.base + 112#64) ms ss mf sf evsTail →
        SailWalk e.base (e.base + 112#64) e.sail e.cpu mf sf
          (preShaEvents e.base (e.cpu.reg 2#5) a.left a.right ++ evsTail)) := by
  obtain ⟨ma, sa, hba, haga, hpa, hwa⟩ := run_phaseA hr
  obtain ⟨mb, sb, hbb, hagb, hpb, hwb⟩ := run_phaseB hr hba haga hpa
  obtain ⟨mc, sc, hbc, hagc, hpc, hwc⟩ := run_phaseC hr hbb hagb hpb
  refine ⟨mc, sc, hbc, hagc, hpc, fun mf sf evsTail htail => ?_⟩
  simpa only [preShaEvents, List.append_assoc] using hwa mf sf _ (hwb mf sf _ (hwc mf sf evsTail htail))

/-! ## Section 9: `crypto_sha256` Call Bridge & Epilogue (`0x6a..0x6e`) -/

structure ShaExitState (e : Lantern.Proofs.RISCV64.Contract.Env) (m : Lantern.Reference.Memory)
    (a : Args) (s : CPU) : Prop where
  pc : s.pc = e.base + 106#64
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 112#64
  a0 : s.reg 10#5 = 0#64
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded e.base s.mem
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5
  digest : HoldsBytes s.mem a.out (hashPairDigest m a)
  outside : ∀ p, ¬Within a.out 32 p → ¬stack e p → s.mem p = m p

private theorem byteListAt_concat {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) {ss : CPU}
    (hse : ShaEntryState e m a ss) :
    byteListBytes ss.mem (ss.reg 10#5).toNat = bytesAt m a.left 32 ++ bytesAt m a.right 32 := by
  have hstkRam := runEnv_stackRAM hr
  have hs10_to : (ss.reg 10#5).toNat = (e.cpu.reg 2#5).toNat - 112 + 8 := by
    rw [hse.a0, stack_sub_add_toNat _ 112 8 (by omega) (by omega)]
  have hoff : listOffset ss.mem (ss.reg 10#5).toNat = 24 := by
    unfold listOffset
    have h1 : addr (ss.reg 10#5).toNat + 8#64 = e.cpu.reg 2#5 - 112#64 + 16#64 := by
      rw [show addr (ss.reg 10#5).toNat = ss.reg 10#5 from by simp [addr], hse.a0,
          BitVec.add_assoc]; rfl
    have hfit : Fits ((ss.reg 10#5).toNat + 8) 8 := by unfold Fits; omega
    have hu := read64Mem_eq_u64At ss.mem ((ss.reg 10#5).toNat + 8) hfit
    rw [← addr_add_nat _ 8 (by omega), h1, hse.slotOff] at hu
    simpa [show (24#64 : Addr).toNat = 24 from rfl] using hu.symm
  have hcnt : listCount ss.mem (ss.reg 10#5).toNat = 64 := by
    unfold listCount
    have h1 : addr (ss.reg 10#5).toNat + 16#64 = e.cpu.reg 2#5 - 112#64 + 24#64 := by
      rw [show addr (ss.reg 10#5).toNat = ss.reg 10#5 from by simp [addr], hse.a0,
          BitVec.add_assoc]; rfl
    have hfit : Fits ((ss.reg 10#5).toNat + 16) 8 := by unfold Fits; omega
    have hu := read64Mem_eq_u64At ss.mem ((ss.reg 10#5).toNat + 16) hfit
    rw [← addr_add_nat _ 16 (by omega), h1, hse.slotCnt] at hu
    simpa [show (64#64 : Addr).toNat = 64 from rfl] using hu.symm
  have hadr (i : Nat) (hi : i < 64) :
      addr ((ss.reg 10#5).toNat + 24 + i) = e.cpu.reg 2#5 - 112#64 + 32#64 + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        BitVec.add_assoc, show (32#64 : Addr) + BitVec.ofNat 64 i = BitVec.ofNat 64 (32 + i) from by rw [← bv_ofNat_add],
        stack_sub_add_toNat _ 112 (32 + i) (by omega) (by omega), hs10_to]
    omega
  have hbyte (i : Nat) (hi : i < 64) :
      ss.mem (e.cpu.reg 2#5 - 112#64 + 32#64 + BitVec.ofNat 64 i) =
        (byteAt m (if i < 32 then a.left + i else a.right + (i - 32))).toBitVec := by
    have hfitsL : Fits a.left 32 := hr.hentry.2.1
    have hfitsR : Fits a.right 32 := hr.hentry.2.2.2.1
    by_cases hlt : i < 32
    · simp only [hlt, ↓reduceIte]
      unfold byteAt
      have hsub : ∃ q j, j < 8 ∧ i = 8 * q + j ∧ q < 4 := ⟨i / 8, i % 8, by omega, by omega, by omega⟩
      rcases hsub with ⟨q, j, hj, rfl, hq⟩
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
      · have hb := read64Mem_byte_eq _ _ _ _ hse.left0 j hj
        rw [BitVec.add_zero, addr_add_nat a.left j (by unfold Fits at hfitsL; omega)] at hb
        simpa using hb
      · have hb := read64Mem_byte_eq _ _ _ _ hse.left1 j hj
        have hs_eq : (40#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (8 * 1 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        have hr_eq : (8#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 * 1 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc,
            BitVec.add_assoc (addr a.left), hr_eq,
            addr_add_nat a.left (8 * 1 + j) (by unfold Fits at hfitsL; omega)] at hb
        simpa using hb
      · have hb := read64Mem_byte_eq _ _ _ _ hse.left2 j hj
        have hs_eq : (48#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (8 * 2 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        have hr_eq : (16#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 * 2 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc,
            BitVec.add_assoc (addr a.left), hr_eq,
            addr_add_nat a.left (8 * 2 + j) (by unfold Fits at hfitsL; omega)] at hb
        simpa using hb
      · have hb := read64Mem_byte_eq _ _ _ _ hse.left3 j hj
        have hs_eq : (56#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (8 * 3 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        have hr_eq : (24#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 * 3 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc,
            BitVec.add_assoc (addr a.left), hr_eq,
            addr_add_nat a.left (8 * 3 + j) (by unfold Fits at hfitsL; omega)] at hb
        simpa using hb
    · simp only [hlt, ↓reduceIte]
      unfold byteAt
      have hsub : ∃ q j, j < 8 ∧ i - 32 = 8 * q + j ∧ q < 4 := ⟨(i - 32) / 8, (i - 32) % 8, by omega, by omega, by omega⟩
      rcases hsub with ⟨q, j, hj, hqeq, hq⟩
      have hi_eq : i = 32 + 8 * q + j := by omega
      subst hi_eq
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
      · have hb := read64Mem_byte_eq _ _ _ _ hse.right0 j hj
        have hs_eq : (64#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (32 + 8 * 0 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc, BitVec.add_zero, addr_add_nat a.right j (by unfold Fits at hfitsR; omega)] at hb
        simpa [show 32 + 8 * 0 + j - 32 = 0 + j from by omega] using hb
      · have hb := read64Mem_byte_eq _ _ _ _ hse.right1 j hj
        have hs_eq : (72#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (32 + 8 * 1 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        have hr_eq : (8#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc, BitVec.add_assoc (addr a.right), hr_eq, addr_add_nat a.right (8 + j) (by unfold Fits at hfitsR; omega)] at hb
        simpa [show 32 + 8 * 1 + j - 32 = 8 + j from by omega] using hb
      · have hb := read64Mem_byte_eq _ _ _ _ hse.right2 j hj
        have hs_eq : (80#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (32 + 8 * 2 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        have hr_eq : (16#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (16 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc, BitVec.add_assoc (addr a.right), hr_eq, addr_add_nat a.right (16 + j) (by unfold Fits at hfitsR; omega)] at hb
        simpa [show 32 + 8 * 2 + j - 32 = 16 + j from by omega] using hb
      · have hb := read64Mem_byte_eq _ _ _ _ hse.right3 j hj
        have hs_eq : (88#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (32 + 8 * 3 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        have hr_eq : (24#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (24 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc, BitVec.add_assoc (addr a.right), hr_eq, addr_add_nat a.right (24 + j) (by unfold Fits at hfitsR; omega)] at hb
        simpa [show 32 + 8 * 3 + j - 32 = 24 + j from by omega] using hb
  refine byteListBytes_eq_concat m ss.mem (ss.reg 10#5).toNat a.left a.right hoff hcnt ?_ ?_
  · intro i hi
    rw [hadr i (by omega)]
    have hb := hbyte i (by omega)
    simp only [hi, ↓reduceIte] at hb
    simpa [byteAt] using hb
  · intro i hi
    rw [show (ss.reg 10#5).toNat + 24 + 32 + i = (ss.reg 10#5).toNat + 24 + (32 + i) by omega,
        hadr (32 + i) (by omega)]
    have hb := hbyte (32 + i) (by omega)
    have hnot : ¬(32 + i < 32) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at hb
    simpa [byteAt] using hb

private theorem bytesAt_get!_local (m : Lantern.Reference.Memory) (b n i : Nat) (hi : i < n) :
    (bytesAt m b n).get! i = byteAt m (b + i) := by
  have hsz : i < (bytesAt m b n).data.size := by
    change i < (bytesAt m b n).size; rw [bytesAt_size]; exact hi
  change (bytesAt m b n).data[i]! = byteAt m (b + i)
  rw [getElem!_pos (bytesAt m b n).data i hsz]
  change (List.map (fun j => byteAt m (b + j)) (List.range n)).toArray[i]'(by simp [hi]) = byteAt m (b + i)
  simp

private theorem run_sha {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {ms : SailMachine} {ss : CPU} (hb : ScalarBoard ms) (hag : StateAgrees ramWindowPred ms ss)
    (hse : ShaEntryState e m a ss) :
    ∃ mOut sOut, ScalarBoard mOut ∧ StateAgrees ramWindowPred mOut sOut ∧
      ShaExitState e m a sOut ∧
      (∀ mf sf evsTail, SailWalk e.base (e.base + 112#64) mOut sOut mf sf evsTail →
        SailWalk e.base (e.base + 112#64) ms ss mf sf
          (cryptoEvents e.base ss (shaCallCount ss) ++ evsTail)) ∧
      Crypto.RISCV64.CallEntry (e.base + 112#64) (toCryptoCPU ss (shaPerm e.base))
        (bytesAt m a.left 32 ++ bytesAt m a.right 32) ∧
      (∀ ev ∈ cryptoEvents e.base ss (shaCallCount ss),
        (e.cpu.reg 2#5 - ev.sp).toNat ≤ 592 ∧ ev.target = none ∧
        ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.out 32 p)) := by
  have hf := hr.hfix; have ha := hr.hadm; have he := hr.hentry
  have hplaced : RAMWindow e.base textSize := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hstkRam := runEnv_stackRAM hr
  have hbd : e.bound = 592 := ha.stackBound
  let shaBase : Addr := e.base + 112#64
  let cs : Crypto.RISCV64.CPU := toCryptoCPU ss (shaPerm e.base)
  have hsp1_al8 : (e.cpu.reg 2#5 - 112#64 + 8#64).toNat % 8 = 0 :=
    runEnv_stack_aligned hr 8 (by omega) (by decide)
  have ha0_to : (e.cpu.reg 2#5 - 112#64 + 8#64).toNat = (e.cpu.reg 2#5).toNat - 112 + 8 :=
    stack_sub_add_toNat _ 112 8 (by omega) (by omega)
  have haddr0 : addr ((e.cpu.reg 2#5 - 112#64 + 8#64).toNat) = e.cpu.reg 2#5 - 112#64 + 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp [addr]
  have haddr8 : addr ((e.cpu.reg 2#5 - 112#64 + 8#64).toNat + 8) = e.cpu.reg 2#5 - 112#64 + 16#64 := by
    rw [← addr_add_nat _ 8 (by rw [ha0_to]; omega), haddr0, BitVec.add_assoc]; rfl
  have haddr16 : addr ((e.cpu.reg 2#5 - 112#64 + 8#64).toNat + 16) = e.cpu.reg 2#5 - 112#64 + 24#64 := by
    rw [← addr_add_nat _ 16 (by rw [ha0_to]; omega), haddr0, BitVec.add_assoc]; rfl
  have hu0 : u64At ss.mem (e.cpu.reg 2#5 - 112#64 + 8#64).toNat = 88 := by
    have hfit0 : Fits (e.cpu.reg 2#5 - 112#64 + 8#64).toNat 8 := by rw [ha0_to]; unfold Fits; omega
    have h1 := congrArg BitVec.toNat hse.slotSize
    rw [← haddr0, read64Mem_eq_ofNat_u64At ss.mem _ hfit0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt ss.mem _)] at h1
    exact h1
  have hu8 : u64At ss.mem ((e.cpu.reg 2#5 - 112#64 + 8#64).toNat + 8) = 24 := by
    have hfit8 : Fits ((e.cpu.reg 2#5 - 112#64 + 8#64).toNat + 8) 8 := by rw [ha0_to]; unfold Fits; omega
    have h1 := congrArg BitVec.toNat hse.slotOff
    rw [← haddr8, read64Mem_eq_ofNat_u64At ss.mem _ hfit8, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt ss.mem _)] at h1
    exact h1
  have hu16 : u64At ss.mem ((e.cpu.reg 2#5 - 112#64 + 8#64).toNat + 16) = 64 := by
    have hfit16 : Fits ((e.cpu.reg 2#5 - 112#64 + 8#64).toNat + 16) 8 := by rw [ha0_to]; unfold Fits; omega
    have h1 := congrArg BitVec.toNat hse.slotCnt
    rw [← haddr16, read64Mem_eq_ofNat_u64At ss.mem _ hfit16, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt ss.mem _)] at h1
    exact h1
  have hmsg_hdr : ByteListHeader ss.mem (ss.reg 10#5).toNat := by
    rw [hse.a0]
    refine ⟨hsp1_al8, ?_, ?_, ?_, ?_⟩
    · change 24 ≤ u64At ss.mem ((e.cpu.reg 2#5 - 112#64 + 8#64).toNat + 8); rw [hu8]
    · change u64At ss.mem ((e.cpu.reg 2#5 - 112#64 + 8#64).toNat + 8) % 8 = 0; rw [hu8]
    · change u64At ss.mem ((e.cpu.reg 2#5 - 112#64 + 8#64).toNat + 8) +
        u64At ss.mem ((e.cpu.reg 2#5 - 112#64 + 8#64).toNat + 16) ≤
        u64At ss.mem (e.cpu.reg 2#5 - 112#64 + 8#64).toNat
      rw [hu8, hu16, hu0]
    · change Fits (e.cpu.reg 2#5 - 112#64 + 8#64).toNat (u64At ss.mem (e.cpu.reg 2#5 - 112#64 + 8#64).toNat)
      rw [hu0]; unfold Fits; rw [ha0_to]; omega
  let msg : Crypto.Reference.ByteList := byteListAt ss.mem (ss.reg 10#5).toNat
  have hmsg_wf : msg.WellFormed := byteListAt_wellFormed ss.mem _ hmsg_hdr
  have hmsg_sz : msg.size = 88 := by
    dsimp only [msg]; rw [byteListAt_size]; unfold listSize; rw [hse.a0]; exact hu0
  have hmsg_off : msg.offset = 24 := by
    dsimp only [msg]; rw [byteListAt_offset]; unfold listOffset; rw [hse.a0]; exact hu8
  have hmsg_len : msg.bytes.size = 64 := by
    dsimp only [msg]; rw [byteListAt_bytes, byteListBytes, bytesAt_size]; unfold listCount; rw [hse.a0]; exact hu16
  have hmsg_eq_concat : msg.bytes = bytesAt m a.left 32 ++ bytesAt m a.right 32 :=
    byteListAt_concat hr hse
  have hcount_eq : shaCallCount ss = 64 := by
    unfold shaCallCount
    rw [hse.a0, BitVec.add_assoc, show (8#64 : Addr) + 16#64 = 24#64 from rfl, hse.slotCnt]; rfl
  have hshaImg_win : RAMWindow shaBase Crypto.RISCV64.image.size := by
    rw [sha_image_size]; exact hplaced.offset (k := 112) (size := shaImageSize) (by unfold shaImageSize textSize; omega)
  have hshaBase_align : shaBase.toNat % 8 = 0 := by
    have hno := hplaced.noWrap; have hts : textSize = 1456 := rfl; rw [hts] at hno
    have hlt : e.base.toNat + 112 < 2 ^ 64 := by omega
    dsimp only [shaBase]
    rw [BitVec.toNat_add, show (112#64 : Addr).toNat = 112 from rfl, Nat.mod_eq_of_lt hlt]
    omega
  have hwin_in88 : RAMWindow (ss.reg 10#5) 88 := by
    rw [hse.a0]; exact runEnv_stack112_win hr 8 88 (by omega) (by omega)
  have hwin_out32 : RAMWindow (ss.reg 11#5) 32 := by
    rw [hse.a1]
    have hfits : Fits a.out 32 := he.2.2.2.2.2.1
    have hwp (i : Nat) (hi : i < 32) : RAMWindow (addr (a.out + i)) 1 := by
      have h1 := (ha.writePerm (addr (a.out + i)) (by
        change Within a.out 32 (addr (a.out + i))
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
        omega)).2
      rw [hf.2.2.2.2.2.2.2.2.2.1, ramWindowPred, decide_eq_true_eq] at h1; exact h1
    have h0 := hwp 0 (by omega); have h31 := hwp 31 (by omega)
    unfold RAMWindow addr at h0 h31 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at h31
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
    exact ⟨h0.1, by omega⟩
  have hwin_stk480 : RAMWindow (Crypto.RISCV64.entryStack cs) 480 := by
    change RAMWindow (cs.reg 2#5 - 480#64) 480
    rw [toCryptoCPU_reg, hse.sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show (-112#64 + -480#64 : BitVec 64) = -592#64 from rfl, ← BitVec.sub_eq_add_neg]
    unfold RAMWindow
    rw [stack_sub_toNat _ 592 (by omega)]; exact ⟨by omega, by omega⟩
  have hsha_perm_rx (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      cs.mem.perm (shaBase + BitVec.ofNat 64 j) = some Arm64.Perm.rx := by
    rw [sha_image_size] at hj; unfold shaImageSize at hj
    have hno := hplaced.noWrap; have hts : textSize = 1456 := rfl; rw [hts] at hno
    have hj_win : RAMWindow (shaBase + BitVec.ofNat 64 j) 1 := by
      change RAMWindow (e.base + 112#64 + BitVec.ofNat 64 j) 1
      rw [BitVec.add_assoc, bv_ofNat_add]
      exact hplaced.offset (k := 112 + j) (size := 1) (by omega)
    have hj_in : e.base.toNat ≤ (shaBase + BitVec.ofNat 64 j).toNat ∧
        (shaBase + BitVec.ofNat 64 j).toNat < e.base.toNat + textSize := by
      change _ ≤ (e.base + 112#64 + BitVec.ofNat 64 j).toNat ∧ _
      rw [BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    exact shaPerm_mem_perm_rx e.base ss _ hj_win hj_in
  have hcs_sp_sub : Crypto.RISCV64.entryStack cs = e.cpu.reg 2#5 - 592#64 := by
    change cs.reg 2#5 - 480#64 = _
    rw [toCryptoCPU_reg, hse.sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (-112#64 + -480#64 : BitVec 64) = -592#64 from rfl, ← BitVec.sub_eq_add_neg]
  have hreg_valid_of_win {p : Addr} {len : Nat} (hw : RAMWindow p len) :
      Crypto.Baseline.Region.Valid ⟨p, len⟩ := hw.noWrap
  have hstk_bounds : ∀ p, (Crypto.RISCV64.callerStack cs).Contains p →
      (e.cpu.reg 2#5).toNat - 592 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat - 112 := by
    intro p hp
    dsimp only [Crypto.RISCV64.callerStack, Crypto.Baseline.Region.Contains] at hp
    rw [hcs_sp_sub, stack_sub_toNat _ 592 (by omega)] at hp; omega
  have hin_bounds : ∀ p, (Crypto.RISCV64.callerInput cs 88).Contains p →
      (e.cpu.reg 2#5).toNat - 104 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat - 16 := by
    intro p hp
    dsimp only [Crypto.RISCV64.callerInput, Crypto.Baseline.Region.Contains] at hp
    rw [show (10 : Crypto.RISCV64.Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, ha0_to] at hp
    omega
  have hout_bounds : ∀ p, (Crypto.RISCV64.callerOutput cs).Contains p →
      a.out ≤ p.toNat ∧ p.toNat < a.out + 32 := by
    intro p hp
    have hfits : Fits a.out 32 := he.2.2.2.2.2.1
    dsimp only [Crypto.RISCV64.callerOutput, Crypto.Baseline.Region.Contains] at hp
    rw [show (11 : Crypto.RISCV64.Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at hp
    exact hp
  have himg_bounds : ∀ p, (Crypto.RISCV64.callerImage shaBase).Contains p →
      e.base.toNat + 112 ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize := by
    intro p hp
    have hno := hplaced.noWrap; have hts : textSize = 1456 := rfl
    dsimp only [Crypto.RISCV64.callerImage, Crypto.Baseline.Region.Contains] at hp
    change (e.base + 112#64).toNat ≤ p.toNat ∧ p.toNat < (e.base + 112#64).toNat + Crypto.RISCV64.image.size at hp
    rw [sha_image_size, BitVec.toNat_add, show (112#64 : BitVec 64).toNat = 112 from rfl,
        Nat.mod_eq_of_lt (by omega)] at hp
    unfold shaImageSize at hp; omega
  have hdisj_stack_in : (Crypto.RISCV64.callerStack cs).Disjoint (Crypto.RISCV64.callerInput cs 88) := by
    intro p ⟨hp1, hp2⟩; have h1 := hstk_bounds p hp1; have h2 := hin_bounds p hp2; omega
  have hdisj_out_stk : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerStack cs) := by
    intro p ⟨hp1, hp2⟩; have h1 := hout_bounds p hp1; have h2 := hstk_bounds p hp2
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).2.2
      (by unfold spec writable Within; exact h1)
  have hdisj_out_in : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerInput cs 88) := by
    intro p ⟨hp1, hp2⟩; have h1 := hout_bounds p hp1; have h2 := hin_bounds p hp2
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).2.2
      (by unfold spec writable Within; exact h1)
  have hdisj_out_img : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerImage shaBase) := by
    intro p ⟨hp1, hp2⟩; have h1 := hout_bounds p hp1; have h2 := himg_bounds p hp2
    exact ha.dataApart p (by unfold spec writable Within; exact h1)
      (by unfold image; rw [hf.2.1]; unfold Within; omega)
  have hdisj_stk_img : (Crypto.RISCV64.callerStack cs).Disjoint (Crypto.RISCV64.callerImage shaBase) := by
    intro p ⟨hp1, hp2⟩; have h1 := hstk_bounds p hp1; have h2 := himg_bounds p hp2
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).1
      (by unfold image; rw [hf.2.1]; unfold Within; omega)
  have hperm_read {p : Addr} (hw : RAMWindow p 1) : cs.mem.canRead p 1 = true := by
    by_cases hin : e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize
    · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.isLazyFree, Arm64.Memory.perm, cs, toCryptoCPU,
        Arm64.Memory.ofFn, shaPerm, hw, hin, Arm64.Perm.rx, Arm64.Perm.rwx]
    · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.isLazyFree, Arm64.Memory.perm, cs, toCryptoCPU,
        Arm64.Memory.ofFn, shaPerm, hw, hin, Arm64.Perm.rw, Arm64.Perm.rwx]
  have hperm_write {p : Addr} (hw : RAMWindow p 1) (hout : ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize)) :
      cs.mem.canWrite p 1 = true := by
    simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.perm, cs, toCryptoCPU,
      Arm64.Memory.ofFn, shaPerm, hw, hout, Arm64.Perm.rw, Arm64.Perm.rwx]
  have hstk_not_img : ∀ p, (Crypto.RISCV64.callerStack cs).Contains p →
      ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize) := by
    intro p hp hin; have h1 := hstk_bounds p hp
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).1
      (by unfold image; rw [hf.2.1]; exact hin)
  have hout_not_img : ∀ p, (Crypto.RISCV64.callerOutput cs).Contains p →
      ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize) := by
    intro p hp hin; have h1 := hout_bounds p hp
    exact ha.dataApart p (by unfold spec writable Within; exact h1)
      (by unfold image; rw [hf.2.1]; exact hin)
  have hloaded_sha : Crypto.RISCV64.ImageLoaded shaBase cs.mem := by
    intro j hj; rw [sha_image_size] at hj
    change ss.mem (shaBase + BitVec.ofNat 64 j) = Crypto.RISCV64.image[j]!.toBitVec
    have hadd : shaBase + BitVec.ofNat 64 j = e.base + BitVec.ofNat 64 (shaOffset + j) := by
      change e.base + 112#64 + BitVec.ofNat 64 j = e.base + BitVec.ofNat 64 (112 + j)
      rw [BitVec.add_assoc, bv_ofNat_add]
    rw [hadd, hse.loaded (shaOffset + j) (by unfold shaOffset shaImageSize textSize at *; omega)]
    exact imageCodeBytes_sha j hj
  have hcs_read8 (q : Addr) : cs.mem.read8 q = ss.mem q := rfl
  have hcs_read64 (p : Addr) : cs.mem.read64 p = read64Mem ss.mem p := by
    unfold Arm64.Memory.read64 read64Mem; simp only [hcs_read8, BitVec.add_zero]; rfl
  have hcs_no_lazy (b : Addr) (k : Nat) : cs.mem.allNoLazyFree b k = true := by
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      unfold Arm64.Memory.allNoLazyFree; rw [ih]
      have hlz : cs.mem.isLazyFree b = false := by
        unfold Arm64.Memory.isLazyFree cs toCryptoCPU Arm64.Memory.ofFn shaPerm
        by_cases hw : RAMWindow b 1
        · by_cases hin : e.base.toNat ≤ b.toNat ∧ b.toNat < e.base.toNat + textSize <;>
            simp [hw, hin, Arm64.Perm.rx, Arm64.Perm.rw]
        · simp [hw]
      simp [hlz]
  have entry : Crypto.RISCV64.CallerEntry shaBase cs msg 88 :=
    { layout := hmsg_wf
      size64 := by rw [hmsg_sz]; omega
      accessible := by rw [hmsg_sz]
      length := by rw [hmsg_len]; omega
      messageAligned := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0]; exact hsp1_al8
      digestAligned := by
        have hfits : Fits a.out 32 := he.2.2.2.2.2.1
        have hlt : a.out < 2 ^ 64 := by unfold Fits at hfits; omega
        rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact he.2.2.2.2.1
      stackAligned := by
        have hsp := ha.spAligned; rw [show (2 : Reg) = 2#5 from rfl] at hsp
        rw [show (2 : Reg) = 2#5 from rfl, toCryptoCPU_reg, hse.sp, stack_sub_toNat _ 112 (by omega)]
        omega
      stackAvailable := by
        rw [show (2 : Reg) = 2#5 from rfl, toCryptoCPU_reg, hse.sp, stack_sub_toNat _ 112 (by omega)]; omega
      returnAligned := by
        rw [show (1 : Reg) = 1#5 from rfl, toCryptoCPU_reg, hse.ra]
        exact pc_mod2_at hplaced hbase8 (by decide) (by decide)
      inputValid := by
        change Crypto.Baseline.Region.Valid ⟨cs.reg 10#5, 88⟩
        rw [toCryptoCPU_reg]; exact hreg_valid_of_win hwin_in88
      outputValid := by
        change Crypto.Baseline.Region.Valid ⟨cs.reg 11#5, 32⟩
        rw [toCryptoCPU_reg]; exact hreg_valid_of_win hwin_out32
      stackValid := hreg_valid_of_win hwin_stk480
      imageValid := hreg_valid_of_win hshaImg_win
      outputInput := hdisj_out_in
      outputStack := hdisj_out_stk
      outputImage := hdisj_out_img
      stackInput := hdisj_stack_in
      stackImage := hdisj_stk_img
      inputRead := fun p hp => by apply hperm_read; have h := hin_bounds p hp; exact ⟨by omega, by omega⟩
      stackRead := fun p hp => by apply hperm_read; have h := hstk_bounds p hp; exact ⟨by omega, by omega⟩
      stackWrite := fun p hp => by apply hperm_write _ (hstk_not_img p hp); have h := hstk_bounds p hp; exact ⟨by omega, by omega⟩
      outputWrite := fun p hp => by
        apply hperm_write _ (hout_not_img p hp)
        have ⟨hlo, hhi⟩ := hwin_out32
        have hfits : Fits a.out 32 := he.2.2.2.2.2.1
        rw [hse.a1, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at hlo hhi
        have h := hout_bounds p hp
        exact ⟨by omega, by omega⟩
      sizeValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64, hse.slotSize, hmsg_sz]
      offsetValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64,
            show (8 : Addr) = 8#64 from rfl, BitVec.add_assoc, show (8#64 + 8#64 : Addr) = 16#64 from rfl,
            hse.slotOff, hmsg_off]
      countValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64,
            show (16 : Addr) = 16#64 from rfl, BitVec.add_assoc, show (8#64 + 16#64 : Addr) = 24#64 from rfl,
            hse.slotCnt, hmsg_len]
      bytes := fun i => by
        have hi_lt : i.val < 64 := by simpa [hmsg_len] using i.isLt
        have ho : listOffset ss.mem (ss.reg 10#5).toNat = 24 := by unfold listOffset; rw [hse.a0]; exact hu8
        have hc : listCount ss.mem (ss.reg 10#5).toNat = 64 := by unfold listCount; rw [hse.a0]; exact hu16
        have hmb : msg.bytes = bytesAt ss.mem ((ss.reg 10#5).toNat + 24) 64 := by
          dsimp only [msg]; rw [byteListAt_bytes, byteListBytes, ho, hc]
        have hbi : msg.bytes.get! i.val = byteAt ss.mem ((ss.reg 10#5).toNat + 24 + i.val) := by
          rw [congrArg (fun b : ByteArray => b.get! i.val) hmb]
          exact bytesAt_get!_local ss.mem ((ss.reg 10#5).toNat + 24) 64 i.val hi_lt
        have hadr_i : ss.reg 10#5 + BitVec.ofNat 64 (24 + i.val) = addr ((ss.reg 10#5).toNat + 24 + i.val) := by
          apply BitVec.eq_of_toNat_eq
          have h10 : (ss.reg 10#5).toNat = (e.cpu.reg 2#5).toNat - 112 + 8 := by rw [hse.a0]; exact ha0_to
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hmsg_off, hcs_read8, hbi, hadr_i]
        rfl
      pc := hse.pc
      loaded := hloaded_sha
      imageAligned := hshaBase_align
      imageRead := by
        unfold Arm64.Memory.canRead
        rw [hcs_no_lazy, Bool.and_true, Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj; rw [hsha_perm_rx j hj]; rfl
      textExecute := by
        unfold Arm64.Memory.canExec
        rw [Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj
        have hfit : Crypto.RISCV64.codeEnd + 2 ≤ Crypto.RISCV64.image.size := by rw [sha_code_end, sha_image_size]; decide
        rw [hsha_perm_rx j (by omega)]; rfl
      imageReadOnly := fun j hj => by rw [hsha_perm_rx j hj]; rfl }
  have place : Crypto.RISCV64.SailPort.CallerPlacement shaBase cs 88 :=
    { input := by rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg]; exact hwin_in88
      output := by rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg]; exact hwin_out32
      stack := hwin_stk480
      imageWindow := hshaImg_win
      fetchExecutable := by
        unfold Arm64.Memory.canExec
        rw [Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj
        have hfit : Crypto.RISCV64.codeEnd + 2 ≤ Crypto.RISCV64.image.size := by rw [sha_code_end, sha_image_size]; decide
        rw [hsha_perm_rx j (by omega)]; rfl }
  have hbound61 : (byteListBytes ss.mem (ss.reg 10#5).toNat).size < 2 ^ 61 := by
    change msg.bytes.size < 2 ^ 61; rw [hmsg_len]; omega
  obtain ⟨final, out, outCrypto, hcall⟩ := sha256_call hb hag
    (fun p hp => by rw [← shaPerm_isSome_iff e.base p]; exact hp) hse.a1 hbound61 entry place
  obtain ⟨out1, path1, perms1, res1, frame1⟩ := Crypto.RISCV64.SailPort.sha_call_path entry
  have hstart1 : (cs.pc - shaBase).toNat ∈ Crypto.RISCV64.SailPort.shaStarts := by
    simpa [entry.pc] using Crypto.RISCV64.SailPort.sha_entry_boundary
  obtain ⟨final1, hrun1, hag1_c, hsys1⟩ := Crypto.RISCV64.SailPort.run_image path1 perms1
    (Crypto.RISCV64.call_has_return _) place.imageWindow entry.imageAligned place.fetchExecutable
    (place.access_trace entry) hstart1 Crypto.RISCV64.SailPort.sha_certificate
    (scalarBoard_to_crypto hb) (stateAgrees_to_crypto hag (fun p hp => by rw [← shaPerm_isSome_iff e.base p]; exact hp))
  rw [Crypto.RISCV64.call_instruction_count] at hrun1
  have hrun1_lift := runToReturn_lift (Crypto.RISCV64.callSteps msg.bytes.size) ms final1 hrun1
  have hfinal_eq : final1 = final :=
    sailRunToReturn_det _ _ ms final1 final hrun1_lift hcall.sailRun
  subst hfinal_eq
  have hb_final : ScalarBoard final1 :=
    crypto_to_scalarBoard ((scalarBoard_to_crypto hb).of_system hsys1)
  have hout1_eq : out1 = Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs := by
    have hr1 := path1.result
    simpa [hcount_eq, hmsg_len] using hr1
  have hperm_out1 : ∀ p, ramWindowPred p 1 = true → (out1.mem.perm p).isSome = true := by
    intro p hp
    rw [hout1_eq, run_perm]
    unfold cs toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn shaPerm
    have hw : RAMWindow p 1 := decide_eq_true_eq.mp hp
    by_cases hin : e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize <;>
      simp [hw, hin, perm_rwx_rx, perm_rwx_rw]
  have hag_final : StateAgrees ramWindowPred final1 (shaAfterCPU e.base ss) := by
    change StateAgrees ramWindowPred final1 (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs))
    rw [← hout1_eq]
    exact stateAgrees_of_crypto hag1_c hperm_out1
  have hreg_same (r : Reg) : (shaAfterCPU e.base ss).reg r = out.reg r := by
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).reg r = out.reg r
    rw [← hout1_eq]
    have heq_gpr : Crypto.RISCV64.SailPort.readGpr final1 r = Lantern.Proofs.RISCV64.Helpers.readGpr final1 r := by
      have : ∀ q : Reg, Crypto.RISCV64.SailPort.readGpr final1 q = Lantern.Proofs.RISCV64.Helpers.readGpr final1 q := by
        intro q
        refine forall_reg (P := fun q => Crypto.RISCV64.SailPort.readGpr final1 q = Lantern.Proofs.RISCV64.Helpers.readGpr final1 q) ?_ q
        intro n hn; match n with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 => rfl | n+32 => omega
      exact this r
    have hsome : some ((ofCryptoCPU out1).reg r) = some (out.reg r) := by
      rw [ofCryptoCPU_reg, ← hag1_c.regs.gprs r, heq_gpr, hcall.regsAgree.gprs r]
    exact Option.some.inj hsome
  have hpc_same : (shaAfterCPU e.base ss).pc = out.pc := by
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).pc = out.pc
    rw [← hout1_eq]
    have hsome : some ((ofCryptoCPU out1).pc) = some out.pc := by
      rw [ofCryptoCPU_pc, ← hag1_c.regs.pc, hcall.regsAgree.pc]
    exact Option.some.inj hsome
  have hdigest_out : HoldsBytes (shaAfterCPU e.base ss).mem a.out (hashPairDigest m a) := by
    change HoldsBytes (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).mem
      a.out (hashPairDigest m a)
    rw [← hout1_eq]
    have hvec : Vector.ofFn (fun i : Fin 32 =>
        (byteAt (ofCryptoCPU out1).mem (a.out + i.val)).toBitVec) =
        (Crypto.Reference.sha256 msg).2.map UInt8.toBitVec := by
      have hd := res1.digest
      rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1] at hd
      rw [← hd]
      apply Vector.ext
      intro i hi
      simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn,
        ofCryptoCPU_mem, byteAt, addr, BitVec.ofNat_add]
    have hb_dig := holdsBytes_of_digestBytes32 (ofCryptoCPU out1).mem a.out (Crypto.Reference.sha256 msg).2 hvec
    have hbound_msg : msg.bytes.size < 2 ^ 61 := by rw [hmsg_len]; omega
    rw [crypto_sha256_digest_eq msg hbound_msg, hmsg_eq_concat, ← hashPairDigest_eq_sha256 m a] at hb_dig
    exact hb_dig
  have hframe_out (p : Addr) (hd : ¬Within a.out 32 p) (hs : ¬stack e p) :
      (shaAfterCPU e.base ss).mem p = m p := by
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).mem p = m p
    rw [← hout1_eq]
    have hns_c : ¬(Crypto.RISCV64.callerStack cs).Contains p := by
      intro hp; apply hs; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
      have h := hstk_bounds p hp; omega
    have hnd_c : ¬(Crypto.RISCV64.callerOutput cs).Contains p := by
      intro hp; apply hd; unfold Within; exact hout_bounds p hp
    have hcell : out1.mem.cells p = cs.mem.cells p := frame1 p hns_c hnd_c
    have hr8 : out1.mem.read8 p = cs.mem.read8 p := by
      unfold Arm64.Memory.read8; rw [hcell]
    change out1.mem.read8 p = m p
    rw [hr8]
    exact hse.outside p hs
  have hslot_ra_out : read64Mem (shaAfterCPU e.base ss).mem (e.cpu.reg 2#5 - 112#64 + 96#64) =
      e.cpu.reg 1#5 := by
    have hbyte (j : Nat) (hj : j < 8) :
        (shaAfterCPU e.base ss).mem (e.cpu.reg 2#5 - 112#64 + 96#64 + BitVec.ofNat 64 j) =
        ss.mem (e.cpu.reg 2#5 - 112#64 + 96#64 + BitVec.ofNat 64 j) := by
      let q := e.cpu.reg 2#5 - 112#64 + 96#64 + BitVec.ofNat 64 j
      have hq_to : q.toNat = (e.cpu.reg 2#5).toNat - 112 + (96 + j) := by
        dsimp only [q]; rw [BitVec.add_assoc, bv_ofNat_add, stack_sub_add_toNat _ 112 (96 + j) (by omega) (by omega)]
      have hns_c : ¬(Crypto.RISCV64.callerStack cs).Contains q := by
        intro hp; have h := hstk_bounds q hp; omega
      have hnd_c : ¬(Crypto.RISCV64.callerOutput cs).Contains q := by
        intro hp
        apply (ha.stackApart q ?_).2.2
        · unfold spec writable Within; exact hout_bounds q hp
        · unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl, hq_to]; omega
      change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).mem q = ss.mem q
      rw [← hout1_eq]
      change out1.mem.read8 q = ss.mem q
      unfold Arm64.Memory.read8; rw [frame1 q hns_c hnd_c]; rfl
    have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
    have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
    have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
    have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
    simp only [BitVec.add_zero] at b0
    rw [← hse.slotRa]
    simp only [read64Mem]
    rw [b7, b6, b5, b4, b3, b2, b1, b0]
  have hloaded_out : CodeLoaded e.base (shaAfterCPU e.base ss).mem := by
    intro j hj
    let q := e.base + BitVec.ofNat 64 j
    have hno := hplaced.noWrap; have hts : textSize = 1456 := rfl
    have hq_to : q.toNat = e.base.toNat + j := by
      dsimp only [q]
      have h1 : e.base.toNat + j < 2 ^ 64 := by omega
      have h2 : j < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1]
    have hq_ns : ¬stack e q := by
      intro hst; apply (ha.stackApart q hst).1; unfold image; rw [hf.2.1]; unfold Within; rw [hq_to]; omega
    have hq_nw : ¬Within a.out 32 q := by
      intro hw; apply ha.dataApart q hw; unfold image; rw [hf.2.1]; unfold Within; rw [hq_to]; omega
    have hns_c : ¬(Crypto.RISCV64.callerStack cs).Contains q := by
      intro hp; apply hq_ns; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
      have h := hstk_bounds q hp; omega
    have hnd_c : ¬(Crypto.RISCV64.callerOutput cs).Contains q := by
      intro hp; apply hq_nw; unfold Within; exact hout_bounds q hp
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).mem q = imageCodeBytes[j]!
    rw [← hout1_eq]
    change out1.mem.read8 q = imageCodeBytes[j]!
    unfold Arm64.Memory.read8; rw [frame1 q hns_c hnd_c]
    exact hse.loaded j hj
  have hpres_out : ∀ r ∈ lp64dPreservedRegs, (shaAfterCPU e.base ss).reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    rw [hreg_same, hcall.preserved r hr_mem]
    exact hse.pres r hr_mem
  have ha0_out : (shaAfterCPU e.base ss).reg 10#5 = 0#64 := by
    rw [hreg_same, show (10#5 : Reg) = 10 from rfl, hcall.status]; rfl
  have hexit : ShaExitState e m a (shaAfterCPU e.base ss) :=
    { pc := by rw [hpc_same, hcall.pc, show (1 : Reg) = 1#5 from rfl, hse.ra]
      sp := hpres_out 2 (by decide)
      a0 := ha0_out
      pres := hpres_out
      loaded := hloaded_out
      slotRa := hslot_ra_out
      digest := hdigest_out
      outside := hframe_out }
  have hevs_prop : ∀ ev ∈ cryptoEvents e.base ss (shaCallCount ss),
      (e.cpu.reg 2#5 - ev.sp).toNat ≤ 592 ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.out 32 p) := by
    intro ev hev
    unfold cryptoEvents at hev
    rw [List.mem_map] at hev
    obtain ⟨cacc, hcacc_mem, rfl⟩ := hev
    have hsp_ev : (e.cpu.reg 2#5 - (ss.reg 2#5 - 480#64)).toNat = 592 := by
      rw [hse.sp]
      rw [show e.cpu.reg 2#5 - 112#64 - 480#64 = e.cpu.reg 2#5 - 592#64 from by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          show (-112#64 + -480#64 : BitVec 64) = -592#64 from rfl, ← BitVec.sub_eq_add_neg]]
      have hsub_nat := stack_sub_toNat (e.cpu.reg 2#5) 592 (by omega)
      rw [BitVec.toNat_sub_of_le (by change (e.cpu.reg 2#5 - 592#64).toNat ≤ (e.cpu.reg 2#5).toNat; omega), hsub_nat]
      omega
    cases cacc with
    | fetch pc _ =>
      refine ⟨by simpa [cryptoAccessToEvent] using le_of_eq hsp_ev, rfl, by simp [cryptoAccessToEvent]⟩
    | read ad w =>
      refine ⟨by simpa [cryptoAccessToEvent] using le_of_eq hsp_ev, rfl, ?_⟩
      intro acc hacc p hp
      simp only [cryptoAccessToEvent, List.mem_singleton] at hacc
      subst acc
      have hdata : Crypto.RISCV64.Access.read ad w ∈
          Crypto.RISCV64.dataTrace (Crypto.RISCV64.callCode (shaCallCount ss)) cs := by
        rw [Crypto.RISCV64.dataTrace_eq, List.mem_filter]
        exact ⟨by simpa [hcount_eq] using hcacc_mem, rfl⟩
      have hcd := Crypto.RISCV64.call_data_footprint shaBase cs _ entry.decoded_layout.1 (.read ad w)
        (by simpa [hcount_eq, hmsg_len] using hdata)
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨off, hoff, rfl⟩ := hp
      rcases hcd with ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩
      · left; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
        rw [hcs_sp_sub, BitVec.add_assoc, bv_ofNat_add, stack_sub_add_toNat _ 592 (baseOff + off) (by omega) (by omega)]
        omega
      · left; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, BitVec.add_assoc, bv_ofNat_add,
            BitVec.add_assoc, bv_ofNat_add, stack_sub_add_toNat _ 112 (8 + (baseOff + off)) (by omega) (by omega)]
        omega
      · left; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
        have hpay : Crypto.RISCV64.inputPayload cs = e.cpu.reg 2#5 - 112#64 + 32#64 := by
          unfold Crypto.RISCV64.inputPayload
          have h16 : e.cpu.reg 2#5 - 112#64 + 8#64 + 8#64 = e.cpu.reg 2#5 - 112#64 + 16#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, show (8 : Addr) = 8#64 from rfl,
              h16, hcs_read64, hse.slotOff, BitVec.add_assoc]
          rfl
        rw [hpay, BitVec.add_assoc, bv_ofNat_add, BitVec.add_assoc, bv_ofNat_add,
            stack_sub_add_toNat _ 112 (32 + (baseOff + off)) (by omega) (by omega)]
        omega
      · right; left; unfold image; rw [hf.2.1]
        have hno := hplaced.noWrap; have hts : textSize = 1456 := rfl
        have hsha : shaBase + BitVec.ofNat 64 baseOff + BitVec.ofNat 64 off =
            e.base + BitVec.ofNat 64 (112 + (baseOff + off)) := by
          change e.base + 112#64 + BitVec.ofNat 64 baseOff + BitVec.ofNat 64 off = _
          rw [BitVec.add_assoc, BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add]
        rw [sha_image_size] at fit; unfold shaImageSize at fit
        have h64 : e.base.toNat + (112 + (baseOff + off)) < 2 ^ 64 := by omega
        have h64b : 112 + (baseOff + off) < 2 ^ 64 := by omega
        unfold Within
        rw [hsha, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64b, Nat.mod_eq_of_lt h64]
        omega
    | write ad w =>
      refine ⟨by simpa [cryptoAccessToEvent] using le_of_eq hsp_ev, rfl, ?_⟩
      intro acc hacc p hp
      simp only [cryptoAccessToEvent, List.mem_singleton] at hacc
      subst acc
      have hdata : Crypto.RISCV64.Access.write ad w ∈
          Crypto.RISCV64.dataTrace (Crypto.RISCV64.callCode (shaCallCount ss)) cs := by
        rw [Crypto.RISCV64.dataTrace_eq, List.mem_filter]
        exact ⟨by simpa [hcount_eq] using hcacc_mem, rfl⟩
      have hcd := Crypto.RISCV64.call_data_footprint shaBase cs _ entry.decoded_layout.1 (.write ad w)
        (by simpa [hcount_eq, hmsg_len] using hdata)
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨off, hoff, rfl⟩ := hp
      rcases hcd with ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩
      · left; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
        rw [hcs_sp_sub, BitVec.add_assoc, bv_ofNat_add, stack_sub_add_toNat _ 592 (baseOff + off) (by omega) (by omega)]
        omega
      · right; right; refine ⟨rfl, ?_⟩
        unfold Within
        have hfits : Fits a.out 32 := he.2.2.2.2.2.1
        have hadd_lt : a.out + (baseOff + off) < 2 ^ 64 := by unfold Fits at hfits; omega
        have hbo_lt : baseOff + off < 2 ^ 64 := by omega
        have ha_lt : a.out < 2 ^ 64 := by unfold Fits at hfits; omega
        rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, BitVec.add_assoc, bv_ofNat_add, addr,
            BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hbo_lt, Nat.mod_eq_of_lt hadd_lt]
        omega
  have hce_out : Crypto.RISCV64.CallEntry (e.base + 112#64) (toCryptoCPU ss (shaPerm e.base))
      (bytesAt m a.left 32 ++ bytesAt m a.right 32) := by
    simpa only [hmsg_eq_concat] using entry.decoded_layout.1
  have hwalk_sha : ∀ mf sf evsTail, SailWalk e.base (e.base + 112#64) final1 (shaAfterCPU e.base ss) mf sf evsTail →
      SailWalk e.base (e.base + 112#64) ms ss mf sf (cryptoEvents e.base ss (shaCallCount ss) ++ evsTail) := by
    intro mf sf evsTail htail
    have hrun_sha : (sailRunToReturn (Crypto.RISCV64.callSteps (shaCallCount ss))).run ms = .ok true final1 := by
      rw [hcount_eq, ← hmsg_len]; exact hcall.sailRun
    exact SailWalk.callSha hse.pc hrun_sha hag_final htail
  exact ⟨final1, shaAfterCPU e.base ss, hb_final, hag_final, hexit, hwalk_sha, hce_out, hevs_prop⟩

def epilogueEvents (base sp0 : Addr) : List Event :=
  let sp1 := sp0 - 112#64
  [ { pc := base + 106#64, sp := sp1, accesses := [⟨false, sp1 + 96#64, 8⟩], target := none },
    { pc := base + 108#64, sp := sp1, accesses := [], target := none },
    { pc := base + 110#64, sp := sp0, accesses := [], target := none } ]

set_option linter.unusedSimpArgs false in
private theorem run_epilogue {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {ms : SailMachine} {ss : CPU} (hb : ScalarBoard ms) (hag : StateAgrees ramWindowPred ms ss)
    (hse : ShaExitState e m a ss) :
    ∃ fSail fCpu,
      SailWalk e.base (e.base + 112#64) ms ss fSail fCpu (epilogueEvents e.base (e.cpu.reg 2#5)) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsBytes fCpu.mem a.out (hashPairDigest m a) ∧
      (∀ p, ¬Within a.out 32 p → ¬stack e p → fCpu.mem p = m p) := by
  have hf := hr.hfix; have ha := hr.hadm
  have hplaced : RAMWindow e.base textSize := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hne := run_hne_off hplaced
  -- 1. i6a @ 0x6a: c.ld ra, 96(sp)
  have hwin96 : RAMWindow (ss.reg 2#5 + ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hse.sp, show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 96#64 from by decide]
    exact runEnv_stack112_win hr 96 8 (by omega) (by omega)
  have hal96 : (ss.reg 2#5 + ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hse.sp, show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 96#64 from by decide]
    exact runEnv_stack_aligned hr 96 (by omega) (by decide)
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_rvc_ldsp hb hag hplaced hbase8 hse.loaded 106 hse.pc (by decide) (by decide) 0x7086#16 hhalf_6a (hrvc_true _ (by right; right; right; right; right; right; right; right; right; left; rfl))
    i6a (dec16_part2 ms hb.misa).2.2.2.1 1#5 0x0c#6 0x060#12 rfl rfl rfl hwin96 hal96
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep ss i6a := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 108#64 := by rw [hs1_eq, cpuStep_c_ldsp, cpuPut_pc]; simp [cpuAdvance, hse.pc, BitVec.add_assoc]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep_c_ldsp, cpuPut_reg_self _ (by decide), hse.sp,
        show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 96#64 from by decide, hse.slotRa]
  have hs1_reg {r : Reg} (hr1 : r ≠ 1#5) : s1.reg r = ss.reg r := by
    rw [hs1_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr1]; rfl
  have hs1_mem : s1.mem = ss.mem := by rw [hs1_eq, cpuStep_c_ldsp, cpuPut_mem]; rfl
  have hev1 : mkEvent ss i6a = { pc := e.base + 106#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [⟨false, e.cpu.reg 2#5 - 112#64 + 96#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hse.pc, hse.sp,
      show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 96#64 from by decide]
  -- 2. i6c @ 0x6c: c.addi16sp 112
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_i6c hb1 hag1 hplaced hbase8 (by rw [hs1_mem]; exact hse.loaded) hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i6c := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 110#64 := by rw [hs2_eq, cpuStep_c_addi16sp, cpuPut_pc]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_eq, cpuStep_c_addi16sp, cpuPut_reg_self _ (by decide), hs1_reg (by decide), hse.sp,
        show ((0x07#6 : BitVec 6) +++ 0#4).signExtend 64 = 112#64 from rfl, BitVec.sub_add_cancel]
  have hs2_reg {r : Reg} (hr2 : r ≠ 2#5) : s2.reg r = s1.reg r := by
    rw [hs2_eq, cpuStep_c_addi16sp, cpuPut_reg_ne _ hr2]; rfl
  have hs2_mem : s2.mem = ss.mem := by rw [hs2_eq, cpuStep_c_addi16sp, cpuPut_mem]; exact hs1_mem
  have hev2 : mkEvent s1 i6c = { pc := e.base + 108#64, sp := e.cpu.reg 2#5 - 112#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs1_pc, hs1_reg, hse.sp]
  -- 3. i6e @ 0x6e: c.jr ra
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_reg (by decide), hs1_ra]
  have hra2 : (s2.reg 1#5).toNat % 2 = 0 := by rw [hs2_ra]; exact ha.raEven
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_i6e hb2 hag2 hplaced hbase8 (by rw [hs2_mem]; exact hse.loaded) hs2_pc hra2
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i6e := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.cpu.reg 1#5 := by rw [hs3_eq, cpuStep_c_jr, hs2_ra]
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_c_jr]; rfl
  have hs3_mem : s3.mem = ss.mem := by rw [hs3_eq, cpuStep_c_jr, hs2_mem]
  have hev3 : mkEvent s2 i6e = { pc := e.base + 110#64, sp := e.cpu.reg 2#5, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs2_pc, hs2_sp]
  have hpres3 : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    have hinv := hse.pres r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs3_reg, hs2_sp]
    all_goals
      (simpa (discharger := decide) [hs3_reg, hs2_reg, hs1_reg] using hinv)
  have w2 := SailWalk.last' (eBase := e.base) (by rw [hs2_pc]; exact hne 110 (by omega)) hs3 rfl hs3_eq hag3
  have w1 := SailWalk.step' (by rw [hs1_pc]; exact hne 108 (by omega)) hs2 rfl hs2_eq hag2 w2
  have w0 := SailWalk.step' (by rw [hse.pc]; exact hne 106 (by omega)) hs1 rfl hs1_eq hag1 w1
  have hevs_eq : [mkEvent ss i6a, mkEvent s1 i6c, mkEvent s2 i6e] = epilogueEvents e.base (e.cpu.reg 2#5) := by
    rw [hev1, hev2, hev3]; rfl
  rw [hevs_eq] at w0
  refine ⟨m3, s3, w0, hs3_pc, ?_, hpres3, ?_, ?_⟩
  · rw [hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hse.a0]
  · rw [hs3_mem]; exact hse.digest
  · intro p hnd hns; rw [hs3_mem]; exact hse.outside p hnd hns

/-! ## Section 10: `fullEvents`, `equal`, `publicTrace`, and `nonVacuity` -/

def fullEvents (e : Lantern.Proofs.RISCV64.Contract.Env) (a : Args) (ss : CPU) : List Event :=
  preShaEvents e.base (e.cpu.reg 2#5) a.left a.right ++
  cryptoEvents e.base ss (shaCallCount ss) ++
  epilogueEvents e.base (e.cpu.reg 2#5)

private theorem exec_full {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∃ fSail fCpu ss,
      SailWalk e.base (e.base + 112#64) e.sail e.cpu fSail fCpu (fullEvents e a ss) ∧
      ShaEntryState e m a ss ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsBytes fCpu.mem a.out (hashPairDigest m a) ∧
      (∀ p, ¬Within a.out 32 p → ¬stack e p → fCpu.mem p = m p) ∧
      Crypto.RISCV64.CallEntry (e.base + 112#64) (toCryptoCPU ss (shaPerm e.base))
        (bytesAt m a.left 32 ++ bytesAt m a.right 32) ∧
      (∀ ev ∈ cryptoEvents e.base ss (shaCallCount ss),
        (e.cpu.reg 2#5 - ev.sp).toNat ≤ 592 ∧ ev.target = none ∧
        ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.out 32 p)) := by
  obtain ⟨m1, ss, hb1, hag1, hse, hw1⟩ := run_to_shaEntry hr
  obtain ⟨m2, s2, hb2, hag2, hexit, hw2, hce, hcrypt⟩ := run_sha hr hb1 hag1 hse
  obtain ⟨fSail, fCpu, hw3, hpc, ha0, hpres, hdig, hout⟩ := run_epilogue hr hb2 hag2 hexit
  have hwalk := hw1 fSail fCpu _ (hw2 fSail fCpu _ hw3)
  have hwalk' : SailWalk e.base (e.base + 112#64) e.sail e.cpu fSail fCpu (fullEvents e a ss) := by
    simpa only [fullEvents, List.append_assoc] using hwalk
  exact ⟨fSail, fCpu, ss, hwalk', hse, hpc, ha0, hpres, hdig, hout, hce, hcrypt⟩

private theorem events_stack_use {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) {ss : CPU}
    (hcrypt : ∀ ev ∈ cryptoEvents e.base ss (shaCallCount ss),
      (e.cpu.reg 2#5 - ev.sp).toNat ≤ 592 ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.out 32 p)) :
    stackUse e (fullEvents e a ss) ≤ 592 := by
  have hstkRam := runEnv_stackRAM hr
  have hfold : ∀ (l : List Event) (init : Nat), init ≤ 592 →
      (∀ ev ∈ l, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 592) →
      (l.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max init ≤ 592 := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons hd tl ih =>
      intro init hi hl
      apply ih (max init (e.cpu.reg 2#5 - hd.sp).toNat) (Nat.max_le.mpr ⟨hi, hl hd (List.mem_cons_self)⟩)
      intro ev hev; exact hl ev (List.mem_cons_of_mem _ hev)
  apply hfold _ 0 (by omega)
  intro ev hev
  have h112 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 112#64)).toNat = 112 := by
    obtain ⟨hlo, hhi⟩ := hstkRam
    have hle : e.cpu.reg 2#5 - 112#64 ≤ e.cpu.reg 2#5 := by
      simp only [BitVec.le_def]; rw [stack_sub_toNat _ 112 (by omega)]; omega
    rw [BitVec.toNat_sub_of_le hle, stack_sub_toNat _ 112 (by omega)]
    omega
  simp only [fullEvents, preShaEvents, List.mem_append] at hev
  rcases hev with (((h | h) | h) | h) | h
  · simp only [phaseAEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    all_goals (dsimp only; rw [h112]; omega)
  · simp only [phaseBEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; rw [h112]; omega)
  · simp only [phaseCEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; rw [h112]; omega)
  · exact (hcrypt ev h).1
  · simp only [epilogueEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · dsimp only; rw [h112]; omega
    · dsimp only; rw [h112]; omega
    · simp

private theorem events_calls {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) {ss : CPU}
    (hcrypt : ∀ ev ∈ cryptoEvents e.base ss (shaCallCount ss),
      (e.cpu.reg 2#5 - ev.sp).toNat ≤ 592 ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.out 32 p)) :
    ∀ c ∈ calls e (fullEvents e a ss), c ∈ spec.callees := by
  have hf := hr.hfix
  intro c hc
  simp only [calls, fullEvents, preShaEvents, List.mem_filterMap, List.mem_append] at hc
  obtain ⟨ev, hev, hmap⟩ := hc
  rcases hev with (((h | h) | h) | h) | h
  · simp only [phaseAEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hmap
  · simp only [phaseBEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hmap
  · simp only [phaseCEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (try (simp at hmap; done))
    simp only [Option.map_some, Option.some.injEq] at hmap
    rw [← hmap, hf.2.2.2.1]
    simp [spec]
  · rw [(hcrypt ev h).2.1] at hmap; simp at hmap
  · simp only [epilogueEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp at hmap

private theorem events_dataBytes {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) {ss : CPU}
    (hcrypt : ∀ ev ∈ cryptoEvents e.base ss (shaCallCount ss),
      (e.cpu.reg 2#5 - ev.sp).toNat ≤ 592 ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.out 32 p)) :
    (∀ p ∈ dataBytes e true (fullEvents e a ss), spec.writable m a p) ∧
    (∀ p ∈ dataBytes e false (fullEvents e a ss), spec.readable m a p ∨ spec.writable m a p) := by
  have he := hr.hentry
  have ha := hr.hadm
  have hbd : e.bound = 592 := ha.stackBound
  have hstkRam := runEnv_stackRAM hr
  have hsp1_mem (k : Nat) (hk : k < 112) : stack e (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 k) := by
    unfold stack
    rw [hbd, show (2 : Reg) = 2#5 from rfl, stack_sub_add_toNat _ 112 k (by omega) (by omega)]
    omega
  have hsp1_range (off len : Nat) (hlen : off + len ≤ 112) :
      ∀ p ∈ DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off, len⟩, stack e p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [BitVec.add_assoc, bv_ofNat_add]
    exact hsp1_mem (off + j) (by omega)
  have hsp1_range2 (off1 off2 len : Nat) (hlen : off1 + off2 + len ≤ 112) :
      ∀ p ∈ DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off1 + BitVec.ofNat 64 off2, len⟩, stack e p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [BitVec.add_assoc, bv_ofNat_add, BitVec.add_assoc, bv_ofNat_add]
    exact hsp1_mem (off1 + (off2 + j)) (by omega)
  have hsp1_range_r (off len : Nat) (hlen : off + len ≤ 112) :
      ∀ p ∈ DataAccess.addresses ⟨false, e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off, len⟩, stack e p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [BitVec.add_assoc, bv_ofNat_add]
    exact hsp1_mem (off + j) (by omega)
  have hbuf_range (ptr : Nat) (hfit : Fits ptr 32) (off : Nat) (hoff : off + 8 ≤ 32) :
      ∀ p ∈ DataAccess.addresses ⟨false, addr ptr + BitVec.ofNat 64 off, 8⟩, Within ptr 32 p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [BitVec.add_assoc, bv_ofNat_add, addr_add_nat ptr (off + j) (by unfold Fits at hfit; omega)]
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    omega
  have hacc : ∀ ev ∈ fullEvents e a ss, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
      stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.out 32 p) ∨
      (acc.write = false ∧ (Within a.left 32 p ∨ Within a.right 32 p)) := by
    intro ev hev acc hacc p hp
    simp only [fullEvents, preShaEvents, List.mem_append] at hev
    rcases hev with (((h | h) | h) | h) | h
    · simp only [phaseAEvents, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_singleton, List.not_mem_nil] at hacc <;> subst acc <;> left
      · exact hsp1_range 96 8 (by omega) p hp
      · exact hsp1_range 0 8 (by omega) p hp
      · exact hsp1_range 8 8 (by omega) p hp
      · exact hsp1_range 16 8 (by omega) p hp
      · exact hsp1_range 24 8 (by omega) p hp
    · simp only [phaseBEvents, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_singleton, List.not_mem_nil] at hacc <;> subst acc
      · right; right; right; exact ⟨rfl, Or.inl (hbuf_range a.left he.2.1 0 (by omega) p hp)⟩
      · right; right; right; exact ⟨rfl, Or.inl (hbuf_range a.left he.2.1 8 (by omega) p hp)⟩
      · left; exact hsp1_range2 32 0 8 (by omega) p hp
      · left; exact hsp1_range2 32 8 8 (by omega) p hp
      · right; right; right; exact ⟨rfl, Or.inl (hbuf_range a.left he.2.1 16 (by omega) p hp)⟩
      · right; right; right; exact ⟨rfl, Or.inl (hbuf_range a.left he.2.1 24 (by omega) p hp)⟩
      · left; exact hsp1_range2 32 16 8 (by omega) p hp
      · left; exact hsp1_range2 32 24 8 (by omega) p hp
    · simp only [phaseCEvents, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_singleton, List.not_mem_nil] at hacc <;> subst acc
      · right; right; right; exact ⟨rfl, Or.inr (hbuf_range a.right he.2.2.2.1 0 (by omega) p hp)⟩
      · right; right; right; exact ⟨rfl, Or.inr (hbuf_range a.right he.2.2.2.1 8 (by omega) p hp)⟩
      · left; exact hsp1_range2 64 0 8 (by omega) p hp
      · left; exact hsp1_range2 64 8 8 (by omega) p hp
      · right; right; right; exact ⟨rfl, Or.inr (hbuf_range a.right he.2.2.2.1 16 (by omega) p hp)⟩
      · right; right; right; exact ⟨rfl, Or.inr (hbuf_range a.right he.2.2.2.1 24 (by omega) p hp)⟩
      · left; exact hsp1_range2 64 16 8 (by omega) p hp
      · left; exact hsp1_range2 64 24 8 (by omega) p hp
      · left; exact hsp1_range_r 0 8 (by omega) p hp
    · rcases hcrypt ev h with ⟨_, _, hf_ev⟩
      rcases hf_ev acc hacc p hp with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
    · simp only [epilogueEvents, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp only [List.mem_singleton, List.not_mem_nil] at hacc
      subst acc; left; exact hsp1_range_r 96 8 (by omega) p hp
  constructor
  · intro p hp
    dsimp only [dataBytes] at hp
    rcases List.mem_filter.mp hp with ⟨hp1, hp2⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp2
    rcases List.mem_flatMap.mp hp1 with ⟨acc, hacc_filt, hpad⟩
    rcases List.mem_filter.mp hacc_filt with ⟨hacc_ev, hwr⟩
    simp only [beq_iff_eq] at hwr
    rcases List.mem_flatMap.mp hacc_ev with ⟨ev, hev, hacc_mem⟩
    rcases hacc ev hev acc hacc_mem p hpad with hs | hi | ⟨_, hw⟩ | ⟨hwf, _⟩
    · exact absurd hs hp2.1
    · exact absurd hi hp2.2
    · exact hw
    · rw [hwr] at hwf; cases hwf
  · intro p hp
    dsimp only [dataBytes] at hp
    rcases List.mem_filter.mp hp with ⟨hp1, hp2⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp2
    rcases List.mem_flatMap.mp hp1 with ⟨acc, hacc_filt, hpad⟩
    rcases List.mem_filter.mp hacc_filt with ⟨hacc_ev, _⟩
    rcases List.mem_flatMap.mp hacc_ev with ⟨ev, hev, hacc_mem⟩
    rcases hacc ev hev acc hacc_mem p hpad with hs | hi | ⟨_, hw⟩ | ⟨_, hr_b⟩
    · exact absurd hs hp2.1
    · exact absurd hi hp2.2
    · exact Or.inr hw
    · exact Or.inl hr_b

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat :=
  34 + 2 * (Crypto.RISCV64.callCode 64).length

private theorem accessTrace_length_le (code : List Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) :
    (Crypto.RISCV64.accessTrace code s).length ≤ 2 * code.length := by
  induction code generalizing s with
  | nil => simp [Crypto.RISCV64.accessTrace]
  | cons i tl ih =>
    have hobs : (i.observations s).length ≤ 2 := by
      unfold Crypto.RISCV64.Instruction.observations
      cases i.op <;> simp [Crypto.RISCV64.Op.accesses]
    simp only [Crypto.RISCV64.accessTrace, List.length_append, List.length_cons]
    have iht := ih (i.step s)
    omega

private theorem fullEvents_length_le {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) (ss : CPU)
    (hse : ShaEntryState e m a ss) :
    (fullEvents e a ss).length ≤ stepBound m a := by
  have hstkRam := runEnv_stackRAM hr
  have hcnt : shaCallCount ss = 64 := by
    unfold shaCallCount
    rw [hse.a0, BitVec.add_assoc, show (8#64 : Addr) + 16#64 = 24#64 from rfl, hse.slotCnt]; rfl
  have hcrypt_len : (cryptoEvents e.base ss (shaCallCount ss)).length ≤
      2 * (Crypto.RISCV64.callCode 64).length := by
    unfold cryptoEvents
    rw [List.length_map, hcnt]
    exact accessTrace_length_le _ _
  simp only [fullEvents, preShaEvents, List.length_append, stepBound]
  have hpa : (phaseAEvents e.base (e.cpu.reg 2#5)).length = 10 := rfl
  have hpb : (phaseBEvents e.base (e.cpu.reg 2#5) a.left).length = 9 := rfl
  have hpc : (phaseCEvents e.base (e.cpu.reg 2#5) a.right).length = 12 := rfl
  have hepi : (epilogueEvents e.base (e.cpu.reg 2#5)).length = 3 := rfl
  omega

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

private theorem runEnv_of_entry_adm {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    (hentry : spec.entry m a) (hadm : machine.admissible e m a) : RunEnv e m a :=
  ⟨hadm.1, hadm.2, hentry⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hentry hadm
  change Lantern.Proofs.RISCV64.Contract.Env at e
  have hr := runEnv_of_entry_adm hentry hadm
  obtain ⟨fSail, fCpu, ss, hwalk, hse, hfpc, hfa0, hfpres, hdig, hout, _, hcrypt⟩ := exec_full hr
  let f0 : Lantern.Proofs.RISCV64.Contract.Final := ⟨fSail, fCpu⟩
  let evs := fullEvents e a ss
  let run0 := project e fCpu evs
  refine ⟨⟨f0, run0, ⟨evs, by rw [hr.hfix.2.2.2.2.2.2.2.2.2.2]; exact hwalk, rfl⟩⟩, ?_⟩
  intro f run hexec
  rcases hexec with ⟨evs', hexec', rfl⟩
  have hexec'' : SailWalk e.base (e.base + 112#64) e.sail e.cpu f.sail f.cpu evs' := by
    rw [← hr.hfix.2.2.2.2.2.2.2.2.2.2]; exact hexec'
  obtain ⟨_, hcpu, hevs⟩ := SailWalk.unique hexec'' hwalk
  subst hevs
  have hproj : project e f.cpu evs = run0 := by rw [hcpu]
  rw [hproj]
  have hstk := events_stack_use hr hcrypt
  have hstp := fullEvents_length_le hr ss hse
  obtain ⟨hwr_d, hrd_d⟩ := events_dataBytes hr hcrypt
  dsimp only [run0, project, evs]
  refine ⟨?_, ?_⟩
  · refine
      { result := ⟨by simp [hfa0]; rfl, hdig⟩
        writes := fun p hp => Or.inl (hwr_d p hp)
        reads := fun p hp => by rcases hrd_d p hp with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
        unchanged := fun p hnw _ hns => hout p hnw hns
        rollback := fun _ p hp => by cases hp
        noFailedEffects := fun _ => rfl
        calls := events_calls hr hcrypt
        stack := by dsimp only [spec]; exact hstk
        steps := hstp
        effects := rfl }
  · dsimp only [machine, Lantern.Proofs.RISCV64.Contract.machine, Returned]
    rw [hcpu]
    exact ⟨hfpc, hfpres⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hentry1 hentry2 hadm1 hadm2 hpub _ hexec1 hexec2
  change Lantern.Proofs.RISCV64.Contract.Env at e₁ e₂
  have hr1 := runEnv_of_entry_adm hentry1 hadm1
  have hr2 := runEnv_of_entry_adm hentry2 hadm2
  obtain ⟨f₁', c₁', ss₁, hwalk1', hse1, _, _, _, _, _, hce1, _⟩ := exec_full hr1
  obtain ⟨f₂', c₂', ss₂, hwalk2', hse2, _, _, _, _, _, hce2, _⟩ := exec_full hr2
  rcases hexec1 with ⟨evs1, hwalk1, rfl⟩
  rcases hexec2 with ⟨evs2, hwalk2, rfl⟩
  have hwalk1a : SailWalk e₁.base (e₁.base + 112#64) e₁.sail e₁.cpu f₁.sail f₁.cpu evs1 := by
    rw [← hr1.hfix.2.2.2.2.2.2.2.2.2.2]; exact hwalk1
  have hwalk2a : SailWalk e₂.base (e₂.base + 112#64) e₂.sail e₂.cpu f₂.sail f₂.cpu evs2 := by
    rw [← hr2.hfix.2.2.2.2.2.2.2.2.2.2]; exact hwalk2
  obtain ⟨_, _, hevs1⟩ := SailWalk.unique hwalk1a hwalk1'
  obtain ⟨_, _, hevs2⟩ := SailWalk.unique hwalk2a hwalk2'
  subst hevs1; subst hevs2
  have hbase_eq : e₁.base = e₂.base := hpub.1
  have hsp_eq : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hcnt1 : shaCallCount ss₁ = 64 := by
    unfold shaCallCount
    rw [hse1.a0, BitVec.add_assoc, show (8#64 : Addr) + 16#64 = 24#64 from rfl, hse1.slotCnt]; rfl
  have hcnt2 : shaCallCount ss₂ = 64 := by
    unfold shaCallCount
    rw [hse2.a0, BitVec.add_assoc, show (8#64 : Addr) + 16#64 = 24#64 from rfl, hse2.slotCnt]; rfl
  have hcrypt_eq : cryptoEvents e₁.base ss₁ (shaCallCount ss₁) = cryptoEvents e₂.base ss₂ (shaCallCount ss₂) := by
    have he1 : Crypto.RISCV64.PublicAgreement (Crypto.RISCV64.publicRegs Crypto.RISCV64.entryPublicRegs)
        (toCryptoCPU ss₁ (shaPerm e₁.base)) (toCryptoCPU ss₂ (shaPerm e₂.base)) := by
      refine ⟨by change ss₁.pc = ss₂.pc; rw [hse1.pc, hse2.pc, hbase_eq], ?_⟩
      intro r hr_mem
      simp only [Crypto.RISCV64.publicRegs, Crypto.RISCV64.entryPublicRegs, Bool.or_eq_true,
        beq_iff_eq, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
      rcases hr_mem with rfl | rfl | rfl | rfl | rfl
      · simp [toCryptoCPU_reg, Lantern.Proofs.RISCV64.Contract.CPU.reg]
      · simp [toCryptoCPU_reg, hse1.ra, hse2.ra, hbase_eq]
      · simp [toCryptoCPU_reg, hse1.sp, hse2.sp, hsp_eq]
      · simp [toCryptoCPU_reg, hse1.a0, hse2.a0, hsp_eq]
      · simp [toCryptoCPU_reg, hse1.a1, hse2.a1]
    have hread64 (s : CPU) (b a : Addr) :
        Arm64.Memory.read64 (toCryptoCPU s (shaPerm b)).mem a = read64Mem s.mem a := by
      simp [Arm64.Memory.read64, Arm64.Memory.read8, toCryptoCPU, Arm64.Memory.ofFn, read64Mem, BitVec.add_zero]
    have hpay1 : Crypto.RISCV64.inputPayload (toCryptoCPU ss₁ (shaPerm e₁.base)) =
        e₁.cpu.reg 2#5 - 112#64 + 32#64 := by
      have h16 : e₁.cpu.reg 2#5 - 112#64 + 8#64 + 8#64 = e₁.cpu.reg 2#5 - 112#64 + 16#64 := by
        rw [BitVec.add_assoc]; rfl
      unfold Crypto.RISCV64.inputPayload
      rw [show (10 : Crypto.RISCV64.Reg) = 10#5 from rfl, toCryptoCPU_reg, hse1.a0,
          show (8 : Addr) = 8#64 from rfl, h16, hread64, hse1.slotOff, BitVec.add_assoc]; rfl
    have hpay2 : Crypto.RISCV64.inputPayload (toCryptoCPU ss₂ (shaPerm e₂.base)) =
        e₂.cpu.reg 2#5 - 112#64 + 32#64 := by
      have h16 : e₂.cpu.reg 2#5 - 112#64 + 8#64 + 8#64 = e₂.cpu.reg 2#5 - 112#64 + 16#64 := by
        rw [BitVec.add_assoc]; rfl
      unfold Crypto.RISCV64.inputPayload
      rw [show (10 : Crypto.RISCV64.Reg) = 10#5 from rfl, toCryptoCPU_reg, hse2.a0,
          show (8 : Addr) = 8#64 from rfl, h16, hread64, hse2.slotOff, BitVec.add_assoc]; rfl
    have hsp1_eq : ss₁.reg 2#5 - 480#64 = ss₂.reg 2#5 - 480#64 := by
      rw [hse1.sp, hse2.sp, hsp_eq]
    have hcall_eq : Crypto.RISCV64.accessTrace (Crypto.RISCV64.callCode 64) (toCryptoCPU ss₁ (shaPerm e₁.base)) =
        Crypto.RISCV64.accessTrace (Crypto.RISCV64.callCode 64) (toCryptoCPU ss₂ (shaPerm e₂.base)) := by
      have ha1 : (bytesAt m₁ a.left 32 ++ bytesAt m₁ a.right 32).size = 64 := by
        rw [ByteArray.size_append, bytesAt_size, bytesAt_size]
      have ha2 : (bytesAt m₂ a.left 32 ++ bytesAt m₂ a.right 32).size = 64 := by
        rw [ByteArray.size_append, bytesAt_size, bytesAt_size]
      have hce2' : Crypto.RISCV64.CallEntry (e₁.base + 112#64) (toCryptoCPU ss₂ (shaPerm e₂.base))
          (bytesAt m₂ a.left 32 ++ bytesAt m₂ a.right 32) := by
        rw [hbase_eq]; exact hce2
      have hacc := Crypto.RISCV64.call_public_accesses (e₁.base + 112#64)
        (toCryptoCPU ss₁ (shaPerm e₁.base)) (toCryptoCPU ss₂ (shaPerm e₂.base))
        (bytesAt m₁ a.left 32 ++ bytesAt m₁ a.right 32)
        (bytesAt m₂ a.left 32 ++ bytesAt m₂ a.right 32) hce1 hce2' he1
        (ha1.trans ha2.symm) (hpay1.trans (by rw [hsp_eq]; exact hpay2.symm))
      simpa only [ha1, ha2] using hacc
    unfold cryptoEvents
    rw [hcnt1, hcnt2, hsp1_eq, hcall_eq]
  have hevs_eq : fullEvents e₁ a ss₁ = fullEvents e₂ a ss₂ := by
    unfold fullEvents preShaEvents
    rw [hcrypt_eq, hbase_eq, hsp_eq]
  have hpred : ∀ q : Addr,
      (!decide (Lantern.Proofs.RISCV64.Contract.stack e₁ q) &&
       !decide (Lantern.Proofs.RISCV64.Contract.image e₁ q)) =
      (!decide (Lantern.Proofs.RISCV64.Contract.stack e₂ q) &&
       !decide (Lantern.Proofs.RISCV64.Contract.image e₂ q)) := by
    intro q
    have hst : Lantern.Proofs.RISCV64.Contract.stack e₁ q ↔
        Lantern.Proofs.RISCV64.Contract.stack e₂ q := by
      unfold Lantern.Proofs.RISCV64.Contract.stack
      rw [show (2 : Reg) = 2#5 from rfl, hpub.2.2.2.1, hsp_eq]
    have him : Lantern.Proofs.RISCV64.Contract.image e₁ q ↔
        Lantern.Proofs.RISCV64.Contract.image e₂ q := by
      unfold Lantern.Proofs.RISCV64.Contract.image
      rw [hbase_eq, hpub.2.1]
    have hs_dec : decide (Lantern.Proofs.RISCV64.Contract.stack e₁ q) =
        decide (Lantern.Proofs.RISCV64.Contract.stack e₂ q) := by
      by_cases h : Lantern.Proofs.RISCV64.Contract.stack e₁ q
      · simp [h, hst.mp h]
      · simp [h, mt hst.mpr h]
    have hi_dec : decide (Lantern.Proofs.RISCV64.Contract.image e₁ q) =
        decide (Lantern.Proofs.RISCV64.Contract.image e₂ q) := by
      by_cases h : Lantern.Proofs.RISCV64.Contract.image e₁ q
      · simp [h, him.mp h]
      · simp [h, mt him.mpr h]
    rw [hs_dec, hi_dec]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project, dataBytes]
    rw [hevs_eq]
    congr 1; funext q; exact hpred q
  · dsimp only [project, dataBytes]
    rw [hevs_eq]
    congr 1; funext q; exact hpred q
  · dsimp only [project, calls]
    rw [hevs_eq, hr1.hfix.2.2.2.1, hr2.hfix.2.2.2.1, hbase_eq]
  · dsimp only [project]
    rw [hevs_eq]

/-! ## Section 11: Non-Vacuity Witness -/

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some (bs[i]'hi) := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [fillBytes, Std.ExtHashMap.get?_eq_getElem?]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hne : ¬(base = base + (i' + 1)) := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      have hlen : i' < rest.length := by simp at hi; omega
      have ih' := ih (base + 1) i' hlen
      rw [show base + 1 + i' = base + (i' + 1) by omega] at ih'
      simpa [Std.ExtHashMap.get?_eq_getElem?] using ih'

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : ¬(base = k) := by simp at hk; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    have hk' : k < base + 1 ∨ base + 1 + rest.length ≤ k := by simp at hk; omega
    simpa [Std.ExtHashMap.get?_eq_getElem?] using ih (base + 1) hk'

private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x81000000, 0x81800000, 0x82000000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + textSize then
    imageCodeBytes[p.toNat - 0x80000000]!
  else
    0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 imageCodeBytes

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then BitVec.ofNat 64 nvArgs.left
      else if r = 11#5 then BitVec.ofNat 64 nvArgs.right
      else if r = 12#5 then BitVec.ofNat 64 nvArgs.out
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees ramWindowPred nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  rw [ramWindowPred, decide_eq_true_eq] at hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  by_cases hk : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + textSize
  · have hlen : p.toNat - 0x80000000 < imageCodeBytes.length := by
      rw [imageCodeBytes_length]; omega
    have hhit := fillBytes_get?_hit (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      imageCodeBytes (p.toNat - 0x80000000) hlen
    rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hhit
    rw [hhit]
    dsimp only [nvMem]
    simp only [hk, and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq imageCodeBytes (p.toNat - 0x80000000) hlen).symm
  · have hmiss := fillBytes_get?_miss (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      imageCodeBytes p.toNat (by rw [imageCodeBytes_length]; omega)
    rw [hmiss, fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hp.1, by have := hp.2; omega⟩]
    simp [nvMem, hk]

private theorem nvMem_codeLoaded : CodeLoaded nvBase nvMem := by
  intro k hk
  have hts : textSize = 1456 := rfl
  have hk1456 : k < 1456 := by rw [← hts]; exact hk
  have haddr : (nvBase + BitVec.ofNat 64 k).toNat = 0x80000000 + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show nvBase.toNat = 0x80000000 from rfl,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hcond : 0x80000000 ≤ 0x80000000 + k ∧ 0x80000000 + k < 0x80000000 + textSize := by omega
  dsimp only [nvMem]
  rw [haddr]
  simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

private def nvEnv : Lantern.Proofs.RISCV64.Contract.Env :=
  { sail := nvSail
    cpu := nvCpu
    base := nvBase
    entryOffset := 0
    textBytes := textSize
    bound := 592
    calleeName := fun a => if a == nvBase + 112#64 then "crypto_sha256" else ""
    board := ScalarBoard nvSail
    view := StateAgrees ramWindowPred nvSail nvCpu
    placed := RAMWindow nvBase textSize
    imageRead := CodeLoaded nvBase nvCpu.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := SailWalk nvBase (nvBase + 112#64) }

private theorem nvEnv_fix : fixEnv nvEnv :=
  ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem nvEntry : spec.entry nvMem nvArgs := by
  unfold spec entry nvArgs
  dsimp only
  refine ⟨by decide, by unfold Fits; omega, by decide, by unfold Fits; omega,
      by decide, by unfold Fits; omega, ?_, ?_⟩
  · unfold Apart; omega
  · unfold Apart; omega

private theorem nvAdm : machine.admissible nvEnv nvMem nvArgs := by
  refine ⟨nvEnv_fix, ?_⟩
  have hplaced : RAMWindow nvBase textSize := by
    unfold RAMWindow nvBase textSize; decide
  refine
    { board := nvSail_board
      view := nvSail_view
      placed := hplaced
      imageRead := nvMem_codeLoaded
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
          change i < [nvArgs.left, nvArgs.right, nvArgs.out].length at hi
          simp only [List.length_cons, List.length_nil] at hi; omega
        rcases hi3 with rfl | rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList, nvArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1456 := rfl
        have hbd : nvEnv.bound = 592 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; rw [hb_nat, htb]; omega
        · unfold spec readable nvArgs Within; simp only; omega
        · unfold spec writable nvArgs Within; simp only; omega
      dataApart := fun p hp => by
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1456 := rfl
        unfold spec writable nvArgs Within at hp
        simp only at hp
        unfold image Within; rw [hb_nat, htb]; omega
      stackPerm := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hbd : nvEnv.bound = 592 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩
      readPerm := fun p hp => by
        unfold spec readable nvArgs Within at hp
        rcases hp with h | h <;> (
          dsimp only [nvArgs] at h
          have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
          have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
          exact hcw)
      writePerm := fun p hp => by
        unfold spec writable nvArgs Within at hp
        simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩ }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨nvEnv, nvMem, nvArgs, nvEntry, nvAdm⟩

end Lantern.RISCV64.lantern_e1_hash2
