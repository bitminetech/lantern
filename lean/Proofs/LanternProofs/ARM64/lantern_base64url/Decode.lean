import Arm64.Trusted.ISA.Semantics
import LanternModels.ARM64.lantern_base64urlImage
import LanternReference.Base64Url

/-!
Relocated A64 machine-code image and exact `Arm64.decode` witnesses for
`lantern_base64url` (`common.o`).
-/
namespace Lantern.Proofs.ARM64.lantern_base64url

open Arm64
open Lantern.Models.ARM64.lantern_base64url
open Lantern.Reference.Base64Url

def codeWordsCount : Nat := 43
def codeSize : Nat := 172
def rodataOff : Nat := 172
def textSize : Nat := 236

def relocWord1 : BitVec 32 := words0[1]! ||| (172#32 <<< 10)

def relocWords : List (BitVec 32) :=
  (words0.set! 1 relocWord1).toList

theorem relocWords_length : relocWords.length = 43 := by decide

def alphaBytes : List (BitVec 8) :=
  (List.range 64).map fun k =>
    if hk : k < 64 then
      (alphabet[k]'(by rw [alphabet_size]; exact hk)).toBitVec
    else 0#8

theorem alphaBytes_length : alphaBytes.length = 64 := by decide

def imageCodeBytes : List (BitVec 8) :=
  relocWords.flatMap Arm64.Program.wordToBytesLE ++ alphaBytes

theorem imageCodeBytes_length : imageCodeBytes.length = textSize := by decide +kernel

/-! ## Exact decoded `Arm64.Instr` constants at word offsets `0x00..0xa8` -/

def i00 : Instr := .adr true (Reg.gpr 13) 0#64
def i04 : Instr := .addSubImm .W64 .ADD (Reg.gpr 13) (Reg.gpr 13) 0x0ac#12 false
def i08 : Instr := .addSubImm .W64 .SUBS .xzr (Reg.gpr 1) 0x003#12 false
def i0c : Instr := .bCond .CC 0x54#64
def i10 : Instr := .ldr .W32 .B8 false (Reg.gpr 9) (.Offset (Reg.gpr 0) 0#64)
def i14 : Instr := .ldr .W32 .B8 false (Reg.gpr 10) (.Offset (Reg.gpr 0) 1#64)
def i18 : Instr := .ldr .W32 .B8 false (Reg.gpr 11) (.Offset (Reg.gpr 0) 2#64)
def i1c : Instr := .addSubImm .W64 .ADD (Reg.gpr 0) (Reg.gpr 0) 0x003#12 false
def i20 : Instr := .addSubImm .W64 .SUB (Reg.gpr 1) (Reg.gpr 1) 0x003#12 false
def i24 : Instr := .logicalShift .W32 .ORR (Reg.gpr 9) (Reg.gpr 11) (Reg.gpr 9) .LSL 16
def i28 : Instr := .logicalShift .W32 .ORR (Reg.gpr 9) (Reg.gpr 9) (Reg.gpr 10) .LSL 8
def i2c : Instr := .bitfield .W32 .UBFM (Reg.gpr 10) (Reg.gpr 9) 18 31
def i30 : Instr := .ldr .W32 .B8 false (Reg.gpr 10) (.RegOffset (Reg.gpr 13) (Reg.gpr 10) .UXTX 0)
def i34 : Instr := .str .B8 (Reg.gpr 10) (.PostIndex (Reg.gpr 2) 1#64)
def i38 : Instr := .bitfield .W32 .UBFM (Reg.gpr 10) (Reg.gpr 9) 12 17
def i3c : Instr := .ldr .W32 .B8 false (Reg.gpr 10) (.RegOffset (Reg.gpr 13) (Reg.gpr 10) .UXTX 0)
def i40 : Instr := .str .B8 (Reg.gpr 10) (.PostIndex (Reg.gpr 2) 1#64)
def i44 : Instr := .bitfield .W32 .UBFM (Reg.gpr 10) (Reg.gpr 9) 6 11
def i48 : Instr := .ldr .W32 .B8 false (Reg.gpr 10) (.RegOffset (Reg.gpr 13) (Reg.gpr 10) .UXTX 0)
def i4c : Instr := .str .B8 (Reg.gpr 10) (.PostIndex (Reg.gpr 2) 1#64)
def i50 : Instr := .logicalImm .W32 .AND (Reg.gpr 10) (Reg.gpr 9) 0x0000003f0000003f#64
def i54 : Instr := .ldr .W32 .B8 false (Reg.gpr 10) (.RegOffset (Reg.gpr 13) (Reg.gpr 10) .UXTX 0)
def i58 : Instr := .str .B8 (Reg.gpr 10) (.PostIndex (Reg.gpr 2) 1#64)
def i5c : Instr := .b 0xffffffffffffffac#64
def i60 : Instr := .cbz .W64 false (Reg.gpr 1) 0x48#64
def i64 : Instr := .ldr .W32 .B8 false (Reg.gpr 9) (.Offset (Reg.gpr 0) 0#64)
def i68 : Instr := .bitfield .W32 .UBFM (Reg.gpr 9) (Reg.gpr 9) 16 15
def i6c : Instr := .addSubImm .W64 .SUBS .xzr (Reg.gpr 1) 0x002#12 false
def i70 : Instr := .bCond .CC 0x0c#64
def i74 : Instr := .ldr .W32 .B8 false (Reg.gpr 10) (.Offset (Reg.gpr 0) 1#64)
def i78 : Instr := .logicalShift .W32 .ORR (Reg.gpr 9) (Reg.gpr 9) (Reg.gpr 10) .LSL 8
def i7c : Instr := .bitfield .W32 .UBFM (Reg.gpr 10) (Reg.gpr 9) 18 31
def i80 : Instr := .ldr .W32 .B8 false (Reg.gpr 10) (.RegOffset (Reg.gpr 13) (Reg.gpr 10) .UXTX 0)
def i84 : Instr := .str .B8 (Reg.gpr 10) (.PostIndex (Reg.gpr 2) 1#64)
def i88 : Instr := .bitfield .W32 .UBFM (Reg.gpr 10) (Reg.gpr 9) 12 17
def i8c : Instr := .ldr .W32 .B8 false (Reg.gpr 10) (.RegOffset (Reg.gpr 13) (Reg.gpr 10) .UXTX 0)
def i90 : Instr := .str .B8 (Reg.gpr 10) (.PostIndex (Reg.gpr 2) 1#64)
def i94 : Instr := .addSubImm .W64 .SUBS .xzr (Reg.gpr 1) 0x002#12 false
def i98 : Instr := .bCond .CC 0x10#64
def i9c : Instr := .bitfield .W32 .UBFM (Reg.gpr 10) (Reg.gpr 9) 6 11
def ia0 : Instr := .ldr .W32 .B8 false (Reg.gpr 10) (.RegOffset (Reg.gpr 13) (Reg.gpr 10) .UXTX 0)
def ia4 : Instr := .str .B8 (Reg.gpr 10) (.PostIndex (Reg.gpr 2) 1#64)
def ia8 : Instr := .ret (Reg.gpr 30)

def instrTable : List Instr :=
  [i00, i04, i08, i0c, i10, i14, i18, i1c, i20, i24, i28, i2c, i30, i34, i38, i3c,
   i40, i44, i48, i4c, i50, i54, i58, i5c, i60, i64, i68, i6c, i70, i74, i78, i7c,
   i80, i84, i88, i8c, i90, i94, i98, i9c, ia0, ia4, ia8]

theorem decode_all_words : relocWords.map Arm64.decode = instrTable.map some := by
  decide +kernel

theorem word_bytes_le_eq : ∀ idx : Fin 43,
    let w := relocWords[idx.val]'(by rw [relocWords_length]; exact idx.isLt)
    let b0 := imageCodeBytes[4 * idx.val]'(by rw [imageCodeBytes_length, show textSize = 236 from rfl]; omega)
    let b1 := imageCodeBytes[4 * idx.val + 1]'(by rw [imageCodeBytes_length, show textSize = 236 from rfl]; omega)
    let b2 := imageCodeBytes[4 * idx.val + 2]'(by rw [imageCodeBytes_length, show textSize = 236 from rfl]; omega)
    let b3 := imageCodeBytes[4 * idx.val + 3]'(by rw [imageCodeBytes_length, show textSize = 236 from rfl]; omega)
    b3 ++ b2 ++ b1 ++ b0 = w := by
  decide +kernel

theorem decode_at_idx (idx : Nat) (h : idx < 43) :
    Arm64.decode (relocWords[idx]'(by rw [relocWords_length]; exact h)) =
      some (instrTable[idx]'(by show idx < 43; exact h)) := by
  have h1 := congrArg (fun xs => xs[idx]?) decode_all_words
  simp only [List.getElem?_map] at h1
  have hl1 : idx < relocWords.length := by rw [relocWords_length]; exact h
  have hl2 : idx < instrTable.length := h
  simp only [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, Option.map_some] at h1
  exact Option.some.inj h1

private theorem alpha_byte_fin : ∀ k : Fin 64,
    imageCodeBytes[rodataOff + k.val]'(by rw [imageCodeBytes_length, show textSize = 236 from rfl, show rodataOff = 172 from rfl]; omega) =
      (alphabet[k.val]'(by rw [alphabet_size]; exact k.isLt)).toBitVec := by
  decide +kernel

theorem alpha_byte_at (k : Nat) (hk : k < 64) :
    imageCodeBytes[rodataOff + k]'(by rw [imageCodeBytes_length, show textSize = 236 from rfl, show rodataOff = 172 from rfl]; omega) =
      (alphabet[k]'(by rw [alphabet_size]; exact hk)).toBitVec :=
  alpha_byte_fin ⟨k, hk⟩

end Lantern.Proofs.ARM64.lantern_base64url
