import LanternReference.GetIndexForNewBuilder
import LanternReference.StoreCopy
import LanternModels.X86_64.lantern_store_copyImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def unlinked : Preset → ByteArray
  | .mainnet => lantern_store_copy.bytes0
  | .minimal => lantern_store_copy.bytes1


def imageBytes (pr : Preset) : ByteArray :=
  unlinked pr

theorem relocations : lantern_store_copy.relocations0 =
    [] ∧ lantern_store_copy.relocations1 =
    lantern_store_copy.relocations0 := by decide

abbrev i0 : Instr := ⟨.mov .q (.reg .r8) (.reg .rdx),3⟩
abbrev i3 : Instr := ⟨.mov .q (.reg .r9) (.reg .rdi),3⟩
abbrev i6 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i9 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i13 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r9, disp := 272}),7⟩
abbrev i20 : Instr := ⟨.jcc .b (224),6⟩
abbrev i26 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem {base := some .r9, disp := 288}),7⟩
abbrev i33 : Instr := ⟨.jcc .b (211),6⟩
abbrev i39 (pr : Preset) : Instr := ⟨.mov .d (.reg .rcx) (.imm (if pr = .mainnet then 576 else 328)),5⟩
abbrev i44 : Instr := ⟨.muldiv .mul .q (.reg .rcx),3⟩
abbrev i47 : Instr := ⟨.jcc .b (197),6⟩
abbrev i53 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 2224),6⟩
abbrev i59 : Instr := ⟨.jcc .b (185),6⟩
abbrev i65 : Instr := ⟨.mov .q (.reg .r11) (.reg .rax),3⟩
abbrev i68 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r8}),3⟩
abbrev i71 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .rax),3⟩
abbrev i74 : Instr := ⟨.jcc .b (170),6⟩
abbrev i80 : Instr := ⟨.bin .sub .q (.reg .rcx) (.reg .rax),3⟩
abbrev i83 : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 5),4⟩
abbrev i87 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r10),3⟩
abbrev i90 : Instr := ⟨.jcc .b (154),6⟩
abbrev i96 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r9),3⟩
abbrev i99 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 8),4⟩
abbrev i103 : Instr := ⟨.mov .q (.reg .rdi) (.reg .r8),3⟩
abbrev i106 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 8),4⟩
abbrev i110 : Instr := ⟨.mov .d (.reg .rcx) (.imm 2216),5⟩
abbrev i115 : Instr := ⟨.repstrop .rep .movs .b,2⟩
abbrev i117 : Instr := ⟨.mov .d (.reg .rax) (.imm 2224),5⟩
abbrev i122 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 264}) (.reg .rax),7⟩
abbrev i129 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 280}) (.reg .r11),7⟩
abbrev i136 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 288}) (.reg .r10),7⟩
abbrev i143 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .r9, disp := 264}),7⟩
abbrev i150 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .r9),3⟩
abbrev i153 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 272}),7⟩
abbrev i160 (pr : Preset) : Instr := ⟨.mov .d (.reg .rcx) (.imm (if pr = .mainnet then 576 else 328)),5⟩
abbrev i165 : Instr := ⟨.muldiv .mul .q (.reg .rcx),3⟩
abbrev i168 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax),3⟩
abbrev i171 : Instr := ⟨.repstrop .rep .movs .b,2⟩
abbrev i173 : Instr := ⟨.mov .q (.reg .rdi) (.reg .r8),3⟩
abbrev i176 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r11),3⟩
abbrev i179 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .r9, disp := 280}),7⟩
abbrev i186 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .r9),3⟩
abbrev i189 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r9, disp := 288}),7⟩
abbrev i196 : Instr := ⟨.bin .sub .q (.reg .r10) (.reg .rcx),3⟩
abbrev i199 : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 5),4⟩
abbrev i203 : Instr := ⟨.repstrop .rep .movs .b,2⟩
abbrev i205 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i208 : Instr := ⟨.jcc .e (37),2⟩
abbrev i210 : Instr := ⟨.mov .d (.reg .rax) (.imm 0),5⟩
abbrev i215 : Instr := ⟨.mov .q (.reg .rcx) (.imm 18446744073709551615),7⟩
abbrev i222 : Instr := ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax),3⟩
abbrev i225 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rcx),4⟩
abbrev i229 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rax),4⟩
abbrev i233 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax),4⟩
abbrev i237 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 32),4⟩
abbrev i241 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i245 : Instr := ⟨.jcc .ne (-25),2⟩
abbrev i247 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i249 : Instr := ⟨.ret,1⟩
abbrev i250 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i255 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0,([0x49, 0x89, 0xd0] : List UInt8)),
   (3,i3,([0x49, 0x89, 0xf9] : List UInt8)),
   (6,i6,([0x48, 0x8b, 0x6] : List UInt8)),
   (9,i9,([0x4c, 0x8b, 0x56, 0x8] : List UInt8)),
   (13,i13,([0x49, 0x3b, 0x81, 0x10, 0x1, 0x0, 0x0] : List UInt8)),
   (20,i20,([0xf, 0x82, 0xe0, 0x0, 0x0, 0x0] : List UInt8)),
   (26,i26,([0x4d, 0x3b, 0x91, 0x20, 0x1, 0x0, 0x0] : List UInt8)),
   (33,i33,([0xf, 0x82, 0xd3, 0x0, 0x0, 0x0] : List UInt8)),
   (39,i39 pr,([185, (if pr = .mainnet then 64 else 72), (if pr = .mainnet then 2 else 1), 0, 0] : List UInt8)),
   (44,i44,([0x48, 0xf7, 0xe1] : List UInt8)),
   (47,i47,([0xf, 0x82, 0xc5, 0x0, 0x0, 0x0] : List UInt8)),
   (53,i53,([0x48, 0x5, 0xb0, 0x8, 0x0, 0x0] : List UInt8)),
   (59,i59,([0xf, 0x82, 0xb9, 0x0, 0x0, 0x0] : List UInt8)),
   (65,i65,([0x49, 0x89, 0xc3] : List UInt8)),
   (68,i68,([0x49, 0x8b, 0x8] : List UInt8)),
   (71,i71,([0x48, 0x39, 0xc1] : List UInt8)),
   (74,i74,([0xf, 0x82, 0xaa, 0x0, 0x0, 0x0] : List UInt8)),
   (80,i80,([0x48, 0x29, 0xc1] : List UInt8)),
   (83,i83,([0x48, 0xc1, 0xe9, 0x5] : List UInt8)),
   (87,i87,([0x4c, 0x39, 0xd1] : List UInt8)),
   (90,i90,([0xf, 0x82, 0x9a, 0x0, 0x0, 0x0] : List UInt8)),
   (96,i96,([0x4c, 0x89, 0xce] : List UInt8)),
   (99,i99,([0x48, 0x83, 0xc6, 0x8] : List UInt8)),
   (103,i103,([0x4c, 0x89, 0xc7] : List UInt8)),
   (106,i106,([0x48, 0x83, 0xc7, 0x8] : List UInt8)),
   (110,i110,([0xb9, 0xa8, 0x8, 0x0, 0x0] : List UInt8)),
   (115,i115,([0xf3, 0xa4] : List UInt8)),
   (117,i117,([0xb8, 0xb0, 0x8, 0x0, 0x0] : List UInt8)),
   (122,i122,([0x49, 0x89, 0x80, 0x8, 0x1, 0x0, 0x0] : List UInt8)),
   (129,i129,([0x4d, 0x89, 0x98, 0x18, 0x1, 0x0, 0x0] : List UInt8)),
   (136,i136,([0x4d, 0x89, 0x90, 0x20, 0x1, 0x0, 0x0] : List UInt8)),
   (143,i143,([0x49, 0x8b, 0xb1, 0x8, 0x1, 0x0, 0x0] : List UInt8)),
   (150,i150,([0x4c, 0x1, 0xce] : List UInt8)),
   (153,i153,([0x49, 0x8b, 0x81, 0x10, 0x1, 0x0, 0x0] : List UInt8)),
   (160,i160 pr,([185, (if pr = .mainnet then 64 else 72), (if pr = .mainnet then 2 else 1), 0, 0] : List UInt8)),
   (165,i165,([0x48, 0xf7, 0xe1] : List UInt8)),
   (168,i168,([0x48, 0x89, 0xc1] : List UInt8)),
   (171,i171,([0xf3, 0xa4] : List UInt8)),
   (173,i173,([0x4c, 0x89, 0xc7] : List UInt8)),
   (176,i176,([0x4c, 0x1, 0xdf] : List UInt8)),
   (179,i179,([0x49, 0x8b, 0xb1, 0x18, 0x1, 0x0, 0x0] : List UInt8)),
   (186,i186,([0x4c, 0x1, 0xce] : List UInt8)),
   (189,i189,([0x49, 0x8b, 0x89, 0x20, 0x1, 0x0, 0x0] : List UInt8)),
   (196,i196,([0x49, 0x29, 0xca] : List UInt8)),
   (199,i199,([0x48, 0xc1, 0xe1, 0x5] : List UInt8)),
   (203,i203,([0xf3, 0xa4] : List UInt8)),
   (205,i205,([0x4d, 0x85, 0xd2] : List UInt8)),
   (208,i208,([0x74, 0x25] : List UInt8)),
   (210,i210,([0xb8, 0x0, 0x0, 0x0, 0x0] : List UInt8)),
   (215,i215,([0x48, 0xc7, 0xc1, 0xff, 0xff, 0xff, 0xff] : List UInt8)),
   (222,i222,([0x48, 0x89, 0x7] : List UInt8)),
   (225,i225,([0x48, 0x89, 0x4f, 0x8] : List UInt8)),
   (229,i229,([0x48, 0x89, 0x47, 0x10] : List UInt8)),
   (233,i233,([0x48, 0x89, 0x47, 0x18] : List UInt8)),
   (237,i237,([0x48, 0x83, 0xc7, 0x20] : List UInt8)),
   (241,i241,([0x49, 0x83, 0xea, 0x1] : List UInt8)),
   (245,i245,([0x75, 0xe7] : List UInt8)),
   (247,i247,([0x31, 0xc0] : List UInt8)),
   (249,i249,([0xc3] : List UInt8)),
   (250,i250,([0xb8, 0x1, 0x0, 0x0, 0x0] : List UInt8)),
   (255,i255,([0xc3] : List UInt8))]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 256 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.StoreCopy
