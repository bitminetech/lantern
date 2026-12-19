import LanternReference.GetIndexForNewBuilder
import LanternReference.ProcessBuilderExitRequest
import LanternModels.X86_64.lantern_process_builder_exit_requestImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_process_builder_exit_request.bytes0
  | .minimal => lantern_process_builder_exit_request.bytes1

abbrev i0 (pr : Preset) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2737400 else 10616)}),7⟩
abbrev i7 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi),3⟩
abbrev i10 (pr : Preset) : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2737408 else 10624)}),7⟩
abbrev i17 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10),3⟩
abbrev i20 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
abbrev i23 : Instr := ⟨.jcc .e (200),6⟩
abbrev i29 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11),3⟩
abbrev i32 : Instr := ⟨.mov .d (.reg .rax) (.mem {base := some .r9, index := some .r11}),4⟩
abbrev i36 : Instr := ⟨.bin .cmp .d (.reg .rax) (.mem {base := some .rsi, index := some .r11, disp := 20}),5⟩
abbrev i41 : Instr := ⟨.jcc .ne (12),2⟩
abbrev i43 : Instr := ⟨.bin .add .q (.reg .r11) (.imm 4),4⟩
abbrev i47 : Instr := ⟨.bin .cmp .q (.reg .r11) (.imm 48),4⟩
abbrev i51 : Instr := ⟨.jcc .ne (-21),2⟩
abbrev i53 : Instr := ⟨.jmp (.rel (14)),2⟩
abbrev i55 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 96),4⟩
abbrev i59 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 1),4⟩
abbrev i63 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1),4⟩
abbrev i67 : Instr := ⟨.jmp (.rel (-49)),2⟩
abbrev i69 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 80}),4⟩
abbrev i73 (pr : Preset) : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2687424 else 7104)}),7⟩
abbrev i80 : Instr := ⟨.jcc .ae (143),6⟩
abbrev i86 : Instr := ⟨.bin .cmp .q (.mem {base := some .r9, disp := 88}) (.imm 18446744073709551615),5⟩
abbrev i91 : Instr := ⟨.jcc .ne (132),6⟩
abbrev i97 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11),3⟩
abbrev i100 : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .r9, index := some .r11, disp := 49}),6⟩
abbrev i106 : Instr := ⟨.bin .cmp .b (.reg .rax) (.mem {base := some .rsi, index := some .r11}),4⟩
abbrev i110 : Instr := ⟨.jcc .ne (117),2⟩
abbrev i112 : Instr := ⟨.bin .add .q (.reg .r11) (.imm 1),4⟩
abbrev i116 : Instr := ⟨.bin .cmp .q (.reg .r11) (.imm 20),4⟩
abbrev i120 : Instr := ⟨.jcc .ne (-22),2⟩
abbrev i122 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11),3⟩
abbrev i125 (pr : Preset) : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2742032 else 11544)}),7⟩
abbrev i132 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i135 (pr : Preset) : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2742040 else 11552)}),7⟩
abbrev i142 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
abbrev i145 : Instr := ⟨.jcc .e (22),2⟩
abbrev i147 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem {base := some .rsi, disp := 32}),4⟩
abbrev i151 : Instr := ⟨.jcc .ne (6),2⟩
abbrev i153 : Instr := ⟨.bin .add .q (.reg .r11) (.mem {base := some .rsi, disp := 24}),4⟩
abbrev i157 : Instr := ⟨.jcc .b (76),2⟩
abbrev i159 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 40),4⟩
abbrev i163 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1),4⟩
abbrev i167 : Instr := ⟨.jmp (.rel (-27)),2⟩
abbrev i169 (pr : Preset) : Instr := ⟨.lea .q .rsi {base := some .rdi, disp := (if pr = .mainnet then 2738448 else 10648)},7⟩
abbrev i176 (pr : Preset) : Instr := ⟨.mov .d (.reg .rcx) (.imm (if pr = .mainnet then 64 else 16)),5⟩
abbrev i181 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem {base := some .rsi, disp := 40}),4⟩
abbrev i185 : Instr := ⟨.jcc .ne (6),2⟩
abbrev i187 : Instr := ⟨.bin .add .q (.reg .r11) (.mem {base := some .rsi, disp := 32}),4⟩
abbrev i191 : Instr := ⟨.jcc .b (42),2⟩
abbrev i193 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 56),4⟩
abbrev i197 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1),4⟩
abbrev i201 : Instr := ⟨.jcc .ne (-22),2⟩
abbrev i203 : Instr := ⟨.bin .test .q (.reg .r11) (.reg .r11),3⟩
abbrev i206 : Instr := ⟨.jcc .ne (21),2⟩
abbrev i208 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i212 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr))),4⟩
abbrev i216 : Instr := ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdx, disp := 1312}),7⟩
abbrev i223 : Instr := ⟨.jcc .b (10),2⟩
abbrev i225 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 88}) (.reg .rax),4⟩
abbrev i229 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i231 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
abbrev i234 : Instr := ⟨.ret,1⟩
abbrev i235 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩
abbrev i240 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
abbrev i243 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i245 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0 pr,([76, 139, 143, (if pr = .mainnet then 248 else 120), (if pr = .mainnet then 196 else 41), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (7,i7,([0x49, 0x1, 0xf9] : List UInt8)),
   (10,i10 pr,([72, 139, 143, (if pr = .mainnet then 0 else 128), (if pr = .mainnet then 197 else 41), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (17,i17,([0x45, 0x31, 0xd2] : List UInt8)),
   (20,i20,([0x48, 0x85, 0xc9] : List UInt8)),
   (23,i23,([0xf, 0x84, 0xc8, 0x0, 0x0, 0x0] : List UInt8)),
   (29,i29,([0x45, 0x31, 0xdb] : List UInt8)),
   (32,i32,([0x43, 0x8b, 0x4, 0x19] : List UInt8)),
   (36,i36,([0x42, 0x3b, 0x44, 0x1e, 0x14] : List UInt8)),
   (41,i41,([0x75, 0xc] : List UInt8)),
   (43,i43,([0x49, 0x83, 0xc3, 0x4] : List UInt8)),
   (47,i47,([0x49, 0x83, 0xfb, 0x30] : List UInt8)),
   (51,i51,([0x75, 0xeb] : List UInt8)),
   (53,i53,([0xeb, 0xe] : List UInt8)),
   (55,i55,([0x49, 0x83, 0xc1, 0x60] : List UInt8)),
   (59,i59,([0x49, 0x83, 0xc2, 0x1] : List UInt8)),
   (63,i63,([0x48, 0x83, 0xe9, 0x1] : List UInt8)),
   (67,i67,([0xeb, 0xcf] : List UInt8)),
   (69,i69,([0x49, 0x8b, 0x41, 0x50] : List UInt8)),
   (73,i73 pr,([72, 59, 135, 192, (if pr = .mainnet then 1 else 27), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (80,i80,([0xf, 0x83, 0x8f, 0x0, 0x0, 0x0] : List UInt8)),
   (86,i86,([0x49, 0x83, 0x79, 0x58, 0xff] : List UInt8)),
   (91,i91,([0xf, 0x85, 0x84, 0x0, 0x0, 0x0] : List UInt8)),
   (97,i97,([0x45, 0x31, 0xdb] : List UInt8)),
   (100,i100,([0x43, 0xf, 0xb6, 0x44, 0x19, 0x31] : List UInt8)),
   (106,i106,([0x42, 0x3a, 0x4, 0x1e] : List UInt8)),
   (110,i110,([0x75, 0x75] : List UInt8)),
   (112,i112,([0x49, 0x83, 0xc3, 0x1] : List UInt8)),
   (116,i116,([0x49, 0x83, 0xfb, 0x14] : List UInt8)),
   (120,i120,([0x75, 0xea] : List UInt8)),
   (122,i122,([0x45, 0x31, 0xdb] : List UInt8)),
   (125,i125 pr,([72, 139, 183, (if pr = .mainnet then 16 else 24), (if pr = .mainnet then 215 else 45), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (132,i132,([0x48, 0x1, 0xfe] : List UInt8)),
   (135,i135 pr,([72, 139, 143, (if pr = .mainnet then 24 else 32), (if pr = .mainnet then 215 else 45), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (142,i142,([0x48, 0x85, 0xc9] : List UInt8)),
   (145,i145,([0x74, 0x16] : List UInt8)),
   (147,i147,([0x4c, 0x3b, 0x56, 0x20] : List UInt8)),
   (151,i151,([0x75, 0x6] : List UInt8)),
   (153,i153,([0x4c, 0x3, 0x5e, 0x18] : List UInt8)),
   (157,i157,([0x72, 0x4c] : List UInt8)),
   (159,i159,([0x48, 0x83, 0xc6, 0x28] : List UInt8)),
   (163,i163,([0x48, 0x83, 0xe9, 0x1] : List UInt8)),
   (167,i167,([0xeb, 0xe5] : List UInt8)),
   (169,i169 pr,([72, 141, 183, (if pr = .mainnet then 16 else 152), (if pr = .mainnet then 201 else 41), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (176,i176 pr,([185, (if pr = .mainnet then 64 else 16), 0, 0, 0] : List UInt8)),
   (181,i181,([0x4c, 0x3b, 0x56, 0x28] : List UInt8)),
   (185,i185,([0x75, 0x6] : List UInt8)),
   (187,i187,([0x4c, 0x3, 0x5e, 0x20] : List UInt8)),
   (191,i191,([0x72, 0x2a] : List UInt8)),
   (193,i193,([0x48, 0x83, 0xc6, 0x38] : List UInt8)),
   (197,i197,([0x48, 0x83, 0xe9, 0x1] : List UInt8)),
   (201,i201,([0x75, 0xea] : List UInt8)),
   (203,i203,([0x4d, 0x85, 0xdb] : List UInt8)),
   (206,i206,([0x75, 0x15] : List UInt8)),
   (208,i208,([0x48, 0x8b, 0x47, 0x30] : List UInt8)),
   (212,i212 pr,([72, 193, 232, (if pr = .mainnet then 5 else 3)] : List UInt8)),
   (216,i216,([0x48, 0x3, 0x82, 0x20, 0x5, 0x0, 0x0] : List UInt8)),
   (223,i223,([0x72, 0xa] : List UInt8)),
   (225,i225,([0x49, 0x89, 0x41, 0x58] : List UInt8)),
   (229,i229,([0x31, 0xc0] : List UInt8)),
   (231,i231,([0x49, 0x89, 0x0] : List UInt8)),
   (234,i234,([0xc3] : List UInt8)),
   (235,i235,([0xb8, 0x4, 0x0, 0x0, 0x0] : List UInt8)),
   (240,i240,([0x49, 0x89, 0x0] : List UInt8)),
   (243,i243,([0x31, 0xc0] : List UInt8)),
   (245,i245,([0xc3] : List UInt8))]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 246 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
