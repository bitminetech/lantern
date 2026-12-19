import LanternReference.GetIndexForNewBuilder
import LanternReference.GetIndexedPayloadAttestation
import LanternModels.X86_64.lantern_get_indexed_payload_attestationImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def unlinked : Preset → ByteArray
  | .mainnet => lantern_get_indexed_payload_attestation.bytes0
  | .minimal => lantern_get_indexed_payload_attestation.bytes1


def imageBytes (pr : Preset) : ByteArray :=
  ⟨((((unlinked pr).data.setIfInBounds 249 0x83).setIfInBounds 250 0xcf).setIfInBounds 251 0xff).setIfInBounds 252 0xff⟩

theorem relocations : lantern_get_indexed_payload_attestation.relocations0 =
    [⟨249,"lantern_sort_u64","rel32"⟩] ∧ lantern_get_indexed_payload_attestation.relocations1 =
    lantern_get_indexed_payload_attestation.relocations0 := by decide

abbrev i0 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rcx}),3⟩
abbrev i3 (pr : Preset) : Instr := ⟨.bin .cmp .q (.reg .r8) (.imm (if pr = .mainnet then 4264 else 296)),7⟩
abbrev i10 : Instr := ⟨.jcc .b (237),6⟩
abbrev i16 (pr : Preset) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := (if pr = .mainnet then 96 else 40)}),4⟩
abbrev i20 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i24 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdx, disp := 112}),4⟩
abbrev i28 : Instr := ⟨.mov .q (.reg .rax) (.reg .r8),3⟩
abbrev i31 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (if pr = .mainnet then 5 else 3)),4⟩
abbrev i35 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 (if pr = .mainnet then 5 else 3)),4⟩
abbrev i39 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r10),3⟩
abbrev i42 : Instr := ⟨.jcc .b (211),6⟩
abbrev i48 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩
abbrev i52 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r9),3⟩
abbrev i55 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 3),4⟩
abbrev i59 : Instr := ⟨.jcc .ae (194),6⟩
abbrev i65 (pr : Preset) : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 (if pr = .mainnet then 5 else 3)),4⟩
abbrev i69 (pr : Preset) : Instr := ⟨.bin .and .q (.reg .r8) (.imm (if pr = .mainnet then 31 else 7)),4⟩
abbrev i73 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r8),3⟩
abbrev i76 (pr : Preset) : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 (if pr = .mainnet then 12 else 7)),4⟩
abbrev i80 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi),3⟩
abbrev i83 (pr : Preset) : Instr := ⟨.bin .add .q (.reg .rax) (.imm (if pr = .mainnet then 2742080 else 11592)),6⟩
abbrev i89 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rax),3⟩
abbrev i92 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rcx),3⟩
abbrev i95 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 168),7⟩
abbrev i102 (pr : Preset) : Instr := ⟨.mov .d (.reg .r10) (.imm (if pr = .mainnet then 8 else 1)),6⟩
abbrev i108 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}),3⟩
abbrev i111 (pr : Preset) : Instr := ⟨.mov .d (.reg .r9) (.imm (if pr = .mainnet then 64 else 16)),6⟩
abbrev i117 : Instr := ⟨.mov .q (.reg .r11) (.reg .r8),3⟩
abbrev i120 : Instr := ⟨.bin .and .q (.reg .r11) (.imm 1),4⟩
abbrev i124 : Instr := ⟨.bin .test .q (.reg .r11) (.reg .r11),3⟩
abbrev i127 : Instr := ⟨.jcc .e (10),2⟩
abbrev i129 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rdi}),3⟩
abbrev i132 : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .r11),3⟩
abbrev i135 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 8),4⟩
abbrev i139 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 8),4⟩
abbrev i143 : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 1),3⟩
abbrev i146 : Instr := ⟨.bin .sub .q (.reg .r9) (.imm 1),4⟩
abbrev i150 : Instr := ⟨.jcc .ne (-35),2⟩
abbrev i152 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 8),4⟩
abbrev i156 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i160 : Instr := ⟨.jcc .ne (-54),2⟩
abbrev i162 : Instr := ⟨.mov .d (.reg .rax) (.imm 168),5⟩
abbrev i167 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 8}) (.reg .rax),4⟩
abbrev i171 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rcx),3⟩
abbrev i174 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 168),7⟩
abbrev i181 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i184 : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 3),4⟩
abbrev i188 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 16}) (.reg .rdx),4⟩
abbrev i192 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rcx),3⟩
abbrev i195 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 24),4⟩
abbrev i199 : Instr := ⟨.mov .d (.reg .r10) (.imm 6),6⟩
abbrev i205 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}),3⟩
abbrev i208 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i212 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rsi, disp := 16}),4⟩
abbrev i216 : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8),3⟩
abbrev i219 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.reg .r9),4⟩
abbrev i223 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.reg .r11),4⟩
abbrev i227 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 24),4⟩
abbrev i231 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 24),4⟩
abbrev i235 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i239 : Instr := ⟨.jcc .ne (-36),2⟩
abbrev i241 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rcx),3⟩
abbrev i244 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 16),4⟩
abbrev i248 : Instr := ⟨.jmp (.rel (-12413)),5⟩
abbrev i253 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i258 : Instr := ⟨.ret,1⟩
abbrev i259 : Instr := ⟨.mov .d (.reg .rax) (.imm 71),5⟩
abbrev i264 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0,([0x4c, 0x8b, 0x1] : List UInt8)),
   (3,i3 pr,([73, 129, 248, (if pr = .mainnet then 168 else 40), (if pr = .mainnet then 16 else 1), 0, 0] : List UInt8)),
   (10,i10,([0xf, 0x82, 0xed, 0x0, 0x0, 0x0] : List UInt8)),
   (16,i16 pr,([76, 139, 70, (if pr = .mainnet then 96 else 40)] : List UInt8)),
   (20,i20,([0x4c, 0x8b, 0x4f, 0x30] : List UInt8)),
   (24,i24,([0x4c, 0x8b, 0x52, 0x70] : List UInt8)),
   (28,i28,([0x4c, 0x89, 0xc0] : List UInt8)),
   (31,i31 pr,([72, 193, 232, (if pr = .mainnet then 5 else 3)] : List UInt8)),
   (35,i35 pr,([73, 193, 233, (if pr = .mainnet then 5 else 3)] : List UInt8)),
   (39,i39,([0x4c, 0x39, 0xd0] : List UInt8)),
   (42,i42,([0xf, 0x82, 0xd3, 0x0, 0x0, 0x0] : List UInt8)),
   (48,i48,([0x48, 0x83, 0xc0, 0x1] : List UInt8)),
   (52,i52,([0x4c, 0x29, 0xc8] : List UInt8)),
   (55,i55,([0x48, 0x83, 0xf8, 0x3] : List UInt8)),
   (59,i59,([0xf, 0x83, 0xc2, 0x0, 0x0, 0x0] : List UInt8)),
   (65,i65 pr,([72, 193, 224, (if pr = .mainnet then 5 else 3)] : List UInt8)),
   (69,i69 pr,([73, 131, 224, (if pr = .mainnet then 31 else 7)] : List UInt8)),
   (73,i73,([0x4c, 0x1, 0xc0] : List UInt8)),
   (76,i76 pr,([72, 193, 224, (if pr = .mainnet then 12 else 7)] : List UInt8)),
   (80,i80,([0x48, 0x1, 0xf8] : List UInt8)),
   (83,i83 pr,([72, 5, (if pr = .mainnet then 64 else 72), (if pr = .mainnet then 215 else 45), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (89,i89,([0x48, 0x89, 0xc7] : List UInt8)),
   (92,i92,([0x48, 0x89, 0xca] : List UInt8)),
   (95,i95,([0x48, 0x81, 0xc2, 0xa8, 0x0, 0x0, 0x0] : List UInt8)),
   (102,i102 pr,([65, 186, (if pr = .mainnet then 8 else 1), 0, 0, 0] : List UInt8)),
   (108,i108,([0x4c, 0x8b, 0x6] : List UInt8)),
   (111,i111 pr,([65, 185, (if pr = .mainnet then 64 else 16), 0, 0, 0] : List UInt8)),
   (117,i117,([0x4d, 0x89, 0xc3] : List UInt8)),
   (120,i120,([0x49, 0x83, 0xe3, 0x1] : List UInt8)),
   (124,i124,([0x4d, 0x85, 0xdb] : List UInt8)),
   (127,i127,([0x74, 0xa] : List UInt8)),
   (129,i129,([0x4c, 0x8b, 0x1f] : List UInt8)),
   (132,i132,([0x4c, 0x89, 0x1a] : List UInt8)),
   (135,i135,([0x48, 0x83, 0xc2, 0x8] : List UInt8)),
   (139,i139,([0x48, 0x83, 0xc7, 0x8] : List UInt8)),
   (143,i143,([0x49, 0xd1, 0xe8] : List UInt8)),
   (146,i146,([0x49, 0x83, 0xe9, 0x1] : List UInt8)),
   (150,i150,([0x75, 0xdd] : List UInt8)),
   (152,i152,([0x48, 0x83, 0xc6, 0x8] : List UInt8)),
   (156,i156,([0x49, 0x83, 0xea, 0x1] : List UInt8)),
   (160,i160,([0x75, 0xca] : List UInt8)),
   (162,i162,([0xb8, 0xa8, 0x0, 0x0, 0x0] : List UInt8)),
   (167,i167,([0x48, 0x89, 0x41, 0x8] : List UInt8)),
   (171,i171,([0x48, 0x89, 0xcf] : List UInt8)),
   (174,i174,([0x48, 0x81, 0xc7, 0xa8, 0x0, 0x0, 0x0] : List UInt8)),
   (181,i181,([0x48, 0x29, 0xfa] : List UInt8)),
   (184,i184,([0x48, 0xc1, 0xea, 0x3] : List UInt8)),
   (188,i188,([0x48, 0x89, 0x51, 0x10] : List UInt8)),
   (192,i192,([0x48, 0x89, 0xca] : List UInt8)),
   (195,i195,([0x48, 0x83, 0xc2, 0x18] : List UInt8)),
   (199,i199,([0x41, 0xba, 0x6, 0x0, 0x0, 0x0] : List UInt8)),
   (205,i205,([0x4c, 0x8b, 0x6] : List UInt8)),
   (208,i208,([0x4c, 0x8b, 0x4e, 0x8] : List UInt8)),
   (212,i212,([0x4c, 0x8b, 0x5e, 0x10] : List UInt8)),
   (216,i216,([0x4c, 0x89, 0x2] : List UInt8)),
   (219,i219,([0x4c, 0x89, 0x4a, 0x8] : List UInt8)),
   (223,i223,([0x4c, 0x89, 0x5a, 0x10] : List UInt8)),
   (227,i227,([0x48, 0x83, 0xc6, 0x18] : List UInt8)),
   (231,i231,([0x48, 0x83, 0xc2, 0x18] : List UInt8)),
   (235,i235,([0x49, 0x83, 0xea, 0x1] : List UInt8)),
   (239,i239,([0x75, 0xdc] : List UInt8)),
   (241,i241,([0x48, 0x89, 0xce] : List UInt8)),
   (244,i244,([0x48, 0x83, 0xc6, 0x10] : List UInt8)),
   (248,i248,([0xe9, 0x83, 0xcf, 0xff, 0xff] : List UInt8)),
   (253,i253,([0xb8, 0x1, 0x0, 0x0, 0x0] : List UInt8)),
   (258,i258,([0xc3] : List UInt8)),
   (259,i259,([0xb8, 0x47, 0x0, 0x0, 0x0] : List UInt8)),
   (264,i264,([0xc3] : List UInt8))]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 265 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
