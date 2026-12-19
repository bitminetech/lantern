import LanternReference.GetIndexForNewBuilder
import LanternReference.ProcessPendingConsolidations
import LanternModels.X86_64.lantern_process_pending_consolidationsImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Mode → ByteArray
  | .mainnet => lantern_process_pending_consolidations.bytes0
  | .mainnetG => lantern_process_pending_consolidations.bytes1
  | .minimal => lantern_process_pending_consolidations.bytes2
  | .minimalG => lantern_process_pending_consolidations.bytes3

abbrev i0 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i4 (pr : Mode) : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr.preset))),4⟩
abbrev i8 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 1),4⟩
abbrev i12 (pr : Mode) : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := (match pr with | .mainnet => 2736856 | .mainnetG => 2736872 | .minimal => 10456 | .minimalG => 10472)}),7⟩
abbrev i19 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i22 (pr : Mode) : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := (match pr with | .mainnet => 2736864 | .mainnetG => 2736880 | .minimal => 10464 | .minimalG => 10480)}),7⟩
abbrev i29 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
abbrev i32 : Instr := ⟨.jcc .e 120,2⟩
abbrev i34 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rsi}),3⟩
abbrev i37 : Instr := ⟨.mov .q (.reg .rax) (.reg .r11),3⟩
abbrev i40 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 7),4⟩
abbrev i44 (pr : Mode) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := (if pr.preset = .mainnet then 524584 else 4392)}),7⟩
abbrev i51 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi),3⟩
abbrev i54 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r10),3⟩
abbrev i57 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rax, disp := 88}),5⟩
abbrev i62 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i65 : Instr := ⟨.jcc .ne 77,2⟩
abbrev i67 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rax, disp := 120}),4⟩
abbrev i71 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .r10),3⟩
abbrev i74 : Instr := ⟨.jcc .b 78,2⟩
abbrev i76 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i80 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .r9),3⟩
abbrev i83 : Instr := ⟨.jcc .e 59,2⟩
abbrev i85 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rax, disp := 80}),4⟩
abbrev i89 (pr : Mode) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := (if pr.preset = .mainnet then 524600 else 4408)}),7⟩
abbrev i96 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi),3⟩
abbrev i99 : Instr := ⟨.shift .shl .q (.reg .r11) (.imm8 3),4⟩
abbrev i103 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .r10),3⟩
abbrev i106 : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 3),4⟩
abbrev i110 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .r10),3⟩
abbrev i113 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .r11}),3⟩
abbrev i116 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .rax),3⟩
abbrev i119 : Instr := ⟨.jcc .ae 3,2⟩
abbrev i121 : Instr := ⟨.mov .q (.reg .rax) (.reg .r10),3⟩
abbrev i124 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .r9}),3⟩
abbrev i127 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rax),3⟩
abbrev i130 : Instr := ⟨.jcc .b 94,2⟩
abbrev i132 : Instr := ⟨.mov .q (.mem {base := some .r9}) (.reg .r10),3⟩
abbrev i135 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .r11}),3⟩
abbrev i138 : Instr := ⟨.bin .sub .q (.reg .r10) (.reg .rax),3⟩
abbrev i141 : Instr := ⟨.mov .q (.mem {base := some .r11}) (.reg .r10),3⟩
abbrev i144 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 16),4⟩
abbrev i148 : Instr := ⟨.bin .sub .q (.reg .rdx) (.imm 1),4⟩
abbrev i152 : Instr := ⟨.jmp (.rel (-125)),2⟩
abbrev i154 (pr : Mode) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := (match pr with | .mainnet => 2736864 | .mainnetG => 2736880 | .minimal => 10464 | .minimalG => 10480)}),7⟩
abbrev i161 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i164 : Instr := ⟨.jcc .e 50,2⟩
abbrev i166 (pr : Mode) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := (match pr with | .mainnet => 2736864 | .mainnetG => 2736880 | .minimal => 10464 | .minimalG => 10480)}) (.reg .rdx),7⟩
abbrev i173 (pr : Mode) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := (match pr with | .mainnet => 2736856 | .mainnetG => 2736872 | .minimal => 10456 | .minimalG => 10472)}),7⟩
abbrev i180 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax),3⟩
abbrev i183 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
abbrev i186 : Instr := ⟨.jcc .e 28,2⟩
abbrev i188 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i191 : Instr := ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax),3⟩
abbrev i194 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i198 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rax),4⟩
abbrev i202 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 16),4⟩
abbrev i206 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 16),4⟩
abbrev i210 : Instr := ⟨.bin .sub .q (.reg .rdx) (.imm 1),4⟩
abbrev i214 : Instr := ⟨.jmp (.rel (-33)),2⟩
abbrev i216 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.imm 0),7⟩
abbrev i223 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i225 : Instr := ⟨.ret,1⟩
abbrev i226 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.imm 4),7⟩
abbrev i233 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i235 : Instr := ⟨.ret,1⟩

def program (pr : Mode) : List (Nat × Instr × List UInt8) :=
  [(0,i0,([0x4c, 0x8b, 0x47, 0x30] : List UInt8)),
   (4,i4 pr,([73, 193, 232, (if pr.preset = .mainnet then 5 else 3)] : List UInt8)),
   (8,i8,([0x49, 0x83, 0xc0, 0x1] : List UInt8)),
   (12,i12 pr,([72, 139, 183, (match pr with | .mainnet => 216 | .mainnetG => 232 | .minimal => 216 | .minimalG => 232), (if pr.preset = .mainnet then 194 else 40), (if pr.preset = .mainnet then 41 else 0), 0] : List UInt8)),
   (19,i19,([0x48, 0x1, 0xfe] : List UInt8)),
   (22,i22 pr,([72, 139, 151, (match pr with | .mainnet => 224 | .mainnetG => 240 | .minimal => 224 | .minimalG => 240), (if pr.preset = .mainnet then 194 else 40), (if pr.preset = .mainnet then 41 else 0), 0] : List UInt8)),
   (29,i29,([0x48, 0x85, 0xd2] : List UInt8)),
   (32,i32,([0x74, 0x78] : List UInt8)),
   (34,i34,([0x4c, 0x8b, 0x1e] : List UInt8)),
   (37,i37,([0x4c, 0x89, 0xd8] : List UInt8)),
   (40,i40,([0x48, 0xc1, 0xe0, 0x7] : List UInt8)),
   (44,i44 pr,([76, 139, 151, 40, (if pr.preset = .mainnet then 1 else 17), (if pr.preset = .mainnet then 8 else 0), 0] : List UInt8)),
   (51,i51,([0x49, 0x1, 0xfa] : List UInt8)),
   (54,i54,([0x4c, 0x1, 0xd0] : List UInt8)),
   (57,i57,([0x44, 0xf, 0xb6, 0x50, 0x58] : List UInt8)),
   (62,i62,([0x4d, 0x85, 0xd2] : List UInt8)),
   (65,i65,([0x75, 0x4d] : List UInt8)),
   (67,i67,([0x4c, 0x8b, 0x50, 0x78] : List UInt8)),
   (71,i71,([0x4d, 0x39, 0xd0] : List UInt8)),
   (74,i74,([0x72, 0x4e] : List UInt8)),
   (76,i76,([0x4c, 0x8b, 0x4e, 0x8] : List UInt8)),
   (80,i80,([0x4d, 0x39, 0xcb] : List UInt8)),
   (83,i83,([0x74, 0x3b] : List UInt8)),
   (85,i85,([0x48, 0x8b, 0x40, 0x50] : List UInt8)),
   (89,i89 pr,([76, 139, 151, 56, (if pr.preset = .mainnet then 1 else 17), (if pr.preset = .mainnet then 8 else 0), 0] : List UInt8)),
   (96,i96,([0x49, 0x1, 0xfa] : List UInt8)),
   (99,i99,([0x49, 0xc1, 0xe3, 0x3] : List UInt8)),
   (103,i103,([0x4d, 0x1, 0xd3] : List UInt8)),
   (106,i106,([0x49, 0xc1, 0xe1, 0x3] : List UInt8)),
   (110,i110,([0x4d, 0x1, 0xd1] : List UInt8)),
   (113,i113,([0x4d, 0x8b, 0x13] : List UInt8)),
   (116,i116,([0x49, 0x39, 0xc2] : List UInt8)),
   (119,i119,([0x73, 0x3] : List UInt8)),
   (121,i121,([0x4c, 0x89, 0xd0] : List UInt8)),
   (124,i124,([0x4d, 0x8b, 0x11] : List UInt8)),
   (127,i127,([0x49, 0x1, 0xc2] : List UInt8)),
   (130,i130,([0x72, 0x5e] : List UInt8)),
   (132,i132,([0x4d, 0x89, 0x11] : List UInt8)),
   (135,i135,([0x4d, 0x8b, 0x13] : List UInt8)),
   (138,i138,([0x49, 0x29, 0xc2] : List UInt8)),
   (141,i141,([0x4d, 0x89, 0x13] : List UInt8)),
   (144,i144,([0x48, 0x83, 0xc6, 0x10] : List UInt8)),
   (148,i148,([0x48, 0x83, 0xea, 0x1] : List UInt8)),
   (152,i152,([0xeb, 0x83] : List UInt8)),
   (154,i154 pr,([72, 139, 135, (match pr with | .mainnet => 224 | .mainnetG => 240 | .minimal => 224 | .minimalG => 240), (if pr.preset = .mainnet then 194 else 40), (if pr.preset = .mainnet then 41 else 0), 0] : List UInt8)),
   (161,i161,([0x48, 0x39, 0xc2] : List UInt8)),
   (164,i164,([0x74, 0x32] : List UInt8)),
   (166,i166 pr,([72, 137, 151, (match pr with | .mainnet => 224 | .mainnetG => 240 | .minimal => 224 | .minimalG => 240), (if pr.preset = .mainnet then 194 else 40), (if pr.preset = .mainnet then 41 else 0), 0] : List UInt8)),
   (173,i173 pr,([72, 139, 135, (match pr with | .mainnet => 216 | .mainnetG => 232 | .minimal => 216 | .minimalG => 232), (if pr.preset = .mainnet then 194 else 40), (if pr.preset = .mainnet then 41 else 0), 0] : List UInt8)),
   (180,i180,([0x48, 0x1, 0xc7] : List UInt8)),
   (183,i183,([0x48, 0x85, 0xd2] : List UInt8)),
   (186,i186,([0x74, 0x1c] : List UInt8)),
   (188,i188,([0x48, 0x8b, 0x6] : List UInt8)),
   (191,i191,([0x48, 0x89, 0x7] : List UInt8)),
   (194,i194,([0x48, 0x8b, 0x46, 0x8] : List UInt8)),
   (198,i198,([0x48, 0x89, 0x47, 0x8] : List UInt8)),
   (202,i202,([0x48, 0x83, 0xc6, 0x10] : List UInt8)),
   (206,i206,([0x48, 0x83, 0xc7, 0x10] : List UInt8)),
   (210,i210,([0x48, 0x83, 0xea, 0x1] : List UInt8)),
   (214,i214,([0xeb, 0xdf] : List UInt8)),
   (216,i216,([0x48, 0xc7, 0x1, 0x0, 0x0, 0x0, 0x0] : List UInt8)),
   (223,i223,([0x31, 0xc0] : List UInt8)),
   (225,i225,([0xc3] : List UInt8)),
   (226,i226,([0x48, 0xc7, 0x1, 0x4, 0x0, 0x0, 0x0] : List UInt8)),
   (233,i233,([0x31, 0xc0] : List UInt8)),
   (235,i235,([0xc3] : List UInt8))]

theorem encodingMatches (pr : Mode) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Mode) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Mode) : (imageBytes pr).size = 236 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.ProcessPendingConsolidations
