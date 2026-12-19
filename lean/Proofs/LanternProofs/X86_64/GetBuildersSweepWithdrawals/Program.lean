import LanternReference.GetBuildersSweepWithdrawals
import LanternModels.X86_64.lantern_get_builders_sweep_withdrawalsImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_get_builders_sweep_withdrawals.bytes0
  | .minimal => lantern_get_builders_sweep_withdrawals.bytes1

abbrev i0 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i3 (pr : Preset) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (if pr = .mainnet then 800 else 224)),6⟩
abbrev i9 : Instr := ⟨.jcc .b 398,6⟩
abbrev i15 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 16}),4⟩
abbrev i19 (pr : Preset) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (if pr = .mainnet then 15 else 3)),4⟩
abbrev i23 : Instr := ⟨.jcc .a 390,6⟩
abbrev i29 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i32 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
abbrev i35 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.imm 0),8⟩
abbrev i43 (pr : Preset) : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 16}) (.imm (if pr = .mainnet then 792 else 216)),8⟩
abbrev i51 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 24}) (.imm 24),8⟩
abbrev i59 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 32}) (.imm 0),8⟩
abbrev i67 (pr : Preset) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2737416 else 10632)}),7⟩
abbrev i74 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 8}),4⟩
abbrev i78 (pr : Preset) : Instr := ⟨.mov .d (.reg .r10) (.imm (if pr = .mainnet then 16384 else 16)),6⟩
abbrev i84 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r10),3⟩
abbrev i87 : Instr := ⟨.jcc .ae 317,6⟩
abbrev i93 (pr : Preset) : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2737408 else 10624)}),7⟩
abbrev i100 : Instr := ⟨.jcc .ae 304,6⟩
abbrev i106 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdx, disp := 16}),4⟩
abbrev i110 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i114 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r10),3⟩
abbrev i117 (pr : Preset) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (if pr = .mainnet then 15 else 3)),4⟩
abbrev i121 : Instr := ⟨.jcc .ae 283,6⟩
abbrev i127 (pr : Preset) : Instr := ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2737408 else 10624)}),7⟩
abbrev i134 : Instr := ⟨.jcc .ae 285,6⟩
abbrev i140 : Instr := ⟨.mov .q (.reg .r11) (.imm 1099511627776),10⟩
abbrev i150 : Instr := ⟨.bin .or .q (.reg .r11) (.reg .r9),3⟩
abbrev i153 : Instr := ⟨.bin .xor .d (.reg .rsi) (.reg .rsi),2⟩
abbrev i155 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rdx),3⟩
abbrev i158 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i161 : Instr := ⟨.jcc .e 32,2⟩
abbrev i163 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 32}),4⟩
abbrev i167 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11),3⟩
abbrev i170 : Instr := ⟨.jcc .ne 13,2⟩
abbrev i172 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 64}),4⟩
abbrev i176 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rax),3⟩
abbrev i179 : Instr := ⟨.jcc .b 246,6⟩
abbrev i185 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 48),4⟩
abbrev i189 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i193 : Instr := ⟨.jmp (.rel (-37)),2⟩
abbrev i195 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i199 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r8),3⟩
abbrev i202 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i205 : Instr := ⟨.jcc .e 32,2⟩
abbrev i207 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 48}),4⟩
abbrev i211 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11),3⟩
abbrev i214 : Instr := ⟨.jcc .ne 13,2⟩
abbrev i216 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 80}),4⟩
abbrev i220 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rax),3⟩
abbrev i223 : Instr := ⟨.jcc .b 202,6⟩
abbrev i229 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 48),4⟩
abbrev i233 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i237 : Instr := ⟨.jmp (.rel (-37)),2⟩
abbrev i239 (pr : Preset) : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2737400 else 10616)}),7⟩
abbrev i246 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i249 : Instr := ⟨.mov .q (.reg .rax) (.reg .r9),3⟩
abbrev i252 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩
abbrev i256 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rax),3⟩
abbrev i259 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rax),3⟩
abbrev i262 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rax),3⟩
abbrev i265 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i269 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr))),4⟩
abbrev i273 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := 88}),4⟩
abbrev i277 : Instr := ⟨.jcc .b 98,2⟩
abbrev i279 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 72}),4⟩
abbrev i283 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .rax),3⟩
abbrev i286 : Instr := ⟨.jcc .ae 89,2⟩
abbrev i288 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rsi),3⟩
abbrev i291 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rax),3⟩
abbrev i294 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i298 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 4),4⟩
abbrev i302 : Instr := ⟨.mov .q (.reg .r10) (.reg .r8),3⟩
abbrev i305 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rax),3⟩
abbrev i308 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rax),3⟩
abbrev i311 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rax),3⟩
abbrev i314 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8}),3⟩
abbrev i317 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 18446744073709551615),4⟩
abbrev i321 : Instr := ⟨.jcc .e 108,2⟩
abbrev i323 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 40}) (.reg .rax),4⟩
abbrev i327 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩
abbrev i331 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
abbrev i334 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 48}) (.reg .r11),4⟩
abbrev i338 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 80}) (.reg .rsi),4⟩
abbrev i342 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 49}),4⟩
abbrev i346 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 56}) (.reg .rax),4⟩
abbrev i350 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 57}),4⟩
abbrev i354 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 64}) (.reg .rax),4⟩
abbrev i358 : Instr := ⟨.mov .d (.reg .rax) (.mem {base := some .rcx, disp := 65}),3⟩
abbrev i361 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 72}) (.reg .rax),4⟩
abbrev i365 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i369 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩
abbrev i373 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 32}) (.reg .rax),4⟩
abbrev i377 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1),4⟩
abbrev i381 (pr : Preset) : Instr := ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2737408 else 10624)}),7⟩
abbrev i388 : Instr := ⟨.jcc .b 3,2⟩
abbrev i390 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9),3⟩
abbrev i393 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 8}),4⟩
abbrev i397 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩
abbrev i401 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.reg .rax),4⟩
abbrev i405 : Instr := ⟨.jmp (.rel (-336)),5⟩
abbrev i410 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i412 : Instr := ⟨.ret,1⟩
abbrev i413 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i418 : Instr := ⟨.ret,1⟩
abbrev i419 : Instr := ⟨.mov .d (.reg .rax) (.imm 13),5⟩
abbrev i424 : Instr := ⟨.ret,1⟩
abbrev i425 : Instr := ⟨.mov .d (.reg .rax) (.imm 31),5⟩
abbrev i430 : Instr := ⟨.ret,1⟩
abbrev i431 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩
abbrev i436 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x8b, 0x1]),
   (3,i3 pr,[0x48, 0x3d, (if pr = .mainnet then 32 else 224), (if pr = .mainnet then 3 else 0), 0x0, 0x0]),
   (9,i9,[0xf, 0x82, 0x8e, 0x1, 0x0, 0x0]),
   (15,i15,[0x48, 0x8b, 0x42, 0x10]),
   (19,i19 pr,[0x48, 0x83, 0xf8, (if pr = .mainnet then 15 else 3)]),
   (23,i23,[0xf, 0x87, 0x86, 0x1, 0x0, 0x0]),
   (29,i29,[0x48, 0x8b, 0x6]),
   (32,i32,[0x49, 0x89, 0x0]),
   (35,i35,[0x49, 0xc7, 0x40, 0x8, 0x0, 0x0, 0x0, 0x0]),
   (43,i43 pr,[0x49, 0xc7, 0x40, 0x10, (if pr = .mainnet then 24 else 216), (if pr = .mainnet then 3 else 0), 0x0, 0x0]),
   (51,i51,[0x49, 0xc7, 0x40, 0x18, 0x18, 0x0, 0x0, 0x0]),
   (59,i59,[0x49, 0xc7, 0x40, 0x20, 0x0, 0x0, 0x0, 0x0]),
   (67,i67 pr,[0x4c, 0x8b, 0x8f, (if pr = .mainnet then 8 else 136), (if pr = .mainnet then 197 else 41), (if pr = .mainnet then 41 else 0), 0x0]),
   (74,i74,[0x49, 0x8b, 0x40, 0x8]),
   (78,i78 pr,[0x41, 0xba, (if pr = .mainnet then 0 else 16), (if pr = .mainnet then 64 else 0), 0x0, 0x0]),
   (84,i84,[0x4c, 0x39, 0xd0]),
   (87,i87,[0xf, 0x83, 0x3d, 0x1, 0x0, 0x0]),
   (93,i93 pr,[0x48, 0x3b, 0x87, (if pr = .mainnet then 0 else 128), (if pr = .mainnet then 197 else 41), (if pr = .mainnet then 41 else 0), 0x0]),
   (100,i100,[0xf, 0x83, 0x30, 0x1, 0x0, 0x0]),
   (106,i106,[0x4c, 0x8b, 0x52, 0x10]),
   (110,i110,[0x49, 0x8b, 0x40, 0x20]),
   (114,i114,[0x4c, 0x1, 0xd0]),
   (117,i117 pr,[0x48, 0x83, 0xf8, (if pr = .mainnet then 15 else 3)]),
   (121,i121,[0xf, 0x83, 0x1b, 0x1, 0x0, 0x0]),
   (127,i127 pr,[0x4c, 0x3b, 0x8f, (if pr = .mainnet then 0 else 128), (if pr = .mainnet then 197 else 41), (if pr = .mainnet then 41 else 0), 0x0]),
   (134,i134,[0xf, 0x83, 0x1d, 0x1, 0x0, 0x0]),
   (140,i140,[0x49, 0xbb, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x0, 0x0]),
   (150,i150,[0x4d, 0x9, 0xcb]),
   (153,i153,[0x31, 0xf6]),
   (155,i155,[0x48, 0x89, 0xd1]),
   (158,i158,[0x4d, 0x85, 0xd2]),
   (161,i161,[0x74, 0x20]),
   (163,i163,[0x48, 0x8b, 0x41, 0x20]),
   (167,i167,[0x4c, 0x39, 0xd8]),
   (170,i170,[0x75, 0xd]),
   (172,i172,[0x48, 0x8b, 0x41, 0x40]),
   (176,i176,[0x48, 0x1, 0xc6]),
   (179,i179,[0xf, 0x82, 0xf6, 0x0, 0x0, 0x0]),
   (185,i185,[0x48, 0x83, 0xc1, 0x30]),
   (189,i189,[0x49, 0x83, 0xea, 0x1]),
   (193,i193,[0xeb, 0xdb]),
   (195,i195,[0x4d, 0x8b, 0x50, 0x20]),
   (199,i199,[0x4c, 0x89, 0xc1]),
   (202,i202,[0x4d, 0x85, 0xd2]),
   (205,i205,[0x74, 0x20]),
   (207,i207,[0x48, 0x8b, 0x41, 0x30]),
   (211,i211,[0x4c, 0x39, 0xd8]),
   (214,i214,[0x75, 0xd]),
   (216,i216,[0x48, 0x8b, 0x41, 0x50]),
   (220,i220,[0x48, 0x1, 0xc6]),
   (223,i223,[0xf, 0x82, 0xca, 0x0, 0x0, 0x0]),
   (229,i229,[0x48, 0x83, 0xc1, 0x30]),
   (233,i233,[0x49, 0x83, 0xea, 0x1]),
   (237,i237,[0xeb, 0xdb]),
   (239,i239 pr,[0x48, 0x8b, 0x8f, (if pr = .mainnet then 248 else 120), (if pr = .mainnet then 196 else 41), (if pr = .mainnet then 41 else 0), 0x0]),
   (246,i246,[0x48, 0x1, 0xf9]),
   (249,i249,[0x4c, 0x89, 0xc8]),
   (252,i252,[0x48, 0xc1, 0xe0, 0x5]),
   (256,i256,[0x48, 0x1, 0xc1]),
   (259,i259,[0x48, 0x1, 0xc0]),
   (262,i262,[0x48, 0x1, 0xc1]),
   (265,i265,[0x48, 0x8b, 0x47, 0x30]),
   (269,i269 pr,[0x48, 0xc1, 0xe8, (if pr = .mainnet then 5 else 3)]),
   (273,i273,[0x48, 0x3b, 0x41, 0x58]),
   (277,i277,[0x72, 0x62]),
   (279,i279,[0x48, 0x8b, 0x41, 0x48]),
   (283,i283,[0x48, 0x39, 0xc6]),
   (286,i286,[0x73, 0x59]),
   (288,i288,[0x48, 0x29, 0xf0]),
   (291,i291,[0x48, 0x89, 0xc6]),
   (294,i294,[0x49, 0x8b, 0x40, 0x20]),
   (298,i298,[0x48, 0xc1, 0xe0, 0x4]),
   (302,i302,[0x4d, 0x89, 0xc2]),
   (305,i305,[0x49, 0x1, 0xc2]),
   (308,i308,[0x48, 0x1, 0xc0]),
   (311,i311,[0x49, 0x1, 0xc2]),
   (314,i314,[0x49, 0x8b, 0x0]),
   (317,i317,[0x48, 0x83, 0xf8, 0xff]),
   (321,i321,[0x74, 0x6c]),
   (323,i323,[0x49, 0x89, 0x42, 0x28]),
   (327,i327,[0x48, 0x83, 0xc0, 0x1]),
   (331,i331,[0x49, 0x89, 0x0]),
   (334,i334,[0x4d, 0x89, 0x5a, 0x30]),
   (338,i338,[0x49, 0x89, 0x72, 0x50]),
   (342,i342,[0x48, 0x8b, 0x41, 0x31]),
   (346,i346,[0x49, 0x89, 0x42, 0x38]),
   (350,i350,[0x48, 0x8b, 0x41, 0x39]),
   (354,i354,[0x49, 0x89, 0x42, 0x40]),
   (358,i358,[0x8b, 0x41, 0x41]),
   (361,i361,[0x49, 0x89, 0x42, 0x48]),
   (365,i365,[0x49, 0x8b, 0x40, 0x20]),
   (369,i369,[0x48, 0x83, 0xc0, 0x1]),
   (373,i373,[0x49, 0x89, 0x40, 0x20]),
   (377,i377,[0x49, 0x83, 0xc1, 0x1]),
   (381,i381 pr,[0x4c, 0x3b, 0x8f, (if pr = .mainnet then 0 else 128), (if pr = .mainnet then 197 else 41), (if pr = .mainnet then 41 else 0), 0x0]),
   (388,i388,[0x72, 0x3]),
   (390,i390,[0x45, 0x31, 0xc9]),
   (393,i393,[0x49, 0x8b, 0x40, 0x8]),
   (397,i397,[0x48, 0x83, 0xc0, 0x1]),
   (401,i401,[0x49, 0x89, 0x40, 0x8]),
   (405,i405,[0xe9, 0xb0, 0xfe, 0xff, 0xff]),
   (410,i410,[0x31, 0xc0]),
   (412,i412,[0xc3]),
   (413,i413,[0xb8, 0x1, 0x0, 0x0, 0x0]),
   (418,i418,[0xc3]),
   (419,i419,[0xb8, 0xd, 0x0, 0x0, 0x0]),
   (424,i424,[0xc3]),
   (425,i425,[0xb8, 0x1f, 0x0, 0x0, 0x0]),
   (430,i430,[0xc3]),
   (431,i431,[0xb8, 0x4, 0x0, 0x0, 0x0]),
   (436,i436,[0xc3])]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 437 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals
