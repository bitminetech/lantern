import LanternReference.GetIndexForNewBuilder
import LanternReference.StorePrune
import LanternModels.X86_64.lantern_store_pruneImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def unlinked : Preset → ByteArray
  | .mainnet => lantern_store_prune.bytes0
  | .minimal => lantern_store_prune.bytes1


def imageBytes (pr : Preset) : ByteArray :=
  unlinked pr

theorem relocations : lantern_store_prune.relocations0 =
    [] ∧ lantern_store_prune.relocations1 =
    lantern_store_prune.relocations0 := by decide

abbrev i0 : Instr := ⟨.push .q (.reg .rbx),1⟩
abbrev i1 : Instr := ⟨.push .q (.reg .rbp),1⟩
abbrev i2 : Instr := ⟨.push .q (.reg .r12),2⟩
abbrev i4 : Instr := ⟨.push .q (.reg .r13),2⟩
abbrev i6 : Instr := ⟨.push .q (.reg .r14),2⟩
abbrev i8 : Instr := ⟨.push .q (.reg .r15),2⟩
abbrev i10 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 40),4⟩
abbrev i14 : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi),3⟩
abbrev i17 : Instr := ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 272}),7⟩
abbrev i24 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i27 : Instr := ⟨.lea .q .rcx {index := some .r12, scale := .s8, disp := 1048600},8⟩
abbrev i35 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩
abbrev i38 : Instr := ⟨.jcc .b (372),6⟩
abbrev i44 : Instr := ⟨.bin .and .q (.reg .rax) (.imm 18446744073709551608),4⟩
abbrev i48 : Instr := ⟨.lea .q .rbp {base := some .rsi, index := some .rax},4⟩
abbrev i52 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r12),3⟩
abbrev i55 : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 3),4⟩
abbrev i59 : Instr := ⟨.bin .sub .q (.reg .rbp) (.reg .rcx),3⟩
abbrev i62 : Instr := ⟨.mov .q (.reg .r14) (.mem {base := some .rbx, disp := 264}),7⟩
abbrev i69 : Instr := ⟨.bin .add .q (.reg .r14) (.reg .rbx),3⟩
abbrev i72 : Instr := ⟨.lea .q .rsi {base := some .rbx, disp := 72},4⟩
abbrev i76 : Instr := ⟨.mov .q (.reg .r13) (.reg .r12),3⟩
abbrev i79 : Instr := ⟨.bin .test .q (.reg .r13) (.reg .r13),3⟩
abbrev i82 : Instr := ⟨.jcc .e (308),6⟩
abbrev i88 : Instr := ⟨.un .dec .q (.reg .r13),3⟩
abbrev i91 (pr : Preset) : Instr := ⟨.imulr .q .rdi (.reg .r13) (some (if pr = .mainnet then 576 else 328)),7⟩
abbrev i98 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r14),3⟩
abbrev i101 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}),3⟩
abbrev i104 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i107 : Instr := ⟨.jcc .ne (-30),2⟩
abbrev i109 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}),4⟩
abbrev i113 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i117 : Instr := ⟨.jcc .ne (-40),2⟩
abbrev i119 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}),4⟩
abbrev i123 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := 16}),4⟩
abbrev i127 : Instr := ⟨.jcc .ne (-50),2⟩
abbrev i129 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}),4⟩
abbrev i133 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := 24}),4⟩
abbrev i137 : Instr := ⟨.jcc .ne (-60),2⟩
abbrev i139 : Instr := ⟨.bin .xor .d (.reg .r15) (.reg .r15),3⟩
abbrev i142 : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8),3⟩
abbrev i145 : Instr := ⟨.bin .cmp .q (.reg .r15) (.reg .r12),3⟩
abbrev i148 : Instr := ⟨.jcc .ae (63),2⟩
abbrev i150 : Instr := ⟨.mov .q (.reg .rax) (.imm 18446744073709551615),7⟩
abbrev i157 : Instr := ⟨.bin .cmp .q (.reg .r15) (.reg .r13),3⟩
abbrev i160 : Instr := ⟨.jcc .b (41),2⟩
abbrev i162 : Instr := ⟨.jcc .e (33),2⟩
abbrev i164 (pr : Preset) : Instr := ⟨.imulr .q .rdi (.reg .r15) (some (if pr = .mainnet then 576 else 328)),7⟩
abbrev i171 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r14),3⟩
abbrev i174 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 80}),4⟩
abbrev i178 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 18446744073709551615),4⟩
abbrev i182 : Instr := ⟨.jcc .e (19),2⟩
abbrev i184 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r13),3⟩
abbrev i187 : Instr := ⟨.jcc .b (14),2⟩
abbrev i189 : Instr := ⟨.bin .cmp .q (.mem {base := some .rbp, index := some .rcx, scale := .s8}) (.imm 18446744073709551615),6⟩
abbrev i195 : Instr := ⟨.jcc .e (6),2⟩
abbrev i197 : Instr := ⟨.mov .q (.reg .rax) (.reg .r8),3⟩
abbrev i200 : Instr := ⟨.un .inc .q (.reg .r8),3⟩
abbrev i203 : Instr := ⟨.mov .q (.mem {base := some .rbp, index := some .r15, scale := .s8}) (.reg .rax),5⟩
abbrev i208 : Instr := ⟨.un .inc .q (.reg .r15),3⟩
abbrev i211 : Instr := ⟨.jmp (.rel (-68)),2⟩
abbrev i213 : Instr := ⟨.mov .q (.reg .r15) (.reg .r13),3⟩
abbrev i216 : Instr := ⟨.bin .cmp .q (.reg .r15) (.reg .r12),3⟩
abbrev i219 : Instr := ⟨.jcc .ae (102),2⟩
abbrev i221 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, index := some .r15, scale := .s8}),5⟩
abbrev i226 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 18446744073709551615),4⟩
abbrev i230 : Instr := ⟨.jcc .e (86),2⟩
abbrev i232 (pr : Preset) : Instr := ⟨.imulr .q .rsi (.reg .r15) (some (if pr = .mainnet then 576 else 328)),7⟩
abbrev i239 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .r14),3⟩
abbrev i242 (pr : Preset) : Instr := ⟨.imulr .q .rdi (.reg .rax) (some (if pr = .mainnet then 576 else 328)),7⟩
abbrev i249 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r14),3⟩
abbrev i252 : Instr := ⟨.mov .q (.reg .r9) (.reg .rdi),3⟩
abbrev i255 : Instr := ⟨.mov .q (.reg .rdx) (.imm 18446744073709551615),7⟩
abbrev i262 : Instr := ⟨.bin .cmp .q (.reg .r15) (.reg .r13),3⟩
abbrev i265 : Instr := ⟨.jcc .e (9),2⟩
abbrev i267 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 80}),4⟩
abbrev i271 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, index := some .rcx, scale := .s8}),5⟩
abbrev i276 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 264}),7⟩
abbrev i283 : Instr := ⟨.bin .cmp .q (.reg .r10) (.imm 18446744073709551615),4⟩
abbrev i287 : Instr := ⟨.jcc .e (5),2⟩
abbrev i289 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rbp, index := some .r10, scale := .s8}),5⟩
abbrev i294 : Instr := ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi),3⟩
abbrev i297 : Instr := ⟨.jcc .e (8),2⟩
abbrev i299 (pr : Preset) : Instr := ⟨.mov .d (.reg .rcx) (.imm (if pr = .mainnet then 72 else 41)),5⟩
abbrev i304 : Instr := ⟨.repstrop .rep .movs .q,3⟩
abbrev i307 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 80}) (.reg .rdx),4⟩
abbrev i311 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 264}) (.reg .r10),7⟩
abbrev i318 : Instr := ⟨.un .inc .q (.reg .r15),3⟩
abbrev i321 : Instr := ⟨.jmp (.rel (-107)),2⟩
abbrev i323 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 288}),7⟩
abbrev i330 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 280}),7⟩
abbrev i337 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rbx),3⟩
abbrev i340 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
abbrev i343 : Instr := ⟨.jcc .e (27),2⟩
abbrev i345 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i349 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r12),3⟩
abbrev i352 : Instr := ⟨.jcc .ae (9),2⟩
abbrev i354 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, index := some .rax, scale := .s8}),5⟩
abbrev i359 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rax),4⟩
abbrev i363 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 32),4⟩
abbrev i367 : Instr := ⟨.un .dec .q (.reg .rcx),3⟩
abbrev i370 : Instr := ⟨.jmp (.rel (-32)),2⟩
abbrev i372 : Instr := ⟨.mov .q (.mem {base := some .rbx, disp := 272}) (.reg .r8),7⟩
abbrev i379 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i381 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40),4⟩
abbrev i385 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i387 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i389 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i391 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i393 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i394 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i395 : Instr := ⟨.ret,1⟩
abbrev i396 : Instr := ⟨.mov .d (.reg .rax) (.imm 33),5⟩
abbrev i401 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40),4⟩
abbrev i405 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i407 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i409 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i411 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i413 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i414 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i415 : Instr := ⟨.ret,1⟩
abbrev i416 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i421 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40),4⟩
abbrev i425 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i427 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i429 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i431 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i433 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i434 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i435 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x53]),
   (1, i1, [0x55]),
   (2, i2, [0x41,0x54]),
   (4, i4, [0x41,0x55]),
   (6, i6, [0x41,0x56]),
   (8, i8, [0x41,0x57]),
   (10, i10, [0x48,0x83,0xec,0x28]),
   (14, i14, [0x48,0x89,0xfb]),
   (17, i17, [0x4c,0x8b,0xa3,0x10,0x1,0x0,0x0]),
   (24, i24, [0x48,0x8b,0x6]),
   (27, i27, [0x4a,0x8d,0xc,0xe5,0x18,0x0,0x10,0x0]),
   (35, i35, [0x48,0x39,0xc8]),
   (38, i38, [0xf,0x82,0x74,0x1,0x0,0x0]),
   (44, i44, [0x48,0x83,0xe0,0xf8]),
   (48, i48, [0x48,0x8d,0x2c,0x6]),
   (52, i52, [0x4c,0x89,0xe1]),
   (55, i55, [0x48,0xc1,0xe1,0x3]),
   (59, i59, [0x48,0x29,0xcd]),
   (62, i62, [0x4c,0x8b,0xb3,0x8,0x1,0x0,0x0]),
   (69, i69, [0x49,0x1,0xde]),
   (72, i72, [0x48,0x8d,0x73,0x48]),
   (76, i76, [0x4d,0x89,0xe5]),
   (79, i79, [0x4d,0x85,0xed]),
   (82, i82, [0xf,0x84,0x34,0x1,0x0,0x0]),
   (88, i88, [0x49,0xff,0xcd]),
   (91, i91 pr, if pr = .mainnet then [0x49,0x69,0xfd,0x40,0x2,0x0,0x0] else [0x49,0x69,0xfd,0x48,0x1,0x0,0x0]),
   (98, i98, [0x4c,0x1,0xf7]),
   (101, i101, [0x48,0x8b,0x7]),
   (104, i104, [0x48,0x3b,0x6]),
   (107, i107, [0x75,0xe2]),
   (109, i109, [0x48,0x8b,0x47,0x8]),
   (113, i113, [0x48,0x3b,0x46,0x8]),
   (117, i117, [0x75,0xd8]),
   (119, i119, [0x48,0x8b,0x47,0x10]),
   (123, i123, [0x48,0x3b,0x46,0x10]),
   (127, i127, [0x75,0xce]),
   (129, i129, [0x48,0x8b,0x47,0x18]),
   (133, i133, [0x48,0x3b,0x46,0x18]),
   (137, i137, [0x75,0xc4]),
   (139, i139, [0x45,0x31,0xff]),
   (142, i142, [0x45,0x31,0xc0]),
   (145, i145, [0x4d,0x39,0xe7]),
   (148, i148, [0x73,0x3f]),
   (150, i150, [0x48,0xc7,0xc0,0xff,0xff,0xff,0xff]),
   (157, i157, [0x4d,0x39,0xef]),
   (160, i160, [0x72,0x29]),
   (162, i162, [0x74,0x21]),
   (164, i164 pr, if pr = .mainnet then [0x49,0x69,0xff,0x40,0x2,0x0,0x0] else [0x49,0x69,0xff,0x48,0x1,0x0,0x0]),
   (171, i171, [0x4c,0x1,0xf7]),
   (174, i174, [0x48,0x8b,0x4f,0x50]),
   (178, i178, [0x48,0x83,0xf9,0xff]),
   (182, i182, [0x74,0x13]),
   (184, i184, [0x4c,0x39,0xe9]),
   (187, i187, [0x72,0xe]),
   (189, i189, [0x48,0x83,0x7c,0xcd,0x0,0xff]),
   (195, i195, [0x74,0x6]),
   (197, i197, [0x4c,0x89,0xc0]),
   (200, i200, [0x49,0xff,0xc0]),
   (203, i203, [0x4a,0x89,0x44,0xfd,0x0]),
   (208, i208, [0x49,0xff,0xc7]),
   (211, i211, [0xeb,0xbc]),
   (213, i213, [0x4d,0x89,0xef]),
   (216, i216, [0x4d,0x39,0xe7]),
   (219, i219, [0x73,0x66]),
   (221, i221, [0x4a,0x8b,0x44,0xfd,0x0]),
   (226, i226, [0x48,0x83,0xf8,0xff]),
   (230, i230, [0x74,0x56]),
   (232, i232 pr, if pr = .mainnet then [0x49,0x69,0xf7,0x40,0x2,0x0,0x0] else [0x49,0x69,0xf7,0x48,0x1,0x0,0x0]),
   (239, i239, [0x4c,0x1,0xf6]),
   (242, i242 pr, if pr = .mainnet then [0x48,0x69,0xf8,0x40,0x2,0x0,0x0] else [0x48,0x69,0xf8,0x48,0x1,0x0,0x0]),
   (249, i249, [0x4c,0x1,0xf7]),
   (252, i252, [0x49,0x89,0xf9]),
   (255, i255, [0x48,0xc7,0xc2,0xff,0xff,0xff,0xff]),
   (262, i262, [0x4d,0x39,0xef]),
   (265, i265, [0x74,0x9]),
   (267, i267, [0x48,0x8b,0x4e,0x50]),
   (271, i271, [0x48,0x8b,0x54,0xcd,0x0]),
   (276, i276, [0x4c,0x8b,0x96,0x8,0x1,0x0,0x0]),
   (283, i283, [0x49,0x83,0xfa,0xff]),
   (287, i287, [0x74,0x5]),
   (289, i289, [0x4e,0x8b,0x54,0xd5,0x0]),
   (294, i294, [0x48,0x39,0xf7]),
   (297, i297, [0x74,0x8]),
   (299, i299 pr, if pr = .mainnet then [0xb9,0x48,0x0,0x0,0x0] else [0xb9,0x29,0x0,0x0,0x0]),
   (304, i304, [0xf3,0x48,0xa5]),
   (307, i307, [0x49,0x89,0x51,0x50]),
   (311, i311, [0x4d,0x89,0x91,0x8,0x1,0x0,0x0]),
   (318, i318, [0x49,0xff,0xc7]),
   (321, i321, [0xeb,0x95]),
   (323, i323, [0x48,0x8b,0x8b,0x20,0x1,0x0,0x0]),
   (330, i330, [0x48,0x8b,0xb3,0x18,0x1,0x0,0x0]),
   (337, i337, [0x48,0x1,0xde]),
   (340, i340, [0x48,0x85,0xc9]),
   (343, i343, [0x74,0x1b]),
   (345, i345, [0x48,0x8b,0x46,0x8]),
   (349, i349, [0x4c,0x39,0xe0]),
   (352, i352, [0x73,0x9]),
   (354, i354, [0x48,0x8b,0x44,0xc5,0x0]),
   (359, i359, [0x48,0x89,0x46,0x8]),
   (363, i363, [0x48,0x83,0xc6,0x20]),
   (367, i367, [0x48,0xff,0xc9]),
   (370, i370, [0xeb,0xe0]),
   (372, i372, [0x4c,0x89,0x83,0x10,0x1,0x0,0x0]),
   (379, i379, [0x31,0xc0]),
   (381, i381, [0x48,0x83,0xc4,0x28]),
   (385, i385, [0x41,0x5f]),
   (387, i387, [0x41,0x5e]),
   (389, i389, [0x41,0x5d]),
   (391, i391, [0x41,0x5c]),
   (393, i393, [0x5d]),
   (394, i394, [0x5b]),
   (395, i395, [0xc3]),
   (396, i396, [0xb8,0x21,0x0,0x0,0x0]),
   (401, i401, [0x48,0x83,0xc4,0x28]),
   (405, i405, [0x41,0x5f]),
   (407, i407, [0x41,0x5e]),
   (409, i409, [0x41,0x5d]),
   (411, i411, [0x41,0x5c]),
   (413, i413, [0x5d]),
   (414, i414, [0x5b]),
   (415, i415, [0xc3]),
   (416, i416, [0xb8,0x1,0x0,0x0,0x0]),
   (421, i421, [0x48,0x83,0xc4,0x28]),
   (425, i425, [0x41,0x5f]),
   (427, i427, [0x41,0x5e]),
   (429, i429, [0x41,0x5d]),
   (431, i431, [0x41,0x5c]),
   (433, i433, [0x5d]),
   (434, i434, [0x5b]),
   (435, i435, [0xc3])]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 436 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.StorePrune
