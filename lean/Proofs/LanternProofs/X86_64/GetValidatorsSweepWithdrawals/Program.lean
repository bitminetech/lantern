import LanternReference.GetValidatorsSweepWithdrawals
import LanternModels.X86_64.lantern_get_validators_sweep_withdrawalsImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Mode → ByteArray
  | .legacy => lantern_get_validators_sweep_withdrawals.bytes0
  | .modern => lantern_get_validators_sweep_withdrawals.bytes1
  | .gloas => lantern_get_validators_sweep_withdrawals.bytes2
  | .legacyMin => lantern_get_validators_sweep_withdrawals.bytes3
  | .modernMin => lantern_get_validators_sweep_withdrawals.bytes4
  | .gloasMin => lantern_get_validators_sweep_withdrawals.bytes5

abbrev i0 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i3 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (if pr.preset = .mainnet then 800 else 224)),6⟩
abbrev i9 : Instr := ⟨.jcc .b 470,6⟩
abbrev i15 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 16}),4⟩
abbrev i19 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (if pr.preset = .mainnet then 15 else 3)),4⟩
abbrev i23 : Instr := ⟨.jcc .a 462,6⟩
abbrev i29 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i32 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
abbrev i35 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.imm 0),8⟩
abbrev i43 (pr : Mode) : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 16}) (.imm (if pr.preset = .mainnet then 792 else 216)),8⟩
abbrev i51 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 24}) (.imm 24),8⟩
abbrev i59 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 32}) (.imm 0),8⟩
abbrev i67 (pr : Mode) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := (match pr with | .legacy => 2736752 | .modern => 2736752 | .gloas => 2736768 | .legacyMin => 10352 | .modernMin => 10352 | .gloasMin => 10368)}),7⟩
abbrev i74 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 8}),4⟩
abbrev i78 (pr : Mode) : Instr := ⟨.mov .d (.reg .r10) (.imm (if pr.preset = .mainnet then 16384 else 16)),6⟩
abbrev i84 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r10),3⟩
abbrev i87 : Instr := ⟨.jcc .ae 389,6⟩
abbrev i93 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := (if pr.preset = .mainnet then 524592 else 4400)}),7⟩
abbrev i100 : Instr := ⟨.jcc .ae 376,6⟩
abbrev i106 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdx, disp := 16}),4⟩
abbrev i110 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i114 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r10),3⟩
abbrev i117 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (if pr.preset = .mainnet then 16 else 4)),4⟩
abbrev i121 : Instr := ⟨.jcc .ae 355,6⟩
abbrev i127 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rdi, disp := (if pr.preset = .mainnet then 524592 else 4400)}),7⟩
abbrev i134 : Instr := ⟨.jcc .ae 357,6⟩
abbrev i140 : Instr := ⟨.mov .q (.reg .r11) (.reg .r9),3⟩
abbrev i143 : Instr := ⟨.bin .xor .d (.reg .rsi) (.reg .rsi),2⟩
abbrev i145 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rdx),3⟩
abbrev i148 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i151 : Instr := ⟨.jcc .e 32,2⟩
abbrev i153 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 32}),4⟩
abbrev i157 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11),3⟩
abbrev i160 : Instr := ⟨.jcc .ne 13,2⟩
abbrev i162 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 64}),4⟩
abbrev i166 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rax),3⟩
abbrev i169 : Instr := ⟨.jcc .b 328,6⟩
abbrev i175 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 48),4⟩
abbrev i179 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i183 : Instr := ⟨.jmp (.rel (-37)),2⟩
abbrev i185 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i189 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r8),3⟩
abbrev i192 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i195 : Instr := ⟨.jcc .e 32,2⟩
abbrev i197 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 48}),4⟩
abbrev i201 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11),3⟩
abbrev i204 : Instr := ⟨.jcc .ne 13,2⟩
abbrev i206 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 80}),4⟩
abbrev i210 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rax),3⟩
abbrev i213 : Instr := ⟨.jcc .b 284,6⟩
abbrev i219 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 48),4⟩
abbrev i223 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i227 : Instr := ⟨.jmp (.rel (-37)),2⟩
abbrev i229 (pr : Mode) : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := (if pr.preset = .mainnet then 524600 else 4408)}),7⟩
abbrev i236 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i239 : Instr := ⟨.mov .q (.reg .rax) (.reg .r9),3⟩
abbrev i242 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 3),4⟩
abbrev i246 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rax),3⟩
abbrev i249 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i252 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rsi),3⟩
abbrev i255 : Instr := ⟨.jcc .b 242,6⟩
abbrev i261 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rsi),3⟩
abbrev i264 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rax),3⟩
abbrev i267 (pr : Mode) : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := (if pr.preset = .mainnet then 524584 else 4392)}),7⟩
abbrev i274 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i277 : Instr := ⟨.mov .q (.reg .rax) (.reg .r9),3⟩
abbrev i280 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 7),4⟩
abbrev i284 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rax),3⟩
abbrev i287 : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .rcx, disp := 48}),4⟩
abbrev i291 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 1),4⟩
abbrev i295 : Instr := ⟨.jcc .e 10,2⟩
abbrev i297 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (match pr with | .legacy => 1 | .modern => 2 | .gloas => 2 | .legacyMin => 1 | .modernMin => 2 | .gloasMin => 2)),4⟩
abbrev i301 : Instr := ⟨.jcc .ne 142,6⟩
abbrev i307 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i311 (pr : Mode) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr.preset))),4⟩
abbrev i315 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := 120}),4⟩
abbrev i319 : Instr := ⟨.jcc .b 7,2⟩
abbrev i321 : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi),3⟩
abbrev i324 : Instr := ⟨.jcc .e 123,2⟩
abbrev i326 : Instr := ⟨.jmp (.rel (38)),2⟩
abbrev i328 : Instr := ⟨.mov .q (.reg .r10) (.imm 32000000000),10⟩
abbrev i338 : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .rcx, disp := 48}),4⟩
abbrev i342 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 1),4⟩
abbrev i346 : Instr := ⟨.jcc .e 4,2⟩
abbrev i348 : Instr := ⟨.shift .shl .q (.reg .r10) (.imm8 6),4⟩
abbrev i352 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem {base := some .rcx, disp := 80}),4⟩
abbrev i356 : Instr := ⟨.jcc .ne 91,2⟩
abbrev i358 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .rsi),3⟩
abbrev i361 : Instr := ⟨.jcc .ae 86,2⟩
abbrev i363 : Instr := ⟨.bin .sub .q (.reg .rsi) (.reg .r10),3⟩
abbrev i366 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i370 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 4),4⟩
abbrev i374 : Instr := ⟨.mov .q (.reg .r10) (.reg .r8),3⟩
abbrev i377 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rax),3⟩
abbrev i380 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rax),3⟩
abbrev i383 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rax),3⟩
abbrev i386 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8}),3⟩
abbrev i389 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 18446744073709551615),4⟩
abbrev i393 : Instr := ⟨.jcc .e 108,2⟩
abbrev i395 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 40}) (.reg .rax),4⟩
abbrev i399 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩
abbrev i403 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
abbrev i406 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 48}) (.reg .r11),4⟩
abbrev i410 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 80}) (.reg .rsi),4⟩
abbrev i414 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 60}),4⟩
abbrev i418 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 56}) (.reg .rax),4⟩
abbrev i422 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 68}),4⟩
abbrev i426 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 64}) (.reg .rax),4⟩
abbrev i430 : Instr := ⟨.mov .d (.reg .rax) (.mem {base := some .rcx, disp := 76}),3⟩
abbrev i433 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 72}) (.reg .rax),4⟩
abbrev i437 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i441 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩
abbrev i445 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 32}) (.reg .rax),4⟩
abbrev i449 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1),4⟩
abbrev i453 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rdi, disp := (if pr.preset = .mainnet then 524592 else 4400)}),7⟩
abbrev i460 : Instr := ⟨.jcc .b 3,2⟩
abbrev i462 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9),3⟩
abbrev i465 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 8}),4⟩
abbrev i469 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩
abbrev i473 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.reg .rax),4⟩
abbrev i477 : Instr := ⟨.jmp (.rel (-408)),5⟩
abbrev i482 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i484 : Instr := ⟨.ret,1⟩
abbrev i485 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i490 : Instr := ⟨.ret,1⟩
abbrev i491 : Instr := ⟨.mov .d (.reg .rax) (.imm 13),5⟩
abbrev i496 : Instr := ⟨.ret,1⟩
abbrev i497 : Instr := ⟨.mov .d (.reg .rax) (.imm 31),5⟩
abbrev i502 : Instr := ⟨.ret,1⟩
abbrev i503 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩
abbrev i508 : Instr := ⟨.ret,1⟩

def program (pr : Mode) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x8b, 0x1]),
   (3,i3 pr,[72, 61, (if pr.preset = .mainnet then 32 else 224), (if pr.preset = .mainnet then 3 else 0), 0, 0]),
   (9,i9,[0xf, 0x82, 0xd6, 0x1, 0x0, 0x0]),
   (15,i15,[0x48, 0x8b, 0x42, 0x10]),
   (19,i19 pr,[72, 131, 248, (if pr.preset = .mainnet then 15 else 3)]),
   (23,i23,[0xf, 0x87, 0xce, 0x1, 0x0, 0x0]),
   (29,i29,[0x48, 0x8b, 0x6]),
   (32,i32,[0x49, 0x89, 0x0]),
   (35,i35,[0x49, 0xc7, 0x40, 0x8, 0x0, 0x0, 0x0, 0x0]),
   (43,i43 pr,[73, 199, 64, 16, (if pr.preset = .mainnet then 24 else 216), (if pr.preset = .mainnet then 3 else 0), 0, 0]),
   (51,i51,[0x49, 0xc7, 0x40, 0x18, 0x18, 0x0, 0x0, 0x0]),
   (59,i59,[0x49, 0xc7, 0x40, 0x20, 0x0, 0x0, 0x0, 0x0]),
   (67,i67 pr,[76, 139, 143, (match pr with | .legacy => 112 | .modern => 112 | .gloas => 128 | .legacyMin => 112 | .modernMin => 112 | .gloasMin => 128), (if pr.preset = .mainnet then 194 else 40), (if pr.preset = .mainnet then 41 else 0), 0]),
   (74,i74,[0x49, 0x8b, 0x40, 0x8]),
   (78,i78 pr,[65, 186, (if pr.preset = .mainnet then 0 else 16), (if pr.preset = .mainnet then 64 else 0), 0, 0]),
   (84,i84,[0x4c, 0x39, 0xd0]),
   (87,i87,[0xf, 0x83, 0x85, 0x1, 0x0, 0x0]),
   (93,i93 pr,[72, 59, 135, 48, (if pr.preset = .mainnet then 1 else 17), (if pr.preset = .mainnet then 8 else 0), 0]),
   (100,i100,[0xf, 0x83, 0x78, 0x1, 0x0, 0x0]),
   (106,i106,[0x4c, 0x8b, 0x52, 0x10]),
   (110,i110,[0x49, 0x8b, 0x40, 0x20]),
   (114,i114,[0x4c, 0x1, 0xd0]),
   (117,i117 pr,[72, 131, 248, (if pr.preset = .mainnet then 16 else 4)]),
   (121,i121,[0xf, 0x83, 0x63, 0x1, 0x0, 0x0]),
   (127,i127 pr,[76, 59, 143, 48, (if pr.preset = .mainnet then 1 else 17), (if pr.preset = .mainnet then 8 else 0), 0]),
   (134,i134,[0xf, 0x83, 0x65, 0x1, 0x0, 0x0]),
   (140,i140,[0x4d, 0x89, 0xcb]),
   (143,i143,[0x31, 0xf6]),
   (145,i145,[0x48, 0x89, 0xd1]),
   (148,i148,[0x4d, 0x85, 0xd2]),
   (151,i151,[0x74, 0x20]),
   (153,i153,[0x48, 0x8b, 0x41, 0x20]),
   (157,i157,[0x4c, 0x39, 0xd8]),
   (160,i160,[0x75, 0xd]),
   (162,i162,[0x48, 0x8b, 0x41, 0x40]),
   (166,i166,[0x48, 0x1, 0xc6]),
   (169,i169,[0xf, 0x82, 0x48, 0x1, 0x0, 0x0]),
   (175,i175,[0x48, 0x83, 0xc1, 0x30]),
   (179,i179,[0x49, 0x83, 0xea, 0x1]),
   (183,i183,[0xeb, 0xdb]),
   (185,i185,[0x4d, 0x8b, 0x50, 0x20]),
   (189,i189,[0x4c, 0x89, 0xc1]),
   (192,i192,[0x4d, 0x85, 0xd2]),
   (195,i195,[0x74, 0x20]),
   (197,i197,[0x48, 0x8b, 0x41, 0x30]),
   (201,i201,[0x4c, 0x39, 0xd8]),
   (204,i204,[0x75, 0xd]),
   (206,i206,[0x48, 0x8b, 0x41, 0x50]),
   (210,i210,[0x48, 0x1, 0xc6]),
   (213,i213,[0xf, 0x82, 0x1c, 0x1, 0x0, 0x0]),
   (219,i219,[0x48, 0x83, 0xc1, 0x30]),
   (223,i223,[0x49, 0x83, 0xea, 0x1]),
   (227,i227,[0xeb, 0xdb]),
   (229,i229 pr,[72, 139, 143, 56, (if pr.preset = .mainnet then 1 else 17), (if pr.preset = .mainnet then 8 else 0), 0]),
   (236,i236,[0x48, 0x1, 0xf9]),
   (239,i239,[0x4c, 0x89, 0xc8]),
   (242,i242,[0x48, 0xc1, 0xe0, 0x3]),
   (246,i246,[0x48, 0x1, 0xc1]),
   (249,i249,[0x48, 0x8b, 0x1]),
   (252,i252,[0x48, 0x39, 0xf0]),
   (255,i255,[0xf, 0x82, 0xf2, 0x0, 0x0, 0x0]),
   (261,i261,[0x48, 0x29, 0xf0]),
   (264,i264,[0x48, 0x89, 0xc6]),
   (267,i267 pr,[72, 139, 143, 40, (if pr.preset = .mainnet then 1 else 17), (if pr.preset = .mainnet then 8 else 0), 0]),
   (274,i274,[0x48, 0x1, 0xf9]),
   (277,i277,[0x4c, 0x89, 0xc8]),
   (280,i280,[0x48, 0xc1, 0xe0, 0x7]),
   (284,i284,[0x48, 0x1, 0xc1]),
   (287,i287,[0xf, 0xb6, 0x41, 0x30]),
   (291,i291,[0x48, 0x83, 0xf8, 0x1]),
   (295,i295,[0x74, 0xa]),
   (297,i297 pr,[72, 131, 248, (match pr with | .legacy => 1 | .modern => 2 | .gloas => 2 | .legacyMin => 1 | .modernMin => 2 | .gloasMin => 2)]),
   (301,i301,[0xf, 0x85, 0x8e, 0x0, 0x0, 0x0]),
   (307,i307,[0x48, 0x8b, 0x47, 0x30]),
   (311,i311 pr,[72, 193, 232, (if pr.preset = .mainnet then 5 else 3)]),
   (315,i315,[0x48, 0x3b, 0x41, 0x78]),
   (319,i319,[0x72, 0x7]),
   (321,i321,[0x48, 0x85, 0xf6]),
   (324,i324,[0x74, 0x7b]),
   (326,i326,[0xeb, 0x26]),
   (328,i328,[0x49, 0xba, 0x0, 0x40, 0x59, 0x73, 0x7, 0x0, 0x0, 0x0]),
   (338,i338,[0xf, 0xb6, 0x41, 0x30]),
   (342,i342,[0x48, 0x83, 0xf8, 0x1]),
   (346,i346,[0x74, 0x4]),
   (348,i348,[0x49, 0xc1, 0xe2, 0x6]),
   (352,i352,[0x4c, 0x3b, 0x51, 0x50]),
   (356,i356,[0x75, 0x5b]),
   (358,i358,[0x49, 0x39, 0xf2]),
   (361,i361,[0x73, 0x56]),
   (363,i363,[0x4c, 0x29, 0xd6]),
   (366,i366,[0x49, 0x8b, 0x40, 0x20]),
   (370,i370,[0x48, 0xc1, 0xe0, 0x4]),
   (374,i374,[0x4d, 0x89, 0xc2]),
   (377,i377,[0x49, 0x1, 0xc2]),
   (380,i380,[0x48, 0x1, 0xc0]),
   (383,i383,[0x49, 0x1, 0xc2]),
   (386,i386,[0x49, 0x8b, 0x0]),
   (389,i389,[0x48, 0x83, 0xf8, 0xff]),
   (393,i393,[0x74, 0x6c]),
   (395,i395,[0x49, 0x89, 0x42, 0x28]),
   (399,i399,[0x48, 0x83, 0xc0, 0x1]),
   (403,i403,[0x49, 0x89, 0x0]),
   (406,i406,[0x4d, 0x89, 0x5a, 0x30]),
   (410,i410,[0x49, 0x89, 0x72, 0x50]),
   (414,i414,[0x48, 0x8b, 0x41, 0x3c]),
   (418,i418,[0x49, 0x89, 0x42, 0x38]),
   (422,i422,[0x48, 0x8b, 0x41, 0x44]),
   (426,i426,[0x49, 0x89, 0x42, 0x40]),
   (430,i430,[0x8b, 0x41, 0x4c]),
   (433,i433,[0x49, 0x89, 0x42, 0x48]),
   (437,i437,[0x49, 0x8b, 0x40, 0x20]),
   (441,i441,[0x48, 0x83, 0xc0, 0x1]),
   (445,i445,[0x49, 0x89, 0x40, 0x20]),
   (449,i449,[0x49, 0x83, 0xc1, 0x1]),
   (453,i453 pr,[76, 59, 143, 48, (if pr.preset = .mainnet then 1 else 17), (if pr.preset = .mainnet then 8 else 0), 0]),
   (460,i460,[0x72, 0x3]),
   (462,i462,[0x45, 0x31, 0xc9]),
   (465,i465,[0x49, 0x8b, 0x40, 0x8]),
   (469,i469,[0x48, 0x83, 0xc0, 0x1]),
   (473,i473,[0x49, 0x89, 0x40, 0x8]),
   (477,i477,[0xe9, 0x68, 0xfe, 0xff, 0xff]),
   (482,i482,[0x31, 0xc0]),
   (484,i484,[0xc3]),
   (485,i485,[0xb8, 0x1, 0x0, 0x0, 0x0]),
   (490,i490,[0xc3]),
   (491,i491,[0xb8, 0xd, 0x0, 0x0, 0x0]),
   (496,i496,[0xc3]),
   (497,i497,[0xb8, 0x1f, 0x0, 0x0, 0x0]),
   (502,i502,[0xc3]),
   (503,i503,[0xb8, 0x4, 0x0, 0x0, 0x0]),
   (508,i508,[0xc3])]

theorem encodingMatches (pr : Mode) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Mode) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Mode) : (imageBytes pr).size = 509 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
