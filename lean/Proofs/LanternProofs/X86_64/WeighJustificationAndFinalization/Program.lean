import LanternReference.GetIndexForNewBuilder
import LanternReference.WeighJustificationAndFinalization
import LanternModels.X86_64.lantern_weigh_justification_and_finalizationImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_weigh_justification_and_finalization.bytes0
  | .minimal => lantern_weigh_justification_and_finalization.bytes1

abbrev i0 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i3 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx),3⟩
abbrev i6 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdx),3⟩
abbrev i9 : Instr := ⟨.jcc .b (543),6⟩
abbrev i15 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdx),3⟩
abbrev i18 : Instr := ⟨.jcc .b (534),6⟩
abbrev i24 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}),3⟩
abbrev i27 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rsi),3⟩
abbrev i30 : Instr := ⟨.jcc .b (522),6⟩
abbrev i36 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i40 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr))),4⟩
abbrev i44 (pr : Preset) : Instr := ⟨.mov .q (.reg .r11) (.imm (if pr = .mainnet then 2687336 else 7016)),7⟩
abbrev i51 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rdi),3⟩
abbrev i54 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .r11}),3⟩
abbrev i57 : Instr := ⟨.shift .shl .q (.reg .r10) (.imm8 1),3⟩
abbrev i60 : Instr := ⟨.bin .and .q (.reg .r10) (.imm 14),4⟩
abbrev i64 : Instr := ⟨.mov .q (.reg .rdx) (.imm 0),7⟩
abbrev i71 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rsi),3⟩
abbrev i74 : Instr := ⟨.jcc .b (50),2⟩
abbrev i76 : Instr := ⟨.mov .q (.reg .rdx) (.reg .r9),3⟩
abbrev i79 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.imm 0),4⟩
abbrev i83 : Instr := ⟨.jcc .e (4),2⟩
abbrev i85 : Instr := ⟨.bin .sub .q (.reg .rdx) (.imm 1),4⟩
abbrev i89 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx),3⟩
abbrev i92 (pr : Preset) : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr))),4⟩
abbrev i96 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i100 : Instr := ⟨.jcc .ae (434),6⟩
abbrev i106 (pr : Preset) : Instr := ⟨.bin .add .q (.reg .rax) (.imm (if pr = .mainnet then 8192 else 64)),6⟩
abbrev i112 : Instr := ⟨.jcc .b (440),6⟩
abbrev i118 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 1),4⟩
abbrev i122 : Instr := ⟨.bin .or .q (.reg .r10) (.imm 2),4⟩
abbrev i126 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}),3⟩
abbrev i129 : Instr := ⟨.mov .q (.reg .rax) (.reg .rcx),3⟩
abbrev i132 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx),3⟩
abbrev i135 : Instr := ⟨.jcc .b (417),6⟩
abbrev i141 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx),3⟩
abbrev i144 : Instr := ⟨.jcc .b (408),6⟩
abbrev i150 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rsi),3⟩
abbrev i153 : Instr := ⟨.jcc .b (40),2⟩
abbrev i155 : Instr := ⟨.mov .q (.reg .rdx) (.reg .r9),3⟩
abbrev i158 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx),3⟩
abbrev i161 (pr : Preset) : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr))),4⟩
abbrev i165 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i169 : Instr := ⟨.jcc .ae (365),6⟩
abbrev i175 (pr : Preset) : Instr := ⟨.bin .add .q (.reg .rax) (.imm (if pr = .mainnet then 8192 else 64)),6⟩
abbrev i181 : Instr := ⟨.jcc .b (371),6⟩
abbrev i187 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 1),4⟩
abbrev i191 : Instr := ⟨.bin .or .q (.reg .r10) (.imm 1),4⟩
abbrev i195 : Instr := ⟨.mov .q (.reg .rsi) (.imm 0),7⟩
abbrev i202 : Instr := ⟨.mov .q (.reg .rax) (.reg .r10),3⟩
abbrev i205 : Instr := ⟨.bin .and .q (.reg .rax) (.imm 14),4⟩
abbrev i209 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 14),4⟩
abbrev i213 : Instr := ⟨.jcc .ne (26),2⟩
abbrev i215 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r11, disp := 8}),4⟩
abbrev i219 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 3),4⟩
abbrev i223 : Instr := ⟨.jcc .b (329),6⟩
abbrev i229 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r9),3⟩
abbrev i232 : Instr := ⟨.jcc .ne (7),2⟩
abbrev i234 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r11),3⟩
abbrev i237 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 8),4⟩
abbrev i241 : Instr := ⟨.mov .q (.reg .rax) (.reg .r10),3⟩
abbrev i244 : Instr := ⟨.bin .and .q (.reg .rax) (.imm 6),4⟩
abbrev i248 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 6),4⟩
abbrev i252 : Instr := ⟨.jcc .ne (26),2⟩
abbrev i254 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r11, disp := 8}),4⟩
abbrev i258 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 2),4⟩
abbrev i262 : Instr := ⟨.jcc .b (290),6⟩
abbrev i268 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r9),3⟩
abbrev i271 : Instr := ⟨.jcc .ne (7),2⟩
abbrev i273 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r11),3⟩
abbrev i276 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 8),4⟩
abbrev i280 : Instr := ⟨.mov .q (.reg .rax) (.reg .r10),3⟩
abbrev i283 : Instr := ⟨.bin .and .q (.reg .rax) (.imm 7),4⟩
abbrev i287 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 7),4⟩
abbrev i291 : Instr := ⟨.jcc .ne (26),2⟩
abbrev i293 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r11, disp := 48}),4⟩
abbrev i297 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 2),4⟩
abbrev i301 : Instr := ⟨.jcc .b (251),6⟩
abbrev i307 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r9),3⟩
abbrev i310 : Instr := ⟨.jcc .ne (7),2⟩
abbrev i312 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r11),3⟩
abbrev i315 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 48),4⟩
abbrev i319 : Instr := ⟨.mov .q (.reg .rax) (.reg .r10),3⟩
abbrev i322 : Instr := ⟨.bin .and .q (.reg .rax) (.imm 3),4⟩
abbrev i326 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 3),4⟩
abbrev i330 : Instr := ⟨.jcc .ne (26),2⟩
abbrev i332 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r11, disp := 48}),4⟩
abbrev i336 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 1),4⟩
abbrev i340 : Instr := ⟨.jcc .b (212),6⟩
abbrev i346 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r9),3⟩
abbrev i349 : Instr := ⟨.jcc .ne (7),2⟩
abbrev i351 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r11),3⟩
abbrev i354 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 48),4⟩
abbrev i358 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.imm 0),4⟩
abbrev i362 : Instr := ⟨.jcc .e (39),2⟩
abbrev i364 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i367 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 88}) (.reg .rax),4⟩
abbrev i371 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i375 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 96}) (.reg .rax),4⟩
abbrev i379 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}),4⟩
abbrev i383 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 104}) (.reg .rax),4⟩
abbrev i387 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}),4⟩
abbrev i391 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 112}) (.reg .rax),4⟩
abbrev i395 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 32}),4⟩
abbrev i399 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 120}) (.reg .rax),4⟩
abbrev i403 : Instr := ⟨.mov .q (.mem {base := some .r11}) (.reg .r10),3⟩
abbrev i406 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r11, disp := 48}),4⟩
abbrev i410 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 8}) (.reg .rax),4⟩
abbrev i414 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r11, disp := 56}),4⟩
abbrev i418 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 16}) (.reg .rax),4⟩
abbrev i422 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r11, disp := 64}),4⟩
abbrev i426 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 24}) (.reg .rax),4⟩
abbrev i430 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r11, disp := 72}),4⟩
abbrev i434 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 32}) (.reg .rax),4⟩
abbrev i438 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r11, disp := 80}),4⟩
abbrev i442 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 40}) (.reg .rax),4⟩
abbrev i446 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.imm 0),4⟩
abbrev i450 : Instr := ⟨.jcc .e (70),2⟩
abbrev i452 : Instr := ⟨.bin .sub .q (.reg .rdx) (.imm 1),4⟩
abbrev i456 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 48}) (.reg .rdx),4⟩
abbrev i460 (pr : Preset) : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr))),4⟩
abbrev i464 (pr : Preset) : Instr := ⟨.bin .and .q (.reg .rdx) (.imm (if pr = .mainnet then 8191 else 63)),7⟩
abbrev i471 : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 5),4⟩
abbrev i475 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i478 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 184}),7⟩
abbrev i485 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 56}) (.reg .rax),4⟩
abbrev i489 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 192}),7⟩
abbrev i496 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 64}) (.reg .rax),4⟩
abbrev i500 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 200}),7⟩
abbrev i507 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 72}) (.reg .rax),4⟩
abbrev i511 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 208}),7⟩
abbrev i518 : Instr := ⟨.mov .q (.mem {base := some .r11, disp := 80}) (.reg .rax),4⟩
abbrev i522 : Instr := ⟨.mov .q (.reg .rax) (.imm 0),7⟩
abbrev i529 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
abbrev i532 : Instr := ⟨.mov .q (.reg .rax) (.imm 0),7⟩
abbrev i539 : Instr := ⟨.ret,1⟩
abbrev i540 : Instr := ⟨.mov .q (.reg .rax) (.imm 2),7⟩
abbrev i547 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
abbrev i550 : Instr := ⟨.mov .q (.reg .rax) (.imm 0),7⟩
abbrev i557 : Instr := ⟨.ret,1⟩
abbrev i558 : Instr := ⟨.mov .q (.reg .rax) (.imm 4),7⟩
abbrev i565 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
abbrev i568 : Instr := ⟨.mov .q (.reg .rax) (.imm 0),7⟩
abbrev i575 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0,([0x48, 0x8b, 0x12] : List UInt8)),
   (3,i3,([0x48, 0x89, 0xd0] : List UInt8)),
   (6,i6,([0x48, 0x1, 0xd0] : List UInt8)),
   (9,i9,([0xf, 0x82, 0x1f, 0x2, 0x0, 0x0] : List UInt8)),
   (15,i15,([0x48, 0x1, 0xd0] : List UInt8)),
   (18,i18,([0xf, 0x82, 0x16, 0x2, 0x0, 0x0] : List UInt8)),
   (24,i24,([0x48, 0x8b, 0x36] : List UInt8)),
   (27,i27,([0x48, 0x1, 0xf6] : List UInt8)),
   (30,i30,([0xf, 0x82, 0xa, 0x2, 0x0, 0x0] : List UInt8)),
   (36,i36,([0x4c, 0x8b, 0x4f, 0x30] : List UInt8)),
   (40,i40 pr,([73, 193, 233, (if pr = .mainnet then 5 else 3)] : List UInt8)),
   (44,i44 pr,([73, 199, 195, 104, (if pr = .mainnet then 1 else 27), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (51,i51,([0x49, 0x1, 0xfb] : List UInt8)),
   (54,i54,([0x4d, 0x8b, 0x13] : List UInt8)),
   (57,i57,([0x49, 0xd1, 0xe2] : List UInt8)),
   (60,i60,([0x49, 0x83, 0xe2, 0xe] : List UInt8)),
   (64,i64,([0x48, 0xc7, 0xc2, 0x0, 0x0, 0x0, 0x0] : List UInt8)),
   (71,i71,([0x48, 0x39, 0xf0] : List UInt8)),
   (74,i74,([0x72, 0x32] : List UInt8)),
   (76,i76,([0x4c, 0x89, 0xca] : List UInt8)),
   (79,i79,([0x48, 0x83, 0xfa, 0x0] : List UInt8)),
   (83,i83,([0x74, 0x4] : List UInt8)),
   (85,i85,([0x48, 0x83, 0xea, 0x1] : List UInt8)),
   (89,i89,([0x48, 0x89, 0xd0] : List UInt8)),
   (92,i92 pr,([72, 193, 224, (if pr = .mainnet then 5 else 3)] : List UInt8)),
   (96,i96,([0x48, 0x3b, 0x47, 0x30] : List UInt8)),
   (100,i100,([0xf, 0x83, 0xb2, 0x1, 0x0, 0x0] : List UInt8)),
   (106,i106 pr,([72, 5, (if pr = .mainnet then 0 else 64), (if pr = .mainnet then 32 else 0), 0, 0] : List UInt8)),
   (112,i112,([0xf, 0x82, 0xb8, 0x1, 0x0, 0x0] : List UInt8)),
   (118,i118,([0x48, 0x83, 0xc2, 0x1] : List UInt8)),
   (122,i122,([0x49, 0x83, 0xca, 0x2] : List UInt8)),
   (126,i126,([0x48, 0x8b, 0x9] : List UInt8)),
   (129,i129,([0x48, 0x89, 0xc8] : List UInt8)),
   (132,i132,([0x48, 0x1, 0xc8] : List UInt8)),
   (135,i135,([0xf, 0x82, 0xa1, 0x1, 0x0, 0x0] : List UInt8)),
   (141,i141,([0x48, 0x1, 0xc8] : List UInt8)),
   (144,i144,([0xf, 0x82, 0x98, 0x1, 0x0, 0x0] : List UInt8)),
   (150,i150,([0x48, 0x39, 0xf0] : List UInt8)),
   (153,i153,([0x72, 0x28] : List UInt8)),
   (155,i155,([0x4c, 0x89, 0xca] : List UInt8)),
   (158,i158,([0x48, 0x89, 0xd0] : List UInt8)),
   (161,i161 pr,([72, 193, 224, (if pr = .mainnet then 5 else 3)] : List UInt8)),
   (165,i165,([0x48, 0x3b, 0x47, 0x30] : List UInt8)),
   (169,i169,([0xf, 0x83, 0x6d, 0x1, 0x0, 0x0] : List UInt8)),
   (175,i175 pr,([72, 5, (if pr = .mainnet then 0 else 64), (if pr = .mainnet then 32 else 0), 0, 0] : List UInt8)),
   (181,i181,([0xf, 0x82, 0x73, 0x1, 0x0, 0x0] : List UInt8)),
   (187,i187,([0x48, 0x83, 0xc2, 0x1] : List UInt8)),
   (191,i191,([0x49, 0x83, 0xca, 0x1] : List UInt8)),
   (195,i195,([0x48, 0xc7, 0xc6, 0x0, 0x0, 0x0, 0x0] : List UInt8)),
   (202,i202,([0x4c, 0x89, 0xd0] : List UInt8)),
   (205,i205,([0x48, 0x83, 0xe0, 0xe] : List UInt8)),
   (209,i209,([0x48, 0x83, 0xf8, 0xe] : List UInt8)),
   (213,i213,([0x75, 0x1a] : List UInt8)),
   (215,i215,([0x49, 0x8b, 0x4b, 0x8] : List UInt8)),
   (219,i219,([0x48, 0x83, 0xc1, 0x3] : List UInt8)),
   (223,i223,([0xf, 0x82, 0x49, 0x1, 0x0, 0x0] : List UInt8)),
   (229,i229,([0x4c, 0x39, 0xc9] : List UInt8)),
   (232,i232,([0x75, 0x7] : List UInt8)),
   (234,i234,([0x4c, 0x89, 0xde] : List UInt8)),
   (237,i237,([0x48, 0x83, 0xc6, 0x8] : List UInt8)),
   (241,i241,([0x4c, 0x89, 0xd0] : List UInt8)),
   (244,i244,([0x48, 0x83, 0xe0, 0x6] : List UInt8)),
   (248,i248,([0x48, 0x83, 0xf8, 0x6] : List UInt8)),
   (252,i252,([0x75, 0x1a] : List UInt8)),
   (254,i254,([0x49, 0x8b, 0x4b, 0x8] : List UInt8)),
   (258,i258,([0x48, 0x83, 0xc1, 0x2] : List UInt8)),
   (262,i262,([0xf, 0x82, 0x22, 0x1, 0x0, 0x0] : List UInt8)),
   (268,i268,([0x4c, 0x39, 0xc9] : List UInt8)),
   (271,i271,([0x75, 0x7] : List UInt8)),
   (273,i273,([0x4c, 0x89, 0xde] : List UInt8)),
   (276,i276,([0x48, 0x83, 0xc6, 0x8] : List UInt8)),
   (280,i280,([0x4c, 0x89, 0xd0] : List UInt8)),
   (283,i283,([0x48, 0x83, 0xe0, 0x7] : List UInt8)),
   (287,i287,([0x48, 0x83, 0xf8, 0x7] : List UInt8)),
   (291,i291,([0x75, 0x1a] : List UInt8)),
   (293,i293,([0x49, 0x8b, 0x4b, 0x30] : List UInt8)),
   (297,i297,([0x48, 0x83, 0xc1, 0x2] : List UInt8)),
   (301,i301,([0xf, 0x82, 0xfb, 0x0, 0x0, 0x0] : List UInt8)),
   (307,i307,([0x4c, 0x39, 0xc9] : List UInt8)),
   (310,i310,([0x75, 0x7] : List UInt8)),
   (312,i312,([0x4c, 0x89, 0xde] : List UInt8)),
   (315,i315,([0x48, 0x83, 0xc6, 0x30] : List UInt8)),
   (319,i319,([0x4c, 0x89, 0xd0] : List UInt8)),
   (322,i322,([0x48, 0x83, 0xe0, 0x3] : List UInt8)),
   (326,i326,([0x48, 0x83, 0xf8, 0x3] : List UInt8)),
   (330,i330,([0x75, 0x1a] : List UInt8)),
   (332,i332,([0x49, 0x8b, 0x4b, 0x30] : List UInt8)),
   (336,i336,([0x48, 0x83, 0xc1, 0x1] : List UInt8)),
   (340,i340,([0xf, 0x82, 0xd4, 0x0, 0x0, 0x0] : List UInt8)),
   (346,i346,([0x4c, 0x39, 0xc9] : List UInt8)),
   (349,i349,([0x75, 0x7] : List UInt8)),
   (351,i351,([0x4c, 0x89, 0xde] : List UInt8)),
   (354,i354,([0x48, 0x83, 0xc6, 0x30] : List UInt8)),
   (358,i358,([0x48, 0x83, 0xfe, 0x0] : List UInt8)),
   (362,i362,([0x74, 0x27] : List UInt8)),
   (364,i364,([0x48, 0x8b, 0x6] : List UInt8)),
   (367,i367,([0x49, 0x89, 0x43, 0x58] : List UInt8)),
   (371,i371,([0x48, 0x8b, 0x46, 0x8] : List UInt8)),
   (375,i375,([0x49, 0x89, 0x43, 0x60] : List UInt8)),
   (379,i379,([0x48, 0x8b, 0x46, 0x10] : List UInt8)),
   (383,i383,([0x49, 0x89, 0x43, 0x68] : List UInt8)),
   (387,i387,([0x48, 0x8b, 0x46, 0x18] : List UInt8)),
   (391,i391,([0x49, 0x89, 0x43, 0x70] : List UInt8)),
   (395,i395,([0x48, 0x8b, 0x46, 0x20] : List UInt8)),
   (399,i399,([0x49, 0x89, 0x43, 0x78] : List UInt8)),
   (403,i403,([0x4d, 0x89, 0x13] : List UInt8)),
   (406,i406,([0x49, 0x8b, 0x43, 0x30] : List UInt8)),
   (410,i410,([0x49, 0x89, 0x43, 0x8] : List UInt8)),
   (414,i414,([0x49, 0x8b, 0x43, 0x38] : List UInt8)),
   (418,i418,([0x49, 0x89, 0x43, 0x10] : List UInt8)),
   (422,i422,([0x49, 0x8b, 0x43, 0x40] : List UInt8)),
   (426,i426,([0x49, 0x89, 0x43, 0x18] : List UInt8)),
   (430,i430,([0x49, 0x8b, 0x43, 0x48] : List UInt8)),
   (434,i434,([0x49, 0x89, 0x43, 0x20] : List UInt8)),
   (438,i438,([0x49, 0x8b, 0x43, 0x50] : List UInt8)),
   (442,i442,([0x49, 0x89, 0x43, 0x28] : List UInt8)),
   (446,i446,([0x48, 0x83, 0xfa, 0x0] : List UInt8)),
   (450,i450,([0x74, 0x46] : List UInt8)),
   (452,i452,([0x48, 0x83, 0xea, 0x1] : List UInt8)),
   (456,i456,([0x49, 0x89, 0x53, 0x30] : List UInt8)),
   (460,i460 pr,([72, 193, 226, (if pr = .mainnet then 5 else 3)] : List UInt8)),
   (464,i464 pr,([72, 129, 226, (if pr = .mainnet then 255 else 63), (if pr = .mainnet then 31 else 0), 0, 0] : List UInt8)),
   (471,i471,([0x48, 0xc1, 0xe2, 0x5] : List UInt8)),
   (475,i475,([0x48, 0x1, 0xfa] : List UInt8)),
   (478,i478,([0x48, 0x8b, 0x82, 0xb8, 0x0, 0x0, 0x0] : List UInt8)),
   (485,i485,([0x49, 0x89, 0x43, 0x38] : List UInt8)),
   (489,i489,([0x48, 0x8b, 0x82, 0xc0, 0x0, 0x0, 0x0] : List UInt8)),
   (496,i496,([0x49, 0x89, 0x43, 0x40] : List UInt8)),
   (500,i500,([0x48, 0x8b, 0x82, 0xc8, 0x0, 0x0, 0x0] : List UInt8)),
   (507,i507,([0x49, 0x89, 0x43, 0x48] : List UInt8)),
   (511,i511,([0x48, 0x8b, 0x82, 0xd0, 0x0, 0x0, 0x0] : List UInt8)),
   (518,i518,([0x49, 0x89, 0x43, 0x50] : List UInt8)),
   (522,i522,([0x48, 0xc7, 0xc0, 0x0, 0x0, 0x0, 0x0] : List UInt8)),
   (529,i529,([0x49, 0x89, 0x0] : List UInt8)),
   (532,i532,([0x48, 0xc7, 0xc0, 0x0, 0x0, 0x0, 0x0] : List UInt8)),
   (539,i539,([0xc3] : List UInt8)),
   (540,i540,([0x48, 0xc7, 0xc0, 0x2, 0x0, 0x0, 0x0] : List UInt8)),
   (547,i547,([0x49, 0x89, 0x0] : List UInt8)),
   (550,i550,([0x48, 0xc7, 0xc0, 0x0, 0x0, 0x0, 0x0] : List UInt8)),
   (557,i557,([0xc3] : List UInt8)),
   (558,i558,([0x48, 0xc7, 0xc0, 0x4, 0x0, 0x0, 0x0] : List UInt8)),
   (565,i565,([0x49, 0x89, 0x0] : List UInt8)),
   (568,i568,([0x48, 0xc7, 0xc0, 0x0, 0x0, 0x0, 0x0] : List UInt8)),
   (575,i575,([0xc3] : List UInt8))]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 576 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
