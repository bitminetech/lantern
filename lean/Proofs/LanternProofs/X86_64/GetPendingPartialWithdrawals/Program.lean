import LanternReference.GetPendingPartialWithdrawals
import LanternModels.X86_64.lantern_get_pending_partial_withdrawalsImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Mode → ByteArray
  | .modern => lantern_get_pending_partial_withdrawals.bytes0
  | .gloas => lantern_get_pending_partial_withdrawals.bytes1
  | .modernMin => lantern_get_pending_partial_withdrawals.bytes2
  | .gloasMin => lantern_get_pending_partial_withdrawals.bytes3

abbrev i0 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i3 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (if pr.preset = .mainnet then 800 else 224)),6⟩
abbrev i9 : Instr := ⟨.jcc .b 444,6⟩
abbrev i15 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 16}),4⟩
abbrev i19 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (if pr.preset = .mainnet then 15 else 3)),4⟩
abbrev i23 : Instr := ⟨.jcc .a 436,6⟩
abbrev i29 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i32 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
abbrev i35 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.imm 0),8⟩
abbrev i43 (pr : Mode) : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 16}) (.imm (if pr.preset = .mainnet then 792 else 216)),8⟩
abbrev i51 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 24}) (.imm 24),8⟩
abbrev i59 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 32}) (.imm 0),8⟩
abbrev i67 (pr : Mode) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := (match pr with | .modern => 2736840 | .gloas => 2736856 | .modernMin => 10440 | .gloasMin => 10456)}),7⟩
abbrev i74 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi),3⟩
abbrev i77 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 8}),4⟩
abbrev i81 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := (match pr with | .modern => 2736848 | .gloas => 2736864 | .modernMin => 10448 | .gloasMin => 10464)}),7⟩
abbrev i88 : Instr := ⟨.jcc .ae 362,6⟩
abbrev i94 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i98 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (if pr.preset = .mainnet then 8 else 2)),4⟩
abbrev i102 : Instr := ⟨.jcc .ae 348,6⟩
abbrev i108 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdx, disp := 16}),4⟩
abbrev i112 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r10),3⟩
abbrev i115 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (if pr.preset = .mainnet then 15 else 3)),4⟩
abbrev i119 : Instr := ⟨.jcc .ae 331,6⟩
abbrev i125 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i129 (pr : Mode) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr.preset))),4⟩
abbrev i133 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r9, disp := 16}),4⟩
abbrev i137 : Instr := ⟨.jcc .b 313,6⟩
abbrev i143 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r9}),3⟩
abbrev i146 (pr : Mode) : Instr := ⟨.bin .cmp .q (.reg .r11) (.mem {base := some .rdi, disp := (if pr.preset = .mainnet then 524592 else 4400)}),7⟩
abbrev i153 : Instr := ⟨.jcc .ae 312,6⟩
abbrev i159 : Instr := ⟨.bin .xor .d (.reg .rsi) (.reg .rsi),2⟩
abbrev i161 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rdx),3⟩
abbrev i164 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i167 : Instr := ⟨.jcc .e 32,2⟩
abbrev i169 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 32}),4⟩
abbrev i173 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11),3⟩
abbrev i176 : Instr := ⟨.jcc .ne 13,2⟩
abbrev i178 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 64}),4⟩
abbrev i182 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rax),3⟩
abbrev i185 : Instr := ⟨.jcc .b 286,6⟩
abbrev i191 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 48),4⟩
abbrev i195 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i199 : Instr := ⟨.jmp (.rel (-37)),2⟩
abbrev i201 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i205 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r8),3⟩
abbrev i208 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i211 : Instr := ⟨.jcc .e 32,2⟩
abbrev i213 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 48}),4⟩
abbrev i217 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11),3⟩
abbrev i220 : Instr := ⟨.jcc .ne 13,2⟩
abbrev i222 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 80}),4⟩
abbrev i226 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rax),3⟩
abbrev i229 : Instr := ⟨.jcc .b 242,6⟩
abbrev i235 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 48),4⟩
abbrev i239 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i243 : Instr := ⟨.jmp (.rel (-37)),2⟩
abbrev i245 (pr : Mode) : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := (if pr.preset = .mainnet then 524600 else 4408)}),7⟩
abbrev i252 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i255 : Instr := ⟨.mov .q (.reg .rax) (.reg .r11),3⟩
abbrev i258 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 3),4⟩
abbrev i262 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rax),3⟩
abbrev i265 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i268 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rsi),3⟩
abbrev i271 : Instr := ⟨.jcc .b 200,6⟩
abbrev i277 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rsi),3⟩
abbrev i280 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rax),3⟩
abbrev i283 (pr : Mode) : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := (if pr.preset = .mainnet then 524584 else 4392)}),7⟩
abbrev i290 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i293 : Instr := ⟨.mov .q (.reg .rax) (.reg .r11),3⟩
abbrev i296 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 7),4⟩
abbrev i300 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rax),3⟩
abbrev i303 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 112}),4⟩
abbrev i307 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 18446744073709551615),4⟩
abbrev i311 : Instr := ⟨.jcc .ne 122,2⟩
abbrev i313 : Instr := ⟨.mov .q (.reg .r10) (.imm 32000000000),10⟩
abbrev i323 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 80}),4⟩
abbrev i327 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r10),3⟩
abbrev i330 : Instr := ⟨.jcc .b 103,2⟩
abbrev i332 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .rsi),3⟩
abbrev i335 : Instr := ⟨.jcc .ae 98,2⟩
abbrev i337 : Instr := ⟨.bin .sub .q (.reg .rsi) (.reg .r10),3⟩
abbrev i340 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 8}),4⟩
abbrev i344 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rsi),3⟩
abbrev i347 : Instr := ⟨.jcc .ae 3,2⟩
abbrev i349 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rax),3⟩
abbrev i352 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i356 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 4),4⟩
abbrev i360 : Instr := ⟨.mov .q (.reg .r10) (.reg .r8),3⟩
abbrev i363 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rax),3⟩
abbrev i366 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rax),3⟩
abbrev i369 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rax),3⟩
abbrev i372 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8}),3⟩
abbrev i375 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 18446744073709551615),4⟩
abbrev i379 : Instr := ⟨.jcc .e 96,2⟩
abbrev i381 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 40}) (.reg .rax),4⟩
abbrev i385 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩
abbrev i389 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
abbrev i392 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 48}) (.reg .r11),4⟩
abbrev i396 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 80}) (.reg .rsi),4⟩
abbrev i400 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 60}),4⟩
abbrev i404 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 56}) (.reg .rax),4⟩
abbrev i408 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 68}),4⟩
abbrev i412 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 64}) (.reg .rax),4⟩
abbrev i416 : Instr := ⟨.mov .d (.reg .rax) (.mem {base := some .rcx, disp := 76}),3⟩
abbrev i419 : Instr := ⟨.mov .q (.mem {base := some .r10, disp := 72}) (.reg .rax),4⟩
abbrev i423 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i427 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩
abbrev i431 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 32}) (.reg .rax),4⟩
abbrev i435 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 24),4⟩
abbrev i439 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 8}),4⟩
abbrev i443 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩
abbrev i447 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.reg .rax),4⟩
abbrev i451 : Instr := ⟨.jmp (.rel (-379)),5⟩
abbrev i456 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i458 : Instr := ⟨.ret,1⟩
abbrev i459 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i464 : Instr := ⟨.ret,1⟩
abbrev i465 : Instr := ⟨.mov .d (.reg .rax) (.imm 13),5⟩
abbrev i470 : Instr := ⟨.ret,1⟩
abbrev i471 : Instr := ⟨.mov .d (.reg .rax) (.imm 31),5⟩
abbrev i476 : Instr := ⟨.ret,1⟩
abbrev i477 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩
abbrev i482 : Instr := ⟨.ret,1⟩

def program (pr : Mode) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x8b, 0x1]),
   (3,i3 pr,[72, 61, (if pr.preset = .mainnet then 32 else 224), (if pr.preset = .mainnet then 3 else 0), 0, 0]),
   (9,i9,[0xf, 0x82, 0xbc, 0x1, 0x0, 0x0]),
   (15,i15,[0x48, 0x8b, 0x42, 0x10]),
   (19,i19 pr,[72, 131, 248, (if pr.preset = .mainnet then 15 else 3)]),
   (23,i23,[0xf, 0x87, 0xb4, 0x1, 0x0, 0x0]),
   (29,i29,[0x48, 0x8b, 0x6]),
   (32,i32,[0x49, 0x89, 0x0]),
   (35,i35,[0x49, 0xc7, 0x40, 0x8, 0x0, 0x0, 0x0, 0x0]),
   (43,i43 pr,[73, 199, 64, 16, (if pr.preset = .mainnet then 24 else 216), (if pr.preset = .mainnet then 3 else 0), 0, 0]),
   (51,i51,[0x49, 0xc7, 0x40, 0x18, 0x18, 0x0, 0x0, 0x0]),
   (59,i59,[0x49, 0xc7, 0x40, 0x20, 0x0, 0x0, 0x0, 0x0]),
   (67,i67 pr,[76, 139, 143, (match pr with | .modern => 200 | .gloas => 216 | .modernMin => 200 | .gloasMin => 216), (if pr.preset = .mainnet then 194 else 40), (if pr.preset = .mainnet then 41 else 0), 0]),
   (74,i74,[0x49, 0x1, 0xf9]),
   (77,i77,[0x49, 0x8b, 0x40, 0x8]),
   (81,i81 pr,[72, 59, 135, (match pr with | .modern => 208 | .gloas => 224 | .modernMin => 208 | .gloasMin => 224), (if pr.preset = .mainnet then 194 else 40), (if pr.preset = .mainnet then 41 else 0), 0]),
   (88,i88,[0xf, 0x83, 0x6a, 0x1, 0x0, 0x0]),
   (94,i94,[0x49, 0x8b, 0x40, 0x20]),
   (98,i98 pr,[72, 131, 248, (if pr.preset = .mainnet then 8 else 2)]),
   (102,i102,[0xf, 0x83, 0x5c, 0x1, 0x0, 0x0]),
   (108,i108,[0x4c, 0x8b, 0x52, 0x10]),
   (112,i112,[0x4c, 0x1, 0xd0]),
   (115,i115 pr,[72, 131, 248, (if pr.preset = .mainnet then 15 else 3)]),
   (119,i119,[0xf, 0x83, 0x4b, 0x1, 0x0, 0x0]),
   (125,i125,[0x48, 0x8b, 0x47, 0x30]),
   (129,i129 pr,[72, 193, 232, (if pr.preset = .mainnet then 5 else 3)]),
   (133,i133,[0x49, 0x3b, 0x41, 0x10]),
   (137,i137,[0xf, 0x82, 0x39, 0x1, 0x0, 0x0]),
   (143,i143,[0x4d, 0x8b, 0x19]),
   (146,i146 pr,[76, 59, 159, 48, (if pr.preset = .mainnet then 1 else 17), (if pr.preset = .mainnet then 8 else 0), 0]),
   (153,i153,[0xf, 0x83, 0x38, 0x1, 0x0, 0x0]),
   (159,i159,[0x31, 0xf6]),
   (161,i161,[0x48, 0x89, 0xd1]),
   (164,i164,[0x4d, 0x85, 0xd2]),
   (167,i167,[0x74, 0x20]),
   (169,i169,[0x48, 0x8b, 0x41, 0x20]),
   (173,i173,[0x4c, 0x39, 0xd8]),
   (176,i176,[0x75, 0xd]),
   (178,i178,[0x48, 0x8b, 0x41, 0x40]),
   (182,i182,[0x48, 0x1, 0xc6]),
   (185,i185,[0xf, 0x82, 0x1e, 0x1, 0x0, 0x0]),
   (191,i191,[0x48, 0x83, 0xc1, 0x30]),
   (195,i195,[0x49, 0x83, 0xea, 0x1]),
   (199,i199,[0xeb, 0xdb]),
   (201,i201,[0x4d, 0x8b, 0x50, 0x20]),
   (205,i205,[0x4c, 0x89, 0xc1]),
   (208,i208,[0x4d, 0x85, 0xd2]),
   (211,i211,[0x74, 0x20]),
   (213,i213,[0x48, 0x8b, 0x41, 0x30]),
   (217,i217,[0x4c, 0x39, 0xd8]),
   (220,i220,[0x75, 0xd]),
   (222,i222,[0x48, 0x8b, 0x41, 0x50]),
   (226,i226,[0x48, 0x1, 0xc6]),
   (229,i229,[0xf, 0x82, 0xf2, 0x0, 0x0, 0x0]),
   (235,i235,[0x48, 0x83, 0xc1, 0x30]),
   (239,i239,[0x49, 0x83, 0xea, 0x1]),
   (243,i243,[0xeb, 0xdb]),
   (245,i245 pr,[72, 139, 143, 56, (if pr.preset = .mainnet then 1 else 17), (if pr.preset = .mainnet then 8 else 0), 0]),
   (252,i252,[0x48, 0x1, 0xf9]),
   (255,i255,[0x4c, 0x89, 0xd8]),
   (258,i258,[0x48, 0xc1, 0xe0, 0x3]),
   (262,i262,[0x48, 0x1, 0xc1]),
   (265,i265,[0x48, 0x8b, 0x1]),
   (268,i268,[0x48, 0x39, 0xf0]),
   (271,i271,[0xf, 0x82, 0xc8, 0x0, 0x0, 0x0]),
   (277,i277,[0x48, 0x29, 0xf0]),
   (280,i280,[0x48, 0x89, 0xc6]),
   (283,i283 pr,[72, 139, 143, 40, (if pr.preset = .mainnet then 1 else 17), (if pr.preset = .mainnet then 8 else 0), 0]),
   (290,i290,[0x48, 0x1, 0xf9]),
   (293,i293,[0x4c, 0x89, 0xd8]),
   (296,i296,[0x48, 0xc1, 0xe0, 0x7]),
   (300,i300,[0x48, 0x1, 0xc1]),
   (303,i303,[0x48, 0x8b, 0x41, 0x70]),
   (307,i307,[0x48, 0x83, 0xf8, 0xff]),
   (311,i311,[0x75, 0x7a]),
   (313,i313,[0x49, 0xba, 0x0, 0x40, 0x59, 0x73, 0x7, 0x0, 0x0, 0x0]),
   (323,i323,[0x48, 0x8b, 0x41, 0x50]),
   (327,i327,[0x4c, 0x39, 0xd0]),
   (330,i330,[0x72, 0x67]),
   (332,i332,[0x49, 0x39, 0xf2]),
   (335,i335,[0x73, 0x62]),
   (337,i337,[0x4c, 0x29, 0xd6]),
   (340,i340,[0x49, 0x8b, 0x41, 0x8]),
   (344,i344,[0x48, 0x39, 0xf0]),
   (347,i347,[0x73, 0x3]),
   (349,i349,[0x48, 0x89, 0xc6]),
   (352,i352,[0x49, 0x8b, 0x40, 0x20]),
   (356,i356,[0x48, 0xc1, 0xe0, 0x4]),
   (360,i360,[0x4d, 0x89, 0xc2]),
   (363,i363,[0x49, 0x1, 0xc2]),
   (366,i366,[0x48, 0x1, 0xc0]),
   (369,i369,[0x49, 0x1, 0xc2]),
   (372,i372,[0x49, 0x8b, 0x0]),
   (375,i375,[0x48, 0x83, 0xf8, 0xff]),
   (379,i379,[0x74, 0x60]),
   (381,i381,[0x49, 0x89, 0x42, 0x28]),
   (385,i385,[0x48, 0x83, 0xc0, 0x1]),
   (389,i389,[0x49, 0x89, 0x0]),
   (392,i392,[0x4d, 0x89, 0x5a, 0x30]),
   (396,i396,[0x49, 0x89, 0x72, 0x50]),
   (400,i400,[0x48, 0x8b, 0x41, 0x3c]),
   (404,i404,[0x49, 0x89, 0x42, 0x38]),
   (408,i408,[0x48, 0x8b, 0x41, 0x44]),
   (412,i412,[0x49, 0x89, 0x42, 0x40]),
   (416,i416,[0x8b, 0x41, 0x4c]),
   (419,i419,[0x49, 0x89, 0x42, 0x48]),
   (423,i423,[0x49, 0x8b, 0x40, 0x20]),
   (427,i427,[0x48, 0x83, 0xc0, 0x1]),
   (431,i431,[0x49, 0x89, 0x40, 0x20]),
   (435,i435,[0x49, 0x83, 0xc1, 0x18]),
   (439,i439,[0x49, 0x8b, 0x40, 0x8]),
   (443,i443,[0x48, 0x83, 0xc0, 0x1]),
   (447,i447,[0x49, 0x89, 0x40, 0x8]),
   (451,i451,[0xe9, 0x85, 0xfe, 0xff, 0xff]),
   (456,i456,[0x31, 0xc0]),
   (458,i458,[0xc3]),
   (459,i459,[0xb8, 0x1, 0x0, 0x0, 0x0]),
   (464,i464,[0xc3]),
   (465,i465,[0xb8, 0xd, 0x0, 0x0, 0x0]),
   (470,i470,[0xc3]),
   (471,i471,[0xb8, 0x1f, 0x0, 0x0, 0x0]),
   (476,i476,[0xc3]),
   (477,i477,[0xb8, 0x4, 0x0, 0x0, 0x0]),
   (482,i482,[0xc3])]

theorem encodingMatches (pr : Mode) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Mode) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Mode) : (imageBytes pr).size = 483 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
