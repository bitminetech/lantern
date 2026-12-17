import LanternProofs.X86_64.lantern_seen_size.Tail
import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.ValidateMergeBlock
import LanternModels.X86_64.lantern_validate_merge_blockImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_validate_merge_block

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ValidateMergeBlock Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Proofs.ValidateMergeBlock
open lantern_db_size (put next movMemStep movImmStep successStep)

abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def imageBytes : Shape → ByteArray
  | .mainnet => lantern_validate_merge_block.bytes0
  | .minimal => lantern_validate_merge_block.bytes1
def lengthOf (_ : Shape) := 474
abbrev stepBound (_ : Memory) (_ : Args) : Nat := 92

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec



private abbrev i0 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi,disp := 88}),4⟩
private abbrev i4 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi),3⟩
private abbrev i7 (p : Shape) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r8,disp := addr (payloadField p)}),7⟩
private abbrev i14 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r9),3⟩
private abbrev i17 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rcx,disp := 984}),7⟩
private abbrev i24 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9),3⟩
private abbrev i27 : Instr := ⟨.jcc .ne 354,6⟩
private abbrev i33 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rcx,disp := 992}),7⟩
private abbrev i40 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9),3⟩
private abbrev i43 : Instr := ⟨.jcc .ne 338,6⟩
private abbrev i49 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rcx,disp := 1000}),7⟩
private abbrev i56 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9),3⟩
private abbrev i59 : Instr := ⟨.jcc .ne 322,6⟩
private abbrev i65 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rcx,disp := 1008}),7⟩
private abbrev i72 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9),3⟩
private abbrev i75 : Instr := ⟨.jcc .ne 306,6⟩
private abbrev i81 : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi),3⟩
private abbrev i84 : Instr := ⟨.jcc .e 291,6⟩
private abbrev i90 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
private abbrev i93 : Instr := ⟨.jcc .e 282,6⟩
private abbrev i99 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r8,disp := 8}),4⟩
private abbrev i103 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi,disp := 0}),3⟩
private abbrev i106 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i109 : Instr := ⟨.jcc .ne 266,6⟩
private abbrev i115 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r8,disp := 16}),4⟩
private abbrev i119 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi,disp := 8}),4⟩
private abbrev i123 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i126 : Instr := ⟨.jcc .ne 249,6⟩
private abbrev i132 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r8,disp := 24}),4⟩
private abbrev i136 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi,disp := 16}),4⟩
private abbrev i140 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i143 : Instr := ⟨.jcc .ne 232,6⟩
private abbrev i149 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r8,disp := 32}),4⟩
private abbrev i153 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi,disp := 24}),4⟩
private abbrev i157 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i160 : Instr := ⟨.jcc .ne 215,6⟩
private abbrev i166 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi,disp := 32}),4⟩
private abbrev i170 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdx,disp := 0}),3⟩
private abbrev i173 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i176 : Instr := ⟨.jcc .ne 199,6⟩
private abbrev i182 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi,disp := 40}),4⟩
private abbrev i186 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdx,disp := 8}),4⟩
private abbrev i190 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i193 : Instr := ⟨.jcc .ne 182,6⟩
private abbrev i199 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi,disp := 48}),4⟩
private abbrev i203 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdx,disp := 16}),4⟩
private abbrev i207 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i210 : Instr := ⟨.jcc .ne 165,6⟩
private abbrev i216 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi,disp := 56}),4⟩
private abbrev i220 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdx,disp := 24}),4⟩
private abbrev i224 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i227 : Instr := ⟨.jcc .ne 148,6⟩
private abbrev i233 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi,disp := 88}),4⟩
private abbrev i237 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 976}),7⟩
private abbrev i244 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i247 : Instr := ⟨.jcc .b 128,6⟩
private abbrev i253 : Instr := ⟨.jcc .ne 52,2⟩
private abbrev i255 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi,disp := 80}),4⟩
private abbrev i259 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 968}),7⟩
private abbrev i266 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i269 : Instr := ⟨.jcc .b 110,2⟩
private abbrev i271 : Instr := ⟨.jcc .ne 34,2⟩
private abbrev i273 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi,disp := 72}),4⟩
private abbrev i277 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 960}),7⟩
private abbrev i284 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i287 : Instr := ⟨.jcc .b 92,2⟩
private abbrev i289 : Instr := ⟨.jcc .ne 16,2⟩
private abbrev i291 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi,disp := 64}),4⟩
private abbrev i295 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 952}),7⟩
private abbrev i302 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i305 : Instr := ⟨.jcc .b 74,2⟩
private abbrev i307 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdx,disp := 88}),4⟩
private abbrev i311 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 976}),7⟩
private abbrev i318 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i321 : Instr := ⟨.jcc .b 144,6⟩
private abbrev i327 : Instr := ⟨.jcc .ne 52,2⟩
private abbrev i329 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdx,disp := 80}),4⟩
private abbrev i333 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 968}),7⟩
private abbrev i340 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i343 : Instr := ⟨.jcc .b 126,2⟩
private abbrev i345 : Instr := ⟨.jcc .ne 34,2⟩
private abbrev i347 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdx,disp := 72}),4⟩
private abbrev i351 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 960}),7⟩
private abbrev i358 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i361 : Instr := ⟨.jcc .b 108,2⟩
private abbrev i363 : Instr := ⟨.jcc .ne 16,2⟩
private abbrev i365 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdx,disp := 64}),4⟩
private abbrev i369 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 952}),7⟩
private abbrev i376 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i379 : Instr := ⟨.jcc .b 90,2⟩
private abbrev i381 : Instr := lantern_seen_size.imm32 .rax 47
private abbrev i386 : Instr := returnInstr
private abbrev i387 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi,disp := 8}),4⟩
private abbrev i391 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 (if p = .mainnet then 5 else 3)),4⟩
private abbrev i395 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 1016}),7⟩
private abbrev i402 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i405 : Instr := ⟨.jcc .b 18446744073709551590,2⟩
private abbrev i407 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r8,disp := 8}),4⟩
private abbrev i411 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 984}),7⟩
private abbrev i418 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i421 : Instr := ⟨.jcc .ne 18446744073709551574,2⟩
private abbrev i423 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r8,disp := 16}),4⟩
private abbrev i427 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 992}),7⟩
private abbrev i434 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i437 : Instr := ⟨.jcc .ne 18446744073709551558,2⟩
private abbrev i439 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r8,disp := 24}),4⟩
private abbrev i443 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 1000}),7⟩
private abbrev i450 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i453 : Instr := ⟨.jcc .ne 18446744073709551542,2⟩
private abbrev i455 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r8,disp := 32}),4⟩
private abbrev i459 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rcx,disp := 1008}),7⟩
private abbrev i466 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
private abbrev i469 : Instr := ⟨.jcc .ne 18446744073709551526,2⟩
private abbrev i471 : Instr := zeroStatus
private abbrev i473 : Instr := returnInstr

def program (p : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x4c, 0x8b, 0x47, 0x58]),
   (4,i4,[0x49, 0x1, 0xf8]),
   (7,(i7 p),[0x4d, 0x8b, 0x88, if p = .mainnet then 0xc0 else 0x88, 0x1, 0x0, 0x0]),
   (14,i14,[0x4d, 0x1, 0xc8]),
   (17,i17,[0x4c, 0x8b, 0x89, 0xd8, 0x3, 0x0, 0x0]),
   (24,i24,[0x4d, 0x85, 0xc9]),
   (27,i27,[0xf, 0x85, 0x62, 0x1, 0x0, 0x0]),
   (33,i33,[0x4c, 0x8b, 0x89, 0xe0, 0x3, 0x0, 0x0]),
   (40,i40,[0x4d, 0x85, 0xc9]),
   (43,i43,[0xf, 0x85, 0x52, 0x1, 0x0, 0x0]),
   (49,i49,[0x4c, 0x8b, 0x89, 0xe8, 0x3, 0x0, 0x0]),
   (56,i56,[0x4d, 0x85, 0xc9]),
   (59,i59,[0xf, 0x85, 0x42, 0x1, 0x0, 0x0]),
   (65,i65,[0x4c, 0x8b, 0x89, 0xf0, 0x3, 0x0, 0x0]),
   (72,i72,[0x4d, 0x85, 0xc9]),
   (75,i75,[0xf, 0x85, 0x32, 0x1, 0x0, 0x0]),
   (81,i81,[0x48, 0x85, 0xf6]),
   (84,i84,[0xf, 0x84, 0x23, 0x1, 0x0, 0x0]),
   (90,i90,[0x48, 0x85, 0xd2]),
   (93,i93,[0xf, 0x84, 0x1a, 0x1, 0x0, 0x0]),
   (99,i99,[0x4d, 0x8b, 0x48, 0x8]),
   (103,i103,[0x4c, 0x8b, 0x16]),
   (106,i106,[0x4d, 0x39, 0xd1]),
   (109,i109,[0xf, 0x85, 0xa, 0x1, 0x0, 0x0]),
   (115,i115,[0x4d, 0x8b, 0x48, 0x10]),
   (119,i119,[0x4c, 0x8b, 0x56, 0x8]),
   (123,i123,[0x4d, 0x39, 0xd1]),
   (126,i126,[0xf, 0x85, 0xf9, 0x0, 0x0, 0x0]),
   (132,i132,[0x4d, 0x8b, 0x48, 0x18]),
   (136,i136,[0x4c, 0x8b, 0x56, 0x10]),
   (140,i140,[0x4d, 0x39, 0xd1]),
   (143,i143,[0xf, 0x85, 0xe8, 0x0, 0x0, 0x0]),
   (149,i149,[0x4d, 0x8b, 0x48, 0x20]),
   (153,i153,[0x4c, 0x8b, 0x56, 0x18]),
   (157,i157,[0x4d, 0x39, 0xd1]),
   (160,i160,[0xf, 0x85, 0xd7, 0x0, 0x0, 0x0]),
   (166,i166,[0x4c, 0x8b, 0x4e, 0x20]),
   (170,i170,[0x4c, 0x8b, 0x12]),
   (173,i173,[0x4d, 0x39, 0xd1]),
   (176,i176,[0xf, 0x85, 0xc7, 0x0, 0x0, 0x0]),
   (182,i182,[0x4c, 0x8b, 0x4e, 0x28]),
   (186,i186,[0x4c, 0x8b, 0x52, 0x8]),
   (190,i190,[0x4d, 0x39, 0xd1]),
   (193,i193,[0xf, 0x85, 0xb6, 0x0, 0x0, 0x0]),
   (199,i199,[0x4c, 0x8b, 0x4e, 0x30]),
   (203,i203,[0x4c, 0x8b, 0x52, 0x10]),
   (207,i207,[0x4d, 0x39, 0xd1]),
   (210,i210,[0xf, 0x85, 0xa5, 0x0, 0x0, 0x0]),
   (216,i216,[0x4c, 0x8b, 0x4e, 0x38]),
   (220,i220,[0x4c, 0x8b, 0x52, 0x18]),
   (224,i224,[0x4d, 0x39, 0xd1]),
   (227,i227,[0xf, 0x85, 0x94, 0x0, 0x0, 0x0]),
   (233,i233,[0x4c, 0x8b, 0x4e, 0x58]),
   (237,i237,[0x4c, 0x8b, 0x91, 0xd0, 0x3, 0x0, 0x0]),
   (244,i244,[0x4d, 0x39, 0xd1]),
   (247,i247,[0xf, 0x82, 0x80, 0x0, 0x0, 0x0]),
   (253,i253,[0x75, 0x34]),
   (255,i255,[0x4c, 0x8b, 0x4e, 0x50]),
   (259,i259,[0x4c, 0x8b, 0x91, 0xc8, 0x3, 0x0, 0x0]),
   (266,i266,[0x4d, 0x39, 0xd1]),
   (269,i269,[0x72, 0x6e]),
   (271,i271,[0x75, 0x22]),
   (273,i273,[0x4c, 0x8b, 0x4e, 0x48]),
   (277,i277,[0x4c, 0x8b, 0x91, 0xc0, 0x3, 0x0, 0x0]),
   (284,i284,[0x4d, 0x39, 0xd1]),
   (287,i287,[0x72, 0x5c]),
   (289,i289,[0x75, 0x10]),
   (291,i291,[0x4c, 0x8b, 0x4e, 0x40]),
   (295,i295,[0x4c, 0x8b, 0x91, 0xb8, 0x3, 0x0, 0x0]),
   (302,i302,[0x4d, 0x39, 0xd1]),
   (305,i305,[0x72, 0x4a]),
   (307,i307,[0x4c, 0x8b, 0x4a, 0x58]),
   (311,i311,[0x4c, 0x8b, 0x91, 0xd0, 0x3, 0x0, 0x0]),
   (318,i318,[0x4d, 0x39, 0xd1]),
   (321,i321,[0xf, 0x82, 0x90, 0x0, 0x0, 0x0]),
   (327,i327,[0x75, 0x34]),
   (329,i329,[0x4c, 0x8b, 0x4a, 0x50]),
   (333,i333,[0x4c, 0x8b, 0x91, 0xc8, 0x3, 0x0, 0x0]),
   (340,i340,[0x4d, 0x39, 0xd1]),
   (343,i343,[0x72, 0x7e]),
   (345,i345,[0x75, 0x22]),
   (347,i347,[0x4c, 0x8b, 0x4a, 0x48]),
   (351,i351,[0x4c, 0x8b, 0x91, 0xc0, 0x3, 0x0, 0x0]),
   (358,i358,[0x4d, 0x39, 0xd1]),
   (361,i361,[0x72, 0x6c]),
   (363,i363,[0x75, 0x10]),
   (365,i365,[0x4c, 0x8b, 0x4a, 0x40]),
   (369,i369,[0x4c, 0x8b, 0x91, 0xb8, 0x3, 0x0, 0x0]),
   (376,i376,[0x4d, 0x39, 0xd1]),
   (379,i379,[0x72, 0x5a]),
   (381,i381,[0xb8, 0x2f, 0x0, 0x0, 0x0]),
   (386,i386,[0xc3]),
   (387,i387,[0x4c, 0x8b, 0x4f, 0x8]),
   (391,(i391 p),[0x49, 0xc1, 0xe9, if p = .mainnet then 0x5 else 0x3]),
   (395,i395,[0x4c, 0x8b, 0x91, 0xf8, 0x3, 0x0, 0x0]),
   (402,i402,[0x4d, 0x39, 0xd1]),
   (405,i405,[0x72, 0xe6]),
   (407,i407,[0x4d, 0x8b, 0x48, 0x8]),
   (411,i411,[0x4c, 0x8b, 0x91, 0xd8, 0x3, 0x0, 0x0]),
   (418,i418,[0x4d, 0x39, 0xd1]),
   (421,i421,[0x75, 0xd6]),
   (423,i423,[0x4d, 0x8b, 0x48, 0x10]),
   (427,i427,[0x4c, 0x8b, 0x91, 0xe0, 0x3, 0x0, 0x0]),
   (434,i434,[0x4d, 0x39, 0xd1]),
   (437,i437,[0x75, 0xc6]),
   (439,i439,[0x4d, 0x8b, 0x48, 0x18]),
   (443,i443,[0x4c, 0x8b, 0x91, 0xe8, 0x3, 0x0, 0x0]),
   (450,i450,[0x4d, 0x39, 0xd1]),
   (453,i453,[0x75, 0xb6]),
   (455,i455,[0x4d, 0x8b, 0x48, 0x20]),
   (459,i459,[0x4c, 0x8b, 0x91, 0xf0, 0x3, 0x0, 0x0]),
   (466,i466,[0x4d, 0x39, 0xd1]),
   (469,i469,[0x75, 0xa6]),
   (471,i471,[0x31, 0xc0]),
   (473,i473,[0xc3])]

theorem encodingMatches (p : Shape) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Shape) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Shape) : (imageBytes p).size = lengthOf p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e (shape a) ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr off
  memory : s.mem = mem
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj hk h11 => (regs g hg hc hd he8 h10 hs hj hk h11).trans (h.regs g hg hc hd he8 h10 hs hj hk h11),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

private theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    {p : Shape} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p;unfold lengthOf at *;omega)

private theorem codeRetAddr (e : Env) {p : Shape} (h : Image e p) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    Post m a (f.regs.get .rax).toNat f.mem.read ∧
    (machine.returned e f ∧ f.ms = none) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes (shape a)) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes (shape a)) e.base s.mem)
    {op : Instr} (found : instrAt (shape a) i = some op)
    (fits : i + op.len ≤ lengthOf (shape a)) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,?_,?_,?_⟩
  · rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 bytes h.pc found (by rw [bodySize]; exact fits)) ?_
    rw [← ht]; exact walk
  · simp only [closes, nr,nc, Bool.false_eq_true,ite_false,closed]
  · rw [obs]
    change accessOf op s ++ accessList _ = _
    rw [acc,data]
  · rw [obs]
    simp only [calls,List.filterMap_cons,nm]
    exact callsTail
  · intro x hx; rw [obs,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact h.sp
    · exact sp _ hx

private theorem done {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (i : Nat) (op : instrAt (shape a) i = some returnInstr) (bound : i+1 ≤ lengthOf (shape a))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes (shape a)) e.base mem)
    (ok : Post m a (s.regs.get .rax).toNat mem.read) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2,ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨live,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have nr : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (gf g nr).trans ?_
    apply p.regs <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have post : Post m a (f.regs.get .rax).toNat f.mem.read := by
    rw [show f.regs.get .rax = _ from gf .rax (by decide),show f.mem = _ from mf.trans p.memory]
    exact ok
  refine ⟨f,?_,rfl,post,⟨⟨preserved,(returnFP p.live can).trans p.fp⟩,live⟩,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ bytes) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp


def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Readable a q) ∧ x = ⟨false,addr p,n⟩) ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Writable a q) ∧ x = ⟨true,addr p,n⟩)

private def Allowed (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x
private theorem Allowed.add {e : Env} {a : Args} {xs : List DataAccess} {z : DataAccess}
    (h : Allowed e a xs) (ok : okAccess e a z) : Allowed e a (z :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ok
  · exact h y hy



structure Path where
  log : Log
  data : List DataAccess
def prefixPath (l : Log) (d : List DataAccess) (t : Path) : Path := ⟨l ++ t.log,d ++ t.data⟩
def Tracks (e : Env) (m : Memory) (a : Args) (s : Cpu) (p : Path) := Runs e m a s p.log p.data

private structure Safe (e : Env) (a : Args) (p : Path) (n : Nat) : Prop where
  length : p.log.length ≤ n
  access : Allowed e a p.data

private theorem Safe.extend {e : Env} {a : Args} {p : Path} {n : Nat} (h : Safe e a p n)
    (l : Log) (d : List DataAccess) (ok : Allowed e a d) :
    Safe e a (prefixPath l d p) (n+l.length) := by
  refine ⟨?_,?_⟩
  · simp only [prefixPath,List.length_append]
    have := h.length
    omega
  · intro x hx
    exact (List.mem_append.mp hx).elim (ok x) (h.access x)
private theorem Safe.raise {e : Env} {a : Args} {p : Path} {n k : Nat} (h : Safe e a p n)
    (le : n ≤ k) : Safe e a p k := ⟨Nat.le_trans h.length le,h.access⟩



private def Link (e : Env) (m : Memory) (a : Args) (s t : Cpu) (k : Nat) (op : Instr) (d : List DataAccess) :=
  ∀ {l r}, Runs e m a t l r → Runs e m a s ((e.base+addr k,op)::l) (d++r)

private theorem link {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {k : Nat} {mem : Mem} (h : At e s k mem) (img : bytesLoaded (imageBytes (shape a)) e.base s.mem)
    {op : Instr} (found : instrAt (shape a) k = some op)
    (fits : k + op.len ≤ lengthOf (shape a)) (st : step op s = t)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {d : List DataAccess} (ac : accessOf op s = d) : Link e m a s t k op d :=
  fun htail => prepend ha h img found fits st.symm nr nc nm ac htail

variable {e : Env} {m : Memory} {a : Args}

private theorem preserve (t s : Cpu)
    (b : t.regs.get .rbx = s.regs.get .rbx) (bp : t.regs.get .rbp = s.regs.get .rbp)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (i : t.regs.get .r12 = s.regs.get .r12)
    (j : t.regs.get .r13 = s.regs.get .r13) (k : t.regs.get .r14 = s.regs.get .r14)
    (l : t.regs.get .r15 = s.regs.get .r15) :
    ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g := by
  intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
  cases g <;> first | contradiction | assumption


private theorem branchStep {s : Cpu} {off dst len : Nat} {d : Val} (c : Cc) (e : Env)
    (hpc : s.rip = e.base + addr off) (h : Live s)
    (hc : canonical (e.base + addr dst) = true) (hd : addr off + addr len + d = addr dst) (take : Bool)
    (htake : c.eval s.flags = take) :
    step ⟨.jcc c d, len⟩ s =
      { s with rip := e.base + addr (if take then dst else off + len) } := by
  have hdest : s.rip + addr len + d = e.base + addr dst := by
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (addr off), hd]
  rw [step_jcc c d h (fun _ => by rwa [hdest]), htake]
  cases take
  · simp [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · simpa using hdest




private theorem neq (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = decide (x ≠ y) := by
  simp only [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq]
  bv_omega


private theorem movRead (s : Cpu) (dst base : GPR) (off : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.reg dst) (.mem { base := some base, disp := off }), len⟩ s =
      next (put s dst (s.mem.readSize .q (s.regs.get base + off))) (addr len) := by
  rw [step_mov_reg_mem .q dst _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

private theorem insert (s : Cpu) (src : GPR) (h : Live s) :
    step ⟨.bin .add .q (.reg .r8) (.reg src),3⟩ s =
      next {put s .r8 (s.regs.get .r8 + s.regs.get src) with
        flags := Flags.add .q (s.regs.get .r8) (s.regs.get src) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private def tested (s : Cpu) (r : GPR) : Cpu :=
  next {s with
    flags := Flags.logic .q (s.regs.get r) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3

private theorem doTest (s : Cpu) (r : GPR) (h : Live s) :
    step ⟨.bin .test .q (.reg r) (.reg r),3⟩ s = tested s r := by
  rw [step_test_reg_reg _ _ _ h]
  simp [tested, getReg_q, trunc_q, BitVec.and_self]

private theorem testFlag (s : Cpu) (r : GPR) :
    Cc.e.eval (tested s r).flags = decide (s.regs.get r = 0) := by
  simp only [tested, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, trunc_q]
  by_cases h : s.regs.get r = 0
  · simp [h]
  · exact (beq_false_of_ne (show s.regs.get r ≠ 0#64 from h)).trans
      (decide_eq_false (show s.regs.get r ≠ 0#64 from h)).symm

private def compared (s : Cpu) :=
  next {s with flags := Flags.sub .q (s.regs.get .r9) (s.regs.get .r10) s.flags} 3

private theorem doCmp (s : Cpu) (h : Live s) :
    step ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩ s = compared s := by
  simp [compared,step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private def shifted (p : Shape) (s : Cpu) :=
  let n := ComputeEpochAtSlot.log2SlotsPerEpoch p
  next { put s .r9 (s.regs.get .r9 >>> n) with
    flags := Flags.shiftFlags .shr .q (s.regs.get .r9) (s.regs.get .r9 >>> n) n
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4

private theorem doShift (p : Shape) (s : Cpu) (h : Live s) :
    step (i391 p) s = shifted p s := by
  cases p <;> simp only [i391,reduceCtorEq,↓reduceIte]
  · rw [step_shift_reg_nonzero .shr .q .r9 5 h (by decide)]
    simp only [show Flags.shiftCount .q 5 = 5 from rfl, getReg_q, trunc_q];rfl
  · rw [step_shift_reg_nonzero .shr .q .r9 3 h (by decide)]
    simp only [show Flags.shiftCount .q 3 = 3 from rfl, getReg_q, trunc_q];rfl

private theorem isLower {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.eval .b (Flags.sub .q (addr x) (addr y) f) = decide (x < y) := by
  simp [Cc.eval,Flags.sub,Flags.subCF,Size.bits,uval_q,addr_exact hx,addr_exact hy]

def pathBad (e : Env) : Path := ⟨[(e.base+addr 381,i381),(e.base+addr 386,i386)],returnData e⟩
def pathOk (e : Env) : Path := ⟨[(e.base+addr 471,i471),(e.base+addr 473,i473)],returnData e⟩
def pathOverride3 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 455,i455),(e.base+addr 459,i459),(e.base+addr 466,i466),(e.base+addr 469,i469)] [⟨false,addr ((payload a)+32),8⟩,⟨false,addr (a.config+1008),8⟩]
    ((if a.payloadHash.w3 ≠ a.overrideHash.w3 then pathBad e else pathOk e))
def pathOverride2 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 439,i439),(e.base+addr 443,i443),(e.base+addr 450,i450),(e.base+addr 453,i453)] [⟨false,addr ((payload a)+24),8⟩,⟨false,addr (a.config+1000),8⟩]
    ((if a.payloadHash.w2 ≠ a.overrideHash.w2 then pathBad e else pathOverride3 e a))
def pathOverride1 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 423,i423),(e.base+addr 427,i427),(e.base+addr 434,i434),(e.base+addr 437,i437)] [⟨false,addr ((payload a)+16),8⟩,⟨false,addr (a.config+992),8⟩]
    ((if a.payloadHash.w1 ≠ a.overrideHash.w1 then pathBad e else pathOverride2 e a))
def pathOverride0 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 407,i407),(e.base+addr 411,i411),(e.base+addr 418,i418),(e.base+addr 421,i421)] [⟨false,addr ((payload a)+8),8⟩,⟨false,addr (a.config+984),8⟩]
    ((if a.payloadHash.w0 ≠ a.overrideHash.w0 then pathBad e else pathOverride1 e a))
def pathActivation (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 387,i387),(e.base+addr 391,(i391 (shape a))),(e.base+addr 395,i395),(e.base+addr 402,i402),(e.base+addr 405,i405)] [⟨false,addr (a.block+8),8⟩,⟨false,addr (a.config+1016),8⟩]
    ((if epoch a < a.activation then pathBad e else pathOverride0 e a))
def pathPrior0 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 365,i365),(e.base+addr 369,i369),(e.base+addr 376,i376),(e.base+addr 379,i379)] [⟨false,addr (a.parent+64),8⟩,⟨false,addr (a.config+952),8⟩]
    ((if a.earlier.w0 < a.threshold.w0 then pathOk e else pathBad e))
def pathPrior1 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 347,i347),(e.base+addr 351,i351),(e.base+addr 358,i358),(e.base+addr 361,i361)] [⟨false,addr (a.parent+72),8⟩,⟨false,addr (a.config+960),8⟩]
    ((if a.earlier.w1 < a.threshold.w1 then pathOk e else prefixPath [(e.base+addr 363,i363)] [] (if a.threshold.w1 < a.earlier.w1 then pathBad e else pathPrior0 e a)))
def pathPrior2 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 329,i329),(e.base+addr 333,i333),(e.base+addr 340,i340),(e.base+addr 343,i343)] [⟨false,addr (a.parent+80),8⟩,⟨false,addr (a.config+968),8⟩]
    ((if a.earlier.w2 < a.threshold.w2 then pathOk e else prefixPath [(e.base+addr 345,i345)] [] (if a.threshold.w2 < a.earlier.w2 then pathBad e else pathPrior1 e a)))
def pathPrior3 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 307,i307),(e.base+addr 311,i311),(e.base+addr 318,i318),(e.base+addr 321,i321)] [⟨false,addr (a.parent+88),8⟩,⟨false,addr (a.config+976),8⟩]
    ((if a.earlier.w3 < a.threshold.w3 then pathOk e else prefixPath [(e.base+addr 327,i327)] [] (if a.threshold.w3 < a.earlier.w3 then pathBad e else pathPrior2 e a)))
def pathReached0 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 291,i291),(e.base+addr 295,i295),(e.base+addr 302,i302),(e.base+addr 305,i305)] [⟨false,addr (a.terminal+64),8⟩,⟨false,addr (a.config+952),8⟩]
    ((if a.total.w0 < a.threshold.w0 then pathBad e else pathPrior3 e a))
def pathReached1 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 273,i273),(e.base+addr 277,i277),(e.base+addr 284,i284),(e.base+addr 287,i287)] [⟨false,addr (a.terminal+72),8⟩,⟨false,addr (a.config+960),8⟩]
    ((if a.total.w1 < a.threshold.w1 then pathBad e else prefixPath [(e.base+addr 289,i289)] [] (if a.threshold.w1 < a.total.w1 then pathPrior3 e a else pathReached0 e a)))
def pathReached2 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 255,i255),(e.base+addr 259,i259),(e.base+addr 266,i266),(e.base+addr 269,i269)] [⟨false,addr (a.terminal+80),8⟩,⟨false,addr (a.config+968),8⟩]
    ((if a.total.w2 < a.threshold.w2 then pathBad e else prefixPath [(e.base+addr 271,i271)] [] (if a.threshold.w2 < a.total.w2 then pathPrior3 e a else pathReached1 e a)))
def pathReached3 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 233,i233),(e.base+addr 237,i237),(e.base+addr 244,i244),(e.base+addr 247,i247)] [⟨false,addr (a.terminal+88),8⟩,⟨false,addr (a.config+976),8⟩]
    ((if a.total.w3 < a.threshold.w3 then pathBad e else prefixPath [(e.base+addr 253,i253)] [] (if a.threshold.w3 < a.total.w3 then pathPrior3 e a else pathReached2 e a)))
def pathSecond3 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 216,i216),(e.base+addr 220,i220),(e.base+addr 224,i224),(e.base+addr 227,i227)] [⟨false,addr (a.terminal+56),8⟩,⟨false,addr (a.parent+24),8⟩]
    ((if a.linkHash.w3 ≠ a.priorHash.w3 then pathBad e else pathReached3 e a))
def pathSecond2 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 199,i199),(e.base+addr 203,i203),(e.base+addr 207,i207),(e.base+addr 210,i210)] [⟨false,addr (a.terminal+48),8⟩,⟨false,addr (a.parent+16),8⟩]
    ((if a.linkHash.w2 ≠ a.priorHash.w2 then pathBad e else pathSecond3 e a))
def pathSecond1 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 182,i182),(e.base+addr 186,i186),(e.base+addr 190,i190),(e.base+addr 193,i193)] [⟨false,addr (a.terminal+40),8⟩,⟨false,addr (a.parent+8),8⟩]
    ((if a.linkHash.w1 ≠ a.priorHash.w1 then pathBad e else pathSecond2 e a))
def pathSecond0 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 166,i166),(e.base+addr 170,i170),(e.base+addr 173,i173),(e.base+addr 176,i176)] [⟨false,addr (a.terminal+32),8⟩,⟨false,addr a.parent,8⟩]
    ((if a.linkHash.w0 ≠ a.priorHash.w0 then pathBad e else pathSecond1 e a))
def pathFirst3 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 149,i149),(e.base+addr 153,i153),(e.base+addr 157,i157),(e.base+addr 160,i160)] [⟨false,addr ((payload a)+32),8⟩,⟨false,addr (a.terminal+24),8⟩]
    ((if a.payloadHash.w3 ≠ a.terminalHash.w3 then pathBad e else pathSecond0 e a))
def pathFirst2 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 132,i132),(e.base+addr 136,i136),(e.base+addr 140,i140),(e.base+addr 143,i143)] [⟨false,addr ((payload a)+24),8⟩,⟨false,addr (a.terminal+16),8⟩]
    ((if a.payloadHash.w2 ≠ a.terminalHash.w2 then pathBad e else pathFirst3 e a))
def pathFirst1 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 115,i115),(e.base+addr 119,i119),(e.base+addr 123,i123),(e.base+addr 126,i126)] [⟨false,addr ((payload a)+16),8⟩,⟨false,addr (a.terminal+8),8⟩]
    ((if a.payloadHash.w1 ≠ a.terminalHash.w1 then pathBad e else pathFirst2 e a))
def pathFirst0 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 99,i99),(e.base+addr 103,i103),(e.base+addr 106,i106),(e.base+addr 109,i109)] [⟨false,addr ((payload a)+8),8⟩,⟨false,addr a.terminal,8⟩]
    ((if a.payloadHash.w0 ≠ a.terminalHash.w0 then pathBad e else pathFirst1 e a))
def pathParentPresent (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 90,i90),(e.base+addr 93,i93)] []
    ((if a.parent = 0 then pathBad e else pathFirst0 e a))
def pathBlockPresent (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 81,i81),(e.base+addr 84,i84)] []
    ((if a.terminal = 0 then pathBad e else pathParentPresent e a))
def pathHash3 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 65,i65),(e.base+addr 72,i72),(e.base+addr 75,i75)] [⟨false,addr (a.config+1008),8⟩]
    ((if a.overrideHash.w3 ≠ 0 then pathActivation e a else pathBlockPresent e a))
def pathHash2 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 49,i49),(e.base+addr 56,i56),(e.base+addr 59,i59)] [⟨false,addr (a.config+1000),8⟩]
    ((if a.overrideHash.w2 ≠ 0 then pathActivation e a else pathHash3 e a))
def pathHash1 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 33,i33),(e.base+addr 40,i40),(e.base+addr 43,i43)] [⟨false,addr (a.config+992),8⟩]
    ((if a.overrideHash.w1 ≠ 0 then pathActivation e a else pathHash2 e a))
def pathHash0 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 17,i17),(e.base+addr 24,i24),(e.base+addr 27,i27)] [⟨false,addr (a.config+984),8⟩]
    ((if a.overrideHash.w0 ≠ 0 then pathActivation e a else pathHash1 e a))
def pathStart (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 0,i0),(e.base+addr 4,i4),(e.base+addr 7,(i7 (shape a))),(e.base+addr 14,i14)] [⟨false,addr (a.block+88),8⟩,⟨false,addr (body a + payloadField a.preset),8⟩]
    (pathHash0 e a)
abbrev itinerary := pathStart
def trace (e : Env) (_m : Memory) (a : Args) := (itinerary e a).log
def accesses (e : Env) (_m : Memory) (a : Args) := (itinerary e a).data


private theorem safeBad (e : Env) {m : Memory} {a : Args}
    (_he : Entry m a) : Safe e a (pathBad e) 2 := by
  refine ⟨Nat.le_refl _,?_⟩
  intro x h
  exact Or.inl (List.mem_singleton.mp h)

private theorem safeOk (e : Env) {m : Memory} {a : Args}
    (_he : Entry m a) : Safe e a (pathOk e) 2 := by
  refine ⟨Nat.le_refl _,?_⟩
  intro x h
  exact Or.inl (List.mem_singleton.mp h)

private theorem safeOverride3 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathOverride3 e a) 6 := by
  have rest : Safe e a (if a.payloadHash.w3 ≠ a.overrideHash.w3 then pathBad e else pathOk e) 2 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOk e he).raise (by decide)
  refine rest.extend [(e.base+addr 455,i455),(e.base+addr 459,i459),(e.base+addr 466,i466),(e.base+addr 469,i469)] [⟨false,addr ((payload a)+32),8⟩,⟨false,addr (a.config+1008),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPayloadHash3 he).fit,(readPayloadHash3 he).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readOverrideHash3 he).fit,(readOverrideHash3 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeOverride2 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathOverride2 e a) 10 := by
  have rest : Safe e a (if a.payloadHash.w2 ≠ a.overrideHash.w2 then pathBad e else pathOverride3 e a) 6 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOverride3 e he).raise (by decide)
  refine rest.extend [(e.base+addr 439,i439),(e.base+addr 443,i443),(e.base+addr 450,i450),(e.base+addr 453,i453)] [⟨false,addr ((payload a)+24),8⟩,⟨false,addr (a.config+1000),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPayloadHash2 he).fit,(readPayloadHash2 he).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readOverrideHash2 he).fit,(readOverrideHash2 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeOverride1 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathOverride1 e a) 14 := by
  have rest : Safe e a (if a.payloadHash.w1 ≠ a.overrideHash.w1 then pathBad e else pathOverride2 e a) 10 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOverride2 e he).raise (by decide)
  refine rest.extend [(e.base+addr 423,i423),(e.base+addr 427,i427),(e.base+addr 434,i434),(e.base+addr 437,i437)] [⟨false,addr ((payload a)+16),8⟩,⟨false,addr (a.config+992),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPayloadHash1 he).fit,(readPayloadHash1 he).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readOverrideHash1 he).fit,(readOverrideHash1 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeOverride0 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathOverride0 e a) 18 := by
  have rest : Safe e a (if a.payloadHash.w0 ≠ a.overrideHash.w0 then pathBad e else pathOverride1 e a) 14 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOverride1 e he).raise (by decide)
  refine rest.extend [(e.base+addr 407,i407),(e.base+addr 411,i411),(e.base+addr 418,i418),(e.base+addr 421,i421)] [⟨false,addr ((payload a)+8),8⟩,⟨false,addr (a.config+984),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPayloadHash0 he).fit,(readPayloadHash0 he).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readOverrideHash0 he).fit,(readOverrideHash0 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeActivation (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathActivation e a) 23 := by
  have rest : Safe e a (if epoch a < a.activation then pathBad e else pathOverride0 e a) 18 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOverride0 e he).raise (by decide)
  refine rest.extend [(e.base+addr 387,i387),(e.base+addr 391,(i391 (shape a))),(e.base+addr 395,i395),(e.base+addr 402,i402),(e.base+addr 405,i405)] [⟨false,addr (a.block+8),8⟩,⟨false,addr (a.config+1016),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readSlot he).fit,(readSlot he).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readActivation he).fit,(readActivation he).allow,rfl⟩))
  simp [Allowed]

private theorem safePrior0 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (_ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathPrior0 e a) 6 := by
  have rest : Safe e a (if a.earlier.w0 < a.threshold.w0 then pathOk e else pathBad e) 2 := by
    split
    · exact (safeOk e he).raise (by decide)
    · exact (safeBad e he).raise (by decide)
  refine rest.extend [(e.base+addr 365,i365),(e.base+addr 369,i369),(e.base+addr 376,i376),(e.base+addr 379,i379)] [⟨false,addr (a.parent+64),8⟩,⟨false,addr (a.config+952),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readEarlier0 he hp).fit,(readEarlier0 he hp).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readThreshold0 he).fit,(readThreshold0 he).allow,rfl⟩))
  simp [Allowed]

private theorem safePrior1 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathPrior1 e a) 11 := by
  have rest : Safe e a (if a.earlier.w1 < a.threshold.w1 then pathOk e else prefixPath [(e.base+addr 363,i363)] [] (if a.threshold.w1 < a.earlier.w1 then pathBad e else pathPrior0 e a)) 7 := by
    split
    · exact (safeOk e he).raise (by decide)
    · refine Safe.extend (n := 6) ?_ [(e.base+addr 363,i363)] [] (by simp [Allowed])
      split
      · exact (safeBad e he).raise (by decide)
      · exact (safePrior0 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 347,i347),(e.base+addr 351,i351),(e.base+addr 358,i358),(e.base+addr 361,i361)] [⟨false,addr (a.parent+72),8⟩,⟨false,addr (a.config+960),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readEarlier1 he hp).fit,(readEarlier1 he hp).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readThreshold1 he).fit,(readThreshold1 he).allow,rfl⟩))
  simp [Allowed]

private theorem safePrior2 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathPrior2 e a) 16 := by
  have rest : Safe e a (if a.earlier.w2 < a.threshold.w2 then pathOk e else prefixPath [(e.base+addr 345,i345)] [] (if a.threshold.w2 < a.earlier.w2 then pathBad e else pathPrior1 e a)) 12 := by
    split
    · exact (safeOk e he).raise (by decide)
    · refine Safe.extend (n := 11) ?_ [(e.base+addr 345,i345)] [] (by simp [Allowed])
      split
      · exact (safeBad e he).raise (by decide)
      · exact (safePrior1 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 329,i329),(e.base+addr 333,i333),(e.base+addr 340,i340),(e.base+addr 343,i343)] [⟨false,addr (a.parent+80),8⟩,⟨false,addr (a.config+968),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readEarlier2 he hp).fit,(readEarlier2 he hp).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readThreshold2 he).fit,(readThreshold2 he).allow,rfl⟩))
  simp [Allowed]

private theorem safePrior3 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathPrior3 e a) 21 := by
  have rest : Safe e a (if a.earlier.w3 < a.threshold.w3 then pathOk e else prefixPath [(e.base+addr 327,i327)] [] (if a.threshold.w3 < a.earlier.w3 then pathBad e else pathPrior2 e a)) 17 := by
    split
    · exact (safeOk e he).raise (by decide)
    · refine Safe.extend (n := 16) ?_ [(e.base+addr 327,i327)] [] (by simp [Allowed])
      split
      · exact (safeBad e he).raise (by decide)
      · exact (safePrior2 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 307,i307),(e.base+addr 311,i311),(e.base+addr 318,i318),(e.base+addr 321,i321)] [⟨false,addr (a.parent+88),8⟩,⟨false,addr (a.config+976),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readEarlier3 he hp).fit,(readEarlier3 he hp).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readThreshold3 he).fit,(readThreshold3 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeReached0 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathReached0 e a) 25 := by
  have rest : Safe e a (if a.total.w0 < a.threshold.w0 then pathBad e else pathPrior3 e a) 21 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safePrior3 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 291,i291),(e.base+addr 295,i295),(e.base+addr 302,i302),(e.base+addr 305,i305)] [⟨false,addr (a.terminal+64),8⟩,⟨false,addr (a.config+952),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readTotal0 he ht).fit,(readTotal0 he ht).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readThreshold0 he).fit,(readThreshold0 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeReached1 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathReached1 e a) 30 := by
  have rest : Safe e a (if a.total.w1 < a.threshold.w1 then pathBad e else prefixPath [(e.base+addr 289,i289)] [] (if a.threshold.w1 < a.total.w1 then pathPrior3 e a else pathReached0 e a)) 26 := by
    split
    · exact (safeBad e he).raise (by decide)
    · refine Safe.extend (n := 25) ?_ [(e.base+addr 289,i289)] [] (by simp [Allowed])
      split
      · exact (safePrior3 e he ht hp).raise (by decide)
      · exact (safeReached0 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 273,i273),(e.base+addr 277,i277),(e.base+addr 284,i284),(e.base+addr 287,i287)] [⟨false,addr (a.terminal+72),8⟩,⟨false,addr (a.config+960),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readTotal1 he ht).fit,(readTotal1 he ht).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readThreshold1 he).fit,(readThreshold1 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeReached2 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathReached2 e a) 35 := by
  have rest : Safe e a (if a.total.w2 < a.threshold.w2 then pathBad e else prefixPath [(e.base+addr 271,i271)] [] (if a.threshold.w2 < a.total.w2 then pathPrior3 e a else pathReached1 e a)) 31 := by
    split
    · exact (safeBad e he).raise (by decide)
    · refine Safe.extend (n := 30) ?_ [(e.base+addr 271,i271)] [] (by simp [Allowed])
      split
      · exact (safePrior3 e he ht hp).raise (by decide)
      · exact (safeReached1 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 255,i255),(e.base+addr 259,i259),(e.base+addr 266,i266),(e.base+addr 269,i269)] [⟨false,addr (a.terminal+80),8⟩,⟨false,addr (a.config+968),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readTotal2 he ht).fit,(readTotal2 he ht).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readThreshold2 he).fit,(readThreshold2 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeReached3 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathReached3 e a) 40 := by
  have rest : Safe e a (if a.total.w3 < a.threshold.w3 then pathBad e else prefixPath [(e.base+addr 253,i253)] [] (if a.threshold.w3 < a.total.w3 then pathPrior3 e a else pathReached2 e a)) 36 := by
    split
    · exact (safeBad e he).raise (by decide)
    · refine Safe.extend (n := 35) ?_ [(e.base+addr 253,i253)] [] (by simp [Allowed])
      split
      · exact (safePrior3 e he ht hp).raise (by decide)
      · exact (safeReached2 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 233,i233),(e.base+addr 237,i237),(e.base+addr 244,i244),(e.base+addr 247,i247)] [⟨false,addr (a.terminal+88),8⟩,⟨false,addr (a.config+976),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readTotal3 he ht).fit,(readTotal3 he ht).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readThreshold3 he).fit,(readThreshold3 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeSecond3 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathSecond3 e a) 44 := by
  have rest : Safe e a (if a.linkHash.w3 ≠ a.priorHash.w3 then pathBad e else pathReached3 e a) 40 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeReached3 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 216,i216),(e.base+addr 220,i220),(e.base+addr 224,i224),(e.base+addr 227,i227)] [⟨false,addr (a.terminal+56),8⟩,⟨false,addr (a.parent+24),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readLinkHash3 he ht).fit,(readLinkHash3 he ht).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPriorHash3 he hp).fit,(readPriorHash3 he hp).allow,rfl⟩))
  simp [Allowed]

private theorem safeSecond2 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathSecond2 e a) 48 := by
  have rest : Safe e a (if a.linkHash.w2 ≠ a.priorHash.w2 then pathBad e else pathSecond3 e a) 44 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeSecond3 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 199,i199),(e.base+addr 203,i203),(e.base+addr 207,i207),(e.base+addr 210,i210)] [⟨false,addr (a.terminal+48),8⟩,⟨false,addr (a.parent+16),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readLinkHash2 he ht).fit,(readLinkHash2 he ht).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPriorHash2 he hp).fit,(readPriorHash2 he hp).allow,rfl⟩))
  simp [Allowed]

private theorem safeSecond1 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathSecond1 e a) 52 := by
  have rest : Safe e a (if a.linkHash.w1 ≠ a.priorHash.w1 then pathBad e else pathSecond2 e a) 48 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeSecond2 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 182,i182),(e.base+addr 186,i186),(e.base+addr 190,i190),(e.base+addr 193,i193)] [⟨false,addr (a.terminal+40),8⟩,⟨false,addr (a.parent+8),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readLinkHash1 he ht).fit,(readLinkHash1 he ht).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPriorHash1 he hp).fit,(readPriorHash1 he hp).allow,rfl⟩))
  simp [Allowed]

private theorem safeSecond0 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathSecond0 e a) 56 := by
  have rest : Safe e a (if a.linkHash.w0 ≠ a.priorHash.w0 then pathBad e else pathSecond1 e a) 52 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeSecond1 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 166,i166),(e.base+addr 170,i170),(e.base+addr 173,i173),(e.base+addr 176,i176)] [⟨false,addr (a.terminal+32),8⟩,⟨false,addr a.parent,8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readLinkHash0 he ht).fit,(readLinkHash0 he ht).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPriorHash0 he hp).fit,(readPriorHash0 he hp).allow,rfl⟩))
  simp [Allowed]

private theorem safeFirst3 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathFirst3 e a) 60 := by
  have rest : Safe e a (if a.payloadHash.w3 ≠ a.terminalHash.w3 then pathBad e else pathSecond0 e a) 56 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeSecond0 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 149,i149),(e.base+addr 153,i153),(e.base+addr 157,i157),(e.base+addr 160,i160)] [⟨false,addr ((payload a)+32),8⟩,⟨false,addr (a.terminal+24),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPayloadHash3 he).fit,(readPayloadHash3 he).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readTerminalHash3 he ht).fit,(readTerminalHash3 he ht).allow,rfl⟩))
  simp [Allowed]

private theorem safeFirst2 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathFirst2 e a) 64 := by
  have rest : Safe e a (if a.payloadHash.w2 ≠ a.terminalHash.w2 then pathBad e else pathFirst3 e a) 60 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeFirst3 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 132,i132),(e.base+addr 136,i136),(e.base+addr 140,i140),(e.base+addr 143,i143)] [⟨false,addr ((payload a)+24),8⟩,⟨false,addr (a.terminal+16),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPayloadHash2 he).fit,(readPayloadHash2 he).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readTerminalHash2 he ht).fit,(readTerminalHash2 he ht).allow,rfl⟩))
  simp [Allowed]

private theorem safeFirst1 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathFirst1 e a) 68 := by
  have rest : Safe e a (if a.payloadHash.w1 ≠ a.terminalHash.w1 then pathBad e else pathFirst2 e a) 64 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeFirst2 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 115,i115),(e.base+addr 119,i119),(e.base+addr 123,i123),(e.base+addr 126,i126)] [⟨false,addr ((payload a)+16),8⟩,⟨false,addr (a.terminal+8),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPayloadHash1 he).fit,(readPayloadHash1 he).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readTerminalHash1 he ht).fit,(readTerminalHash1 he ht).allow,rfl⟩))
  simp [Allowed]

private theorem safeFirst0 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathFirst0 e a) 72 := by
  have rest : Safe e a (if a.payloadHash.w0 ≠ a.terminalHash.w0 then pathBad e else pathFirst1 e a) 68 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeFirst1 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 99,i99),(e.base+addr 103,i103),(e.base+addr 106,i106),(e.base+addr 109,i109)] [⟨false,addr ((payload a)+8),8⟩,⟨false,addr a.terminal,8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPayloadHash0 he).fit,(readPayloadHash0 he).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readTerminalHash0 he ht).fit,(readTerminalHash0 he ht).allow,rfl⟩))
  simp [Allowed]

private theorem safeParentPresent (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) : Safe e a (pathParentPresent e a) 74 := by
  have rest : Safe e a (if a.parent = 0 then pathBad e else pathFirst0 e a) 72 := by
    split
    · exact (safeBad e he).raise (by decide)
    · rename_i hp; exact (safeFirst0 e he ht hp).raise (by decide)
  refine rest.extend [(e.base+addr 90,i90),(e.base+addr 93,i93)] [] ?_
  simp [Allowed]

private theorem safeBlockPresent (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathBlockPresent e a) 76 := by
  have rest : Safe e a (if a.terminal = 0 then pathBad e else pathParentPresent e a) 74 := by
    split
    · exact (safeBad e he).raise (by decide)
    · rename_i ht; exact (safeParentPresent e he ht).raise (by decide)
  refine rest.extend [(e.base+addr 81,i81),(e.base+addr 84,i84)] [] ?_
  simp [Allowed]

private theorem safeHash3 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathHash3 e a) 79 := by
  have rest : Safe e a (if a.overrideHash.w3 ≠ 0 then pathActivation e a else pathBlockPresent e a) 76 := by
    split
    · exact (safeActivation e he).raise (by decide)
    · exact (safeBlockPresent e he).raise (by decide)
  refine rest.extend [(e.base+addr 65,i65),(e.base+addr 72,i72),(e.base+addr 75,i75)] [⟨false,addr (a.config+1008),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readOverrideHash3 he).fit,(readOverrideHash3 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeHash2 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathHash2 e a) 82 := by
  have rest : Safe e a (if a.overrideHash.w2 ≠ 0 then pathActivation e a else pathHash3 e a) 79 := by
    split
    · exact (safeActivation e he).raise (by decide)
    · exact (safeHash3 e he).raise (by decide)
  refine rest.extend [(e.base+addr 49,i49),(e.base+addr 56,i56),(e.base+addr 59,i59)] [⟨false,addr (a.config+1000),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readOverrideHash2 he).fit,(readOverrideHash2 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeHash1 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathHash1 e a) 85 := by
  have rest : Safe e a (if a.overrideHash.w1 ≠ 0 then pathActivation e a else pathHash2 e a) 82 := by
    split
    · exact (safeActivation e he).raise (by decide)
    · exact (safeHash2 e he).raise (by decide)
  refine rest.extend [(e.base+addr 33,i33),(e.base+addr 40,i40),(e.base+addr 43,i43)] [⟨false,addr (a.config+992),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readOverrideHash1 he).fit,(readOverrideHash1 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeHash0 (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathHash0 e a) 88 := by
  have rest : Safe e a (if a.overrideHash.w0 ≠ 0 then pathActivation e a else pathHash1 e a) 85 := by
    split
    · exact (safeActivation e he).raise (by decide)
    · exact (safeHash1 e he).raise (by decide)
  refine rest.extend [(e.base+addr 17,i17),(e.base+addr 24,i24),(e.base+addr 27,i27)] [⟨false,addr (a.config+984),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readOverrideHash0 he).fit,(readOverrideHash0 he).allow,rfl⟩))
  simp [Allowed]

private theorem safeStart (e : Env) {m : Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathStart e a) 92 := by
  refine (safeHash0 e he).extend [(e.base+addr 0,i0),(e.base+addr 4,i4),(e.base+addr 7,(i7 (shape a))),(e.base+addr 14,i14)] [⟨false,addr (a.block+88),8⟩,⟨false,addr (body a + payloadField a.preset),8⟩] ?_
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readBodyOff he).fit,(readBodyOff he).allow,rfl⟩))
  refine Allowed.add ?_ (Or.inr (Or.inl ⟨_,8,(readPayloadOff he).fit,(readPayloadOff he).allow,rfl⟩))
  simp [Allowed]

private theorem bounded (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e a) (stepBound m a) := safeStart e he

private theorem finishBad (he : Entry m a) (ha : admitted e m a)
    (s381 : Cpu) (H381 : At e s381 381 s381.mem) (img381 : bytesLoaded (imageBytes (shape a)) e.base s381.mem)
    (ok : Post m a 47 s381.mem.read) : Tracks e m a s381 (pathBad e) := by
  let s386 := next (put s381 .rax 47) 5
  have st381 : step i381 s381 = s386 := movImmStep s381 .rax 47 H381.live
  have f381 : Link e m a s381 s386 381 i381 [] :=
    link ha (s := s381) H381 img381 rfl (by unfold lengthOf;decide) st381 rfl rfl rfl rfl
  have H386 : At e s386 386 s386.mem := by
    refine ⟨H381.live,?_,rfl,?_,H381.direction,H381.fp⟩
    · change s381.rip + addr 5 = _;rw [H381.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H381.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s386 s381 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img386 : bytesLoaded (imageBytes (shape a)) e.base s386.mem := img381
  exact f381 (done he ha 386 rfl (by unfold lengthOf;decide) s386 H386 img386 ok)

private theorem finishOk (he : Entry m a) (ha : admitted e m a)
    (s471 : Cpu) (H471 : At e s471 471 s471.mem) (img471 : bytesLoaded (imageBytes (shape a)) e.base s471.mem)
    (ok : Post m a 0 s471.mem.read) : Tracks e m a s471 (pathOk e) := by
  let s473 := next {put s471 .rax 0 with flags := Flags.logic .d 0 (s471.oracle.bits s471.oracle.cursor) s471.flags, oracle := { s471.oracle with cursor := s471.oracle.cursor + 1 } } 2
  have st471 : step i471 s471 = s473 := successStep s471 H471.live
  have f471 : Link e m a s471 s473 471 i471 [] :=
    link ha (s := s471) H471 img471 rfl (by unfold lengthOf;decide) st471 rfl rfl rfl rfl
  have H473 : At e s473 473 s473.mem := by
    refine ⟨H471.live,?_,rfl,?_,H471.direction,H471.fp⟩
    · change s471.rip + addr 2 = _;rw [H471.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H471.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s473 s471 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img473 : bytesLoaded (imageBytes (shape a)) e.base s473.mem := img471
  exact f471 (done he ha 473 rfl (by unfold lengthOf;decide) s473 H473 img473 ok)

private theorem stageOverride3 (he : Entry m a) (ha : admitted e m a)
    (s455 : Cpu) (H455 : At e s455 455 s455.mem)
    (img455 : bytesLoaded (imageBytes (shape a)) e.base s455.mem) (mem : s455.mem.read = m)
    (_v0 : s455.regs.get .rdi = addr a.block)
    (_v1 : s455.regs.get .rsi = addr a.terminal)
    (_v2 : s455.regs.get .rdx = addr a.parent)
    (v3 : s455.regs.get .rcx = addr a.config)
    (v4 : s455.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultOverride3 a) m) : Tracks e m a s455 (pathOverride3 e a) := by
  unfold pathOverride3
  unfold resultOverride3 at ok
  have ptr455 : s455.regs.get .r8 + addr 32 = addr ((payload a)+32) := by
    rw [(show s455.regs.get .r8 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl
  have val455 : s455.mem.readSize .q (addr ((payload a)+32)) = addr a.payloadHash.w3 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPayloadHash3 he).fit,
      show s455.mem.read = m from mem,(readPayloadHash3 he).value]
  let s459 := next (put s455 .r9 (addr a.payloadHash.w3)) 4
  have st455 : step i455 s455 = s459 := by
    refine Eq.trans (movRead s455 .r9 .r8 (addr 32) 4 H455.live) ?_
    rw [ptr455,val455] <;> rfl
  have f455 : Link e m a s455 s459 455 i455 [⟨false,addr ((payload a)+32),8⟩] :=
    link ha (s := s455) H455 img455 rfl (by change 455 + 4 ≤ 474;decide) st455 rfl rfl rfl (by
      change [DataAccess.mk false (s455.regs.get .r8 + 0#64 + addr 32) 8] = _
      rw [BitVec.add_zero,ptr455])
  have H459 : At e s459 459 s459.mem := by
    refine ⟨H455.live,?_,rfl,?_,H455.direction,H455.fp⟩
    · change s455.rip + addr 4 = _;rw [H455.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H455.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s459 s455 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img459 : bytesLoaded (imageBytes (shape a)) e.base s459.mem := img455
  have ptr459 : s459.regs.get .rcx + addr 1008 = addr (a.config+1008) := by
    rw [(show s459.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val459 : s459.mem.readSize .q (addr (a.config+1008)) = addr a.overrideHash.w3 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readOverrideHash3 he).fit,
      show s459.mem.read = m from mem,(readOverrideHash3 he).value]
  let s466 := next (put s459 .r10 (addr a.overrideHash.w3)) 7
  have st459 : step i459 s459 = s466 := by
    refine Eq.trans (movRead s459 .r10 .rcx (addr 1008) 7 H459.live) ?_
    rw [ptr459,val459] <;> rfl
  have f459 : Link e m a s459 s466 459 i459 [⟨false,addr (a.config+1008),8⟩] :=
    link ha (s := s459) H459 img459 rfl (by change 459 + 7 ≤ 474;decide) st459 rfl rfl rfl (by
      change [DataAccess.mk false (s459.regs.get .rcx + 0#64 + addr 1008) 8] = _
      rw [BitVec.add_zero,ptr459])
  have H466 : At e s466 466 s466.mem := by
    refine ⟨H459.live,?_,rfl,?_,H459.direction,H459.fp⟩
    · change s459.rip + addr 7 = _;rw [H459.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H459.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s466 s459 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img466 : bytesLoaded (imageBytes (shape a)) e.base s466.mem := img459
  let s469 := compared s466
  have st466 : step i466 s466 = s469 := doCmp _ H466.live
  have f466 : Link e m a s466 s469 466 i466 [] :=
    link ha (s := s466) H466 img466 rfl (by change 466 + 3 ≤ 474;decide) st466 rfl rfl rfl rfl
  have H469 : At e s469 469 s469.mem := by
    refine ⟨H466.live,?_,rfl,?_,H466.direction,H466.fp⟩
    · change s466.rip + addr 3 = _;rw [H466.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H466.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s469 s466 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img469 : bytesLoaded (imageBytes (shape a)) e.base s469.mem := img466
  have flag469 : Cc.eval .ne s469.flags = decide (a.payloadHash.w3 ≠ a.overrideHash.w3) := by
    change Cc.eval .ne (Flags.sub .q (s466.regs.get .r9) (s466.regs.get .r10) s466.flags) = _
    rw [(show s466.regs.get .r9 = addr a.payloadHash.w3 from rfl),(show s466.regs.get .r10 = addr a.overrideHash.w3 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readPayloadHash3 he).bound,addr_exact (readOverrideHash3 he).bound] <;> omega
  let s471 := {s469 with rip := e.base + addr (if decide (a.payloadHash.w3 ≠ a.overrideHash.w3) then 381 else 471)}
  have st469 : step i469 s469 = s471 :=
    branchStep (len := 2) (off := 469) (d := 18446744073709551526) (dst := 381) .ne e H469.pc H469.live
      (bytesLoaded_canonical_at img469 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag469
  have f469 : Link e m a s469 s471 469 i469 [] :=
    link ha (s := s469) H469 img469 rfl (by change 469 + 2 ≤ 474;decide) st469 rfl rfl rfl rfl
  have img471 : bytesLoaded (imageBytes (shape a)) e.base s471.mem := img469
  by_cases no469 : a.payloadHash.w3 ≠ a.overrideHash.w3
  · have taken : At e s471 381 s471.mem :=
      ⟨H469.live,by unfold s471;rw [decide_eq_true no469];rfl,rfl,H469.regs,H469.direction,H469.fp⟩
    rw [ite_eq_left no469] at ok ⊢
    exact f455 (f459 (f466 (f469 (finishBad he ha s471 taken img471 (show Post m a 47 s455.mem.read by rw [mem];exact ok)))))
  have H471 : At e s471 471 s471.mem :=
    ⟨H469.live,by unfold s471;rw [decide_eq_false no469];rfl,rfl,H469.regs,H469.direction,H469.fp⟩
  rw [ite_eq_right no469] at ok ⊢
  exact f455 (f459 (f466 (f469 (finishOk he ha s471 H471 img471 (show Post m a 0 s455.mem.read by rw [mem];exact ok)))))

private theorem stageOverride2 (he : Entry m a) (ha : admitted e m a)
    (s439 : Cpu) (H439 : At e s439 439 s439.mem)
    (img439 : bytesLoaded (imageBytes (shape a)) e.base s439.mem) (mem : s439.mem.read = m)
    (v0 : s439.regs.get .rdi = addr a.block)
    (v1 : s439.regs.get .rsi = addr a.terminal)
    (v2 : s439.regs.get .rdx = addr a.parent)
    (v3 : s439.regs.get .rcx = addr a.config)
    (v4 : s439.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultOverride2 a) m) : Tracks e m a s439 (pathOverride2 e a) := by
  unfold pathOverride2
  unfold resultOverride2 at ok
  have ptr439 : s439.regs.get .r8 + addr 24 = addr ((payload a)+24) := by
    rw [(show s439.regs.get .r8 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl
  have val439 : s439.mem.readSize .q (addr ((payload a)+24)) = addr a.payloadHash.w2 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPayloadHash2 he).fit,
      show s439.mem.read = m from mem,(readPayloadHash2 he).value]
  let s443 := next (put s439 .r9 (addr a.payloadHash.w2)) 4
  have st439 : step i439 s439 = s443 := by
    refine Eq.trans (movRead s439 .r9 .r8 (addr 24) 4 H439.live) ?_
    rw [ptr439,val439] <;> rfl
  have f439 : Link e m a s439 s443 439 i439 [⟨false,addr ((payload a)+24),8⟩] :=
    link ha (s := s439) H439 img439 rfl (by change 439 + 4 ≤ 474;decide) st439 rfl rfl rfl (by
      change [DataAccess.mk false (s439.regs.get .r8 + 0#64 + addr 24) 8] = _
      rw [BitVec.add_zero,ptr439])
  have H443 : At e s443 443 s443.mem := by
    refine ⟨H439.live,?_,rfl,?_,H439.direction,H439.fp⟩
    · change s439.rip + addr 4 = _;rw [H439.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H439.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s443 s439 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img443 : bytesLoaded (imageBytes (shape a)) e.base s443.mem := img439
  have ptr443 : s443.regs.get .rcx + addr 1000 = addr (a.config+1000) := by
    rw [(show s443.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val443 : s443.mem.readSize .q (addr (a.config+1000)) = addr a.overrideHash.w2 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readOverrideHash2 he).fit,
      show s443.mem.read = m from mem,(readOverrideHash2 he).value]
  let s450 := next (put s443 .r10 (addr a.overrideHash.w2)) 7
  have st443 : step i443 s443 = s450 := by
    refine Eq.trans (movRead s443 .r10 .rcx (addr 1000) 7 H443.live) ?_
    rw [ptr443,val443] <;> rfl
  have f443 : Link e m a s443 s450 443 i443 [⟨false,addr (a.config+1000),8⟩] :=
    link ha (s := s443) H443 img443 rfl (by change 443 + 7 ≤ 474;decide) st443 rfl rfl rfl (by
      change [DataAccess.mk false (s443.regs.get .rcx + 0#64 + addr 1000) 8] = _
      rw [BitVec.add_zero,ptr443])
  have H450 : At e s450 450 s450.mem := by
    refine ⟨H443.live,?_,rfl,?_,H443.direction,H443.fp⟩
    · change s443.rip + addr 7 = _;rw [H443.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H443.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s450 s443 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img450 : bytesLoaded (imageBytes (shape a)) e.base s450.mem := img443
  let s453 := compared s450
  have st450 : step i450 s450 = s453 := doCmp _ H450.live
  have f450 : Link e m a s450 s453 450 i450 [] :=
    link ha (s := s450) H450 img450 rfl (by change 450 + 3 ≤ 474;decide) st450 rfl rfl rfl rfl
  have H453 : At e s453 453 s453.mem := by
    refine ⟨H450.live,?_,rfl,?_,H450.direction,H450.fp⟩
    · change s450.rip + addr 3 = _;rw [H450.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H450.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s453 s450 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img453 : bytesLoaded (imageBytes (shape a)) e.base s453.mem := img450
  have flag453 : Cc.eval .ne s453.flags = decide (a.payloadHash.w2 ≠ a.overrideHash.w2) := by
    change Cc.eval .ne (Flags.sub .q (s450.regs.get .r9) (s450.regs.get .r10) s450.flags) = _
    rw [(show s450.regs.get .r9 = addr a.payloadHash.w2 from rfl),(show s450.regs.get .r10 = addr a.overrideHash.w2 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readPayloadHash2 he).bound,addr_exact (readOverrideHash2 he).bound] <;> omega
  let s455 := {s453 with rip := e.base + addr (if decide (a.payloadHash.w2 ≠ a.overrideHash.w2) then 381 else 455)}
  have st453 : step i453 s453 = s455 :=
    branchStep (len := 2) (off := 453) (d := 18446744073709551542) (dst := 381) .ne e H453.pc H453.live
      (bytesLoaded_canonical_at img453 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag453
  have f453 : Link e m a s453 s455 453 i453 [] :=
    link ha (s := s453) H453 img453 rfl (by change 453 + 2 ≤ 474;decide) st453 rfl rfl rfl rfl
  have img455 : bytesLoaded (imageBytes (shape a)) e.base s455.mem := img453
  by_cases no453 : a.payloadHash.w2 ≠ a.overrideHash.w2
  · have taken : At e s455 381 s455.mem :=
      ⟨H453.live,by unfold s455;rw [decide_eq_true no453];rfl,rfl,H453.regs,H453.direction,H453.fp⟩
    rw [ite_eq_left no453] at ok ⊢
    exact f439 (f443 (f450 (f453 (finishBad he ha s455 taken img455 (show Post m a 47 s439.mem.read by rw [mem];exact ok)))))
  have H455 : At e s455 455 s455.mem :=
    ⟨H453.live,by unfold s455;rw [decide_eq_false no453];rfl,rfl,H453.regs,H453.direction,H453.fp⟩
  rw [ite_eq_right no453] at ok ⊢
  exact f439 (f443 (f450 (f453 (stageOverride3 he ha s455 H455 img455 mem v0 v1 v2 v3 v4 ok))))

private theorem stageOverride1 (he : Entry m a) (ha : admitted e m a)
    (s423 : Cpu) (H423 : At e s423 423 s423.mem)
    (img423 : bytesLoaded (imageBytes (shape a)) e.base s423.mem) (mem : s423.mem.read = m)
    (v0 : s423.regs.get .rdi = addr a.block)
    (v1 : s423.regs.get .rsi = addr a.terminal)
    (v2 : s423.regs.get .rdx = addr a.parent)
    (v3 : s423.regs.get .rcx = addr a.config)
    (v4 : s423.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultOverride1 a) m) : Tracks e m a s423 (pathOverride1 e a) := by
  unfold pathOverride1
  unfold resultOverride1 at ok
  have ptr423 : s423.regs.get .r8 + addr 16 = addr ((payload a)+16) := by
    rw [(show s423.regs.get .r8 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl
  have val423 : s423.mem.readSize .q (addr ((payload a)+16)) = addr a.payloadHash.w1 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPayloadHash1 he).fit,
      show s423.mem.read = m from mem,(readPayloadHash1 he).value]
  let s427 := next (put s423 .r9 (addr a.payloadHash.w1)) 4
  have st423 : step i423 s423 = s427 := by
    refine Eq.trans (movRead s423 .r9 .r8 (addr 16) 4 H423.live) ?_
    rw [ptr423,val423] <;> rfl
  have f423 : Link e m a s423 s427 423 i423 [⟨false,addr ((payload a)+16),8⟩] :=
    link ha (s := s423) H423 img423 rfl (by change 423 + 4 ≤ 474;decide) st423 rfl rfl rfl (by
      change [DataAccess.mk false (s423.regs.get .r8 + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr423])
  have H427 : At e s427 427 s427.mem := by
    refine ⟨H423.live,?_,rfl,?_,H423.direction,H423.fp⟩
    · change s423.rip + addr 4 = _;rw [H423.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H423.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s427 s423 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img427 : bytesLoaded (imageBytes (shape a)) e.base s427.mem := img423
  have ptr427 : s427.regs.get .rcx + addr 992 = addr (a.config+992) := by
    rw [(show s427.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val427 : s427.mem.readSize .q (addr (a.config+992)) = addr a.overrideHash.w1 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readOverrideHash1 he).fit,
      show s427.mem.read = m from mem,(readOverrideHash1 he).value]
  let s434 := next (put s427 .r10 (addr a.overrideHash.w1)) 7
  have st427 : step i427 s427 = s434 := by
    refine Eq.trans (movRead s427 .r10 .rcx (addr 992) 7 H427.live) ?_
    rw [ptr427,val427] <;> rfl
  have f427 : Link e m a s427 s434 427 i427 [⟨false,addr (a.config+992),8⟩] :=
    link ha (s := s427) H427 img427 rfl (by change 427 + 7 ≤ 474;decide) st427 rfl rfl rfl (by
      change [DataAccess.mk false (s427.regs.get .rcx + 0#64 + addr 992) 8] = _
      rw [BitVec.add_zero,ptr427])
  have H434 : At e s434 434 s434.mem := by
    refine ⟨H427.live,?_,rfl,?_,H427.direction,H427.fp⟩
    · change s427.rip + addr 7 = _;rw [H427.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H427.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s434 s427 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img434 : bytesLoaded (imageBytes (shape a)) e.base s434.mem := img427
  let s437 := compared s434
  have st434 : step i434 s434 = s437 := doCmp _ H434.live
  have f434 : Link e m a s434 s437 434 i434 [] :=
    link ha (s := s434) H434 img434 rfl (by change 434 + 3 ≤ 474;decide) st434 rfl rfl rfl rfl
  have H437 : At e s437 437 s437.mem := by
    refine ⟨H434.live,?_,rfl,?_,H434.direction,H434.fp⟩
    · change s434.rip + addr 3 = _;rw [H434.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H434.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s437 s434 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img437 : bytesLoaded (imageBytes (shape a)) e.base s437.mem := img434
  have flag437 : Cc.eval .ne s437.flags = decide (a.payloadHash.w1 ≠ a.overrideHash.w1) := by
    change Cc.eval .ne (Flags.sub .q (s434.regs.get .r9) (s434.regs.get .r10) s434.flags) = _
    rw [(show s434.regs.get .r9 = addr a.payloadHash.w1 from rfl),(show s434.regs.get .r10 = addr a.overrideHash.w1 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readPayloadHash1 he).bound,addr_exact (readOverrideHash1 he).bound] <;> omega
  let s439 := {s437 with rip := e.base + addr (if decide (a.payloadHash.w1 ≠ a.overrideHash.w1) then 381 else 439)}
  have st437 : step i437 s437 = s439 :=
    branchStep (len := 2) (off := 437) (d := 18446744073709551558) (dst := 381) .ne e H437.pc H437.live
      (bytesLoaded_canonical_at img437 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag437
  have f437 : Link e m a s437 s439 437 i437 [] :=
    link ha (s := s437) H437 img437 rfl (by change 437 + 2 ≤ 474;decide) st437 rfl rfl rfl rfl
  have img439 : bytesLoaded (imageBytes (shape a)) e.base s439.mem := img437
  by_cases no437 : a.payloadHash.w1 ≠ a.overrideHash.w1
  · have taken : At e s439 381 s439.mem :=
      ⟨H437.live,by unfold s439;rw [decide_eq_true no437];rfl,rfl,H437.regs,H437.direction,H437.fp⟩
    rw [ite_eq_left no437] at ok ⊢
    exact f423 (f427 (f434 (f437 (finishBad he ha s439 taken img439 (show Post m a 47 s423.mem.read by rw [mem];exact ok)))))
  have H439 : At e s439 439 s439.mem :=
    ⟨H437.live,by unfold s439;rw [decide_eq_false no437];rfl,rfl,H437.regs,H437.direction,H437.fp⟩
  rw [ite_eq_right no437] at ok ⊢
  exact f423 (f427 (f434 (f437 (stageOverride2 he ha s439 H439 img439 mem v0 v1 v2 v3 v4 ok))))

private theorem stageOverride0 (he : Entry m a) (ha : admitted e m a)
    (s407 : Cpu) (H407 : At e s407 407 s407.mem)
    (img407 : bytesLoaded (imageBytes (shape a)) e.base s407.mem) (mem : s407.mem.read = m)
    (v0 : s407.regs.get .rdi = addr a.block)
    (v1 : s407.regs.get .rsi = addr a.terminal)
    (v2 : s407.regs.get .rdx = addr a.parent)
    (v3 : s407.regs.get .rcx = addr a.config)
    (v4 : s407.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultOverride0 a) m) : Tracks e m a s407 (pathOverride0 e a) := by
  unfold pathOverride0
  unfold resultOverride0 at ok
  have ptr407 : s407.regs.get .r8 + addr 8 = addr ((payload a)+8) := by
    rw [(show s407.regs.get .r8 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl
  have val407 : s407.mem.readSize .q (addr ((payload a)+8)) = addr a.payloadHash.w0 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPayloadHash0 he).fit,
      show s407.mem.read = m from mem,(readPayloadHash0 he).value]
  let s411 := next (put s407 .r9 (addr a.payloadHash.w0)) 4
  have st407 : step i407 s407 = s411 := by
    refine Eq.trans (movRead s407 .r9 .r8 (addr 8) 4 H407.live) ?_
    rw [ptr407,val407] <;> rfl
  have f407 : Link e m a s407 s411 407 i407 [⟨false,addr ((payload a)+8),8⟩] :=
    link ha (s := s407) H407 img407 rfl (by change 407 + 4 ≤ 474;decide) st407 rfl rfl rfl (by
      change [DataAccess.mk false (s407.regs.get .r8 + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr407])
  have H411 : At e s411 411 s411.mem := by
    refine ⟨H407.live,?_,rfl,?_,H407.direction,H407.fp⟩
    · change s407.rip + addr 4 = _;rw [H407.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H407.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s411 s407 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img411 : bytesLoaded (imageBytes (shape a)) e.base s411.mem := img407
  have ptr411 : s411.regs.get .rcx + addr 984 = addr (a.config+984) := by
    rw [(show s411.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val411 : s411.mem.readSize .q (addr (a.config+984)) = addr a.overrideHash.w0 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readOverrideHash0 he).fit,
      show s411.mem.read = m from mem,(readOverrideHash0 he).value]
  let s418 := next (put s411 .r10 (addr a.overrideHash.w0)) 7
  have st411 : step i411 s411 = s418 := by
    refine Eq.trans (movRead s411 .r10 .rcx (addr 984) 7 H411.live) ?_
    rw [ptr411,val411] <;> rfl
  have f411 : Link e m a s411 s418 411 i411 [⟨false,addr (a.config+984),8⟩] :=
    link ha (s := s411) H411 img411 rfl (by change 411 + 7 ≤ 474;decide) st411 rfl rfl rfl (by
      change [DataAccess.mk false (s411.regs.get .rcx + 0#64 + addr 984) 8] = _
      rw [BitVec.add_zero,ptr411])
  have H418 : At e s418 418 s418.mem := by
    refine ⟨H411.live,?_,rfl,?_,H411.direction,H411.fp⟩
    · change s411.rip + addr 7 = _;rw [H411.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H411.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s418 s411 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img418 : bytesLoaded (imageBytes (shape a)) e.base s418.mem := img411
  let s421 := compared s418
  have st418 : step i418 s418 = s421 := doCmp _ H418.live
  have f418 : Link e m a s418 s421 418 i418 [] :=
    link ha (s := s418) H418 img418 rfl (by change 418 + 3 ≤ 474;decide) st418 rfl rfl rfl rfl
  have H421 : At e s421 421 s421.mem := by
    refine ⟨H418.live,?_,rfl,?_,H418.direction,H418.fp⟩
    · change s418.rip + addr 3 = _;rw [H418.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H418.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s421 s418 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img421 : bytesLoaded (imageBytes (shape a)) e.base s421.mem := img418
  have flag421 : Cc.eval .ne s421.flags = decide (a.payloadHash.w0 ≠ a.overrideHash.w0) := by
    change Cc.eval .ne (Flags.sub .q (s418.regs.get .r9) (s418.regs.get .r10) s418.flags) = _
    rw [(show s418.regs.get .r9 = addr a.payloadHash.w0 from rfl),(show s418.regs.get .r10 = addr a.overrideHash.w0 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readPayloadHash0 he).bound,addr_exact (readOverrideHash0 he).bound] <;> omega
  let s423 := {s421 with rip := e.base + addr (if decide (a.payloadHash.w0 ≠ a.overrideHash.w0) then 381 else 423)}
  have st421 : step i421 s421 = s423 :=
    branchStep (len := 2) (off := 421) (d := 18446744073709551574) (dst := 381) .ne e H421.pc H421.live
      (bytesLoaded_canonical_at img421 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag421
  have f421 : Link e m a s421 s423 421 i421 [] :=
    link ha (s := s421) H421 img421 rfl (by change 421 + 2 ≤ 474;decide) st421 rfl rfl rfl rfl
  have img423 : bytesLoaded (imageBytes (shape a)) e.base s423.mem := img421
  by_cases no421 : a.payloadHash.w0 ≠ a.overrideHash.w0
  · have taken : At e s423 381 s423.mem :=
      ⟨H421.live,by unfold s423;rw [decide_eq_true no421];rfl,rfl,H421.regs,H421.direction,H421.fp⟩
    rw [ite_eq_left no421] at ok ⊢
    exact f407 (f411 (f418 (f421 (finishBad he ha s423 taken img423 (show Post m a 47 s407.mem.read by rw [mem];exact ok)))))
  have H423 : At e s423 423 s423.mem :=
    ⟨H421.live,by unfold s423;rw [decide_eq_false no421];rfl,rfl,H421.regs,H421.direction,H421.fp⟩
  rw [ite_eq_right no421] at ok ⊢
  exact f407 (f411 (f418 (f421 (stageOverride1 he ha s423 H423 img423 mem v0 v1 v2 v3 v4 ok))))

private theorem stageActivation (he : Entry m a) (ha : admitted e m a)
    (s387 : Cpu) (H387 : At e s387 387 s387.mem)
    (img387 : bytesLoaded (imageBytes (shape a)) e.base s387.mem) (mem : s387.mem.read = m)
    (v0 : s387.regs.get .rdi = addr a.block)
    (v1 : s387.regs.get .rsi = addr a.terminal)
    (v2 : s387.regs.get .rdx = addr a.parent)
    (v3 : s387.regs.get .rcx = addr a.config)
    (v4 : s387.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultActivation a) m) : Tracks e m a s387 (pathActivation e a) := by
  unfold pathActivation
  unfold resultActivation at ok
  have ptr387 : s387.regs.get .rdi + addr 8 = addr (a.block+8) := by
    rw [(show s387.regs.get .rdi = addr a.block from v0),← BitVec.ofNat_add] <;> rfl
  have val387 : s387.mem.readSize .q (addr (a.block+8)) = addr a.slot := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readSlot he).fit,
      show s387.mem.read = m from mem,(readSlot he).value]
  let s391 := next (put s387 .r9 (addr a.slot)) 4
  have st387 : step i387 s387 = s391 := by
    refine Eq.trans (movRead s387 .r9 .rdi (addr 8) 4 H387.live) ?_
    rw [ptr387,val387] <;> rfl
  have f387 : Link e m a s387 s391 387 i387 [⟨false,addr (a.block+8),8⟩] :=
    link ha (s := s387) H387 img387 rfl (by change 387 + 4 ≤ 474;decide) st387 rfl rfl rfl (by
      change [DataAccess.mk false (s387.regs.get .rdi + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr387])
  have H391 : At e s391 391 s391.mem := by
    refine ⟨H387.live,?_,rfl,?_,H387.direction,H387.fp⟩
    · change s387.rip + addr 4 = _;rw [H387.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H387.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s391 s387 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img391 : bytesLoaded (imageBytes (shape a)) e.base s391.mem := img387
  let s395 := shifted (shape a) s391
  have st391 : step (i391 (shape a)) s391 = s395 := doShift _ _ H391.live
  have arg395 : s395.regs.get .r9 = addr (epoch a) := by
    change s391.regs.get .r9 >>> ComputeEpochAtSlot.log2SlotsPerEpoch a.preset = _
    rw [(show s391.regs.get .r9 = addr a.slot from rfl),epochShift he]
  have f391 : Link e m a s391 s395 391 (i391 (shape a)) [] :=
    link ha (s := s391) H391 img391 rfl (by change 391 + 4 ≤ 474;decide) st391 rfl rfl rfl rfl
  have H395 : At e s395 395 s395.mem := by
    refine ⟨H391.live,?_,rfl,?_,H391.direction,H391.fp⟩
    · change s391.rip + addr 4 = _;rw [H391.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H391.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s395 s391 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img395 : bytesLoaded (imageBytes (shape a)) e.base s395.mem := img391
  have ptr395 : s395.regs.get .rcx + addr 1016 = addr (a.config+1016) := by
    rw [(show s395.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val395 : s395.mem.readSize .q (addr (a.config+1016)) = addr a.activation := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readActivation he).fit,
      show s395.mem.read = m from mem,(readActivation he).value]
  let s402 := next (put s395 .r10 (addr a.activation)) 7
  have st395 : step i395 s395 = s402 := by
    refine Eq.trans (movRead s395 .r10 .rcx (addr 1016) 7 H395.live) ?_
    rw [ptr395,val395] <;> rfl
  have f395 : Link e m a s395 s402 395 i395 [⟨false,addr (a.config+1016),8⟩] :=
    link ha (s := s395) H395 img395 rfl (by change 395 + 7 ≤ 474;decide) st395 rfl rfl rfl (by
      change [DataAccess.mk false (s395.regs.get .rcx + 0#64 + addr 1016) 8] = _
      rw [BitVec.add_zero,ptr395])
  have H402 : At e s402 402 s402.mem := by
    refine ⟨H395.live,?_,rfl,?_,H395.direction,H395.fp⟩
    · change s395.rip + addr 7 = _;rw [H395.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H395.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s402 s395 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img402 : bytesLoaded (imageBytes (shape a)) e.base s402.mem := img395
  let s405 := compared s402
  have st402 : step i402 s402 = s405 := doCmp _ H402.live
  have f402 : Link e m a s402 s405 402 i402 [] :=
    link ha (s := s402) H402 img402 rfl (by change 402 + 3 ≤ 474;decide) st402 rfl rfl rfl rfl
  have H405 : At e s405 405 s405.mem := by
    refine ⟨H402.live,?_,rfl,?_,H402.direction,H402.fp⟩
    · change s402.rip + addr 3 = _;rw [H402.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H402.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s405 s402 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img405 : bytesLoaded (imageBytes (shape a)) e.base s405.mem := img402
  have flag405 : Cc.eval .b s405.flags = decide (epoch a < a.activation) := by
    change Cc.eval .b (Flags.sub .q (s402.regs.get .r9) (s402.regs.get .r10) s402.flags) = _
    rw [(show s402.regs.get .r9 = addr (epoch a) from arg395),(show s402.regs.get .r10 = addr a.activation from rfl)]
    exact isLower (epochBound he) (readActivation he).bound _
  let s407 := {s405 with rip := e.base + addr (if decide (epoch a < a.activation) then 381 else 407)}
  have st405 : step i405 s405 = s407 :=
    branchStep (len := 2) (off := 405) (d := 18446744073709551590) (dst := 381) .b e H405.pc H405.live
      (bytesLoaded_canonical_at img405 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag405
  have f405 : Link e m a s405 s407 405 i405 [] :=
    link ha (s := s405) H405 img405 rfl (by change 405 + 2 ≤ 474;decide) st405 rfl rfl rfl rfl
  have img407 : bytesLoaded (imageBytes (shape a)) e.base s407.mem := img405
  by_cases no405 : epoch a < a.activation
  · have taken : At e s407 381 s407.mem :=
      ⟨H405.live,by unfold s407;rw [decide_eq_true no405];rfl,rfl,H405.regs,H405.direction,H405.fp⟩
    rw [ite_eq_left no405] at ok ⊢
    exact f387 (f391 (f395 (f402 (f405 (finishBad he ha s407 taken img407 (show Post m a 47 s387.mem.read by rw [mem];exact ok))))))
  have H407 : At e s407 407 s407.mem :=
    ⟨H405.live,by unfold s407;rw [decide_eq_false no405];rfl,rfl,H405.regs,H405.direction,H405.fp⟩
  rw [ite_eq_right no405] at ok ⊢
  exact f387 (f391 (f395 (f402 (f405 (stageOverride0 he ha s407 H407 img407 mem v0 v1 v2 v3 v4 ok)))))

private theorem stagePrior0 (he : Entry m a) (ha : admitted e m a) (_ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s365 : Cpu) (H365 : At e s365 365 s365.mem)
    (img365 : bytesLoaded (imageBytes (shape a)) e.base s365.mem) (mem : s365.mem.read = m)
    (_v0 : s365.regs.get .rdi = addr a.block)
    (_v1 : s365.regs.get .rsi = addr a.terminal)
    (v2 : s365.regs.get .rdx = addr a.parent)
    (v3 : s365.regs.get .rcx = addr a.config)
    (_v4 : s365.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultPrior0 a) m) : Tracks e m a s365 (pathPrior0 e a) := by
  unfold pathPrior0
  unfold resultPrior0 at ok
  have ptr365 : s365.regs.get .rdx + addr 64 = addr (a.parent+64) := by
    rw [(show s365.regs.get .rdx = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl
  have val365 : s365.mem.readSize .q (addr (a.parent+64)) = addr a.earlier.w0 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readEarlier0 he hp).fit,
      show s365.mem.read = m from mem,(readEarlier0 he hp).value]
  let s369 := next (put s365 .r9 (addr a.earlier.w0)) 4
  have st365 : step i365 s365 = s369 := by
    refine Eq.trans (movRead s365 .r9 .rdx (addr 64) 4 H365.live) ?_
    rw [ptr365,val365] <;> rfl
  have f365 : Link e m a s365 s369 365 i365 [⟨false,addr (a.parent+64),8⟩] :=
    link ha (s := s365) H365 img365 rfl (by change 365 + 4 ≤ 474;decide) st365 rfl rfl rfl (by
      change [DataAccess.mk false (s365.regs.get .rdx + 0#64 + addr 64) 8] = _
      rw [BitVec.add_zero,ptr365])
  have H369 : At e s369 369 s369.mem := by
    refine ⟨H365.live,?_,rfl,?_,H365.direction,H365.fp⟩
    · change s365.rip + addr 4 = _;rw [H365.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H365.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s369 s365 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img369 : bytesLoaded (imageBytes (shape a)) e.base s369.mem := img365
  have ptr369 : s369.regs.get .rcx + addr 952 = addr (a.config+952) := by
    rw [(show s369.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val369 : s369.mem.readSize .q (addr (a.config+952)) = addr a.threshold.w0 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readThreshold0 he).fit,
      show s369.mem.read = m from mem,(readThreshold0 he).value]
  let s376 := next (put s369 .r10 (addr a.threshold.w0)) 7
  have st369 : step i369 s369 = s376 := by
    refine Eq.trans (movRead s369 .r10 .rcx (addr 952) 7 H369.live) ?_
    rw [ptr369,val369] <;> rfl
  have f369 : Link e m a s369 s376 369 i369 [⟨false,addr (a.config+952),8⟩] :=
    link ha (s := s369) H369 img369 rfl (by change 369 + 7 ≤ 474;decide) st369 rfl rfl rfl (by
      change [DataAccess.mk false (s369.regs.get .rcx + 0#64 + addr 952) 8] = _
      rw [BitVec.add_zero,ptr369])
  have H376 : At e s376 376 s376.mem := by
    refine ⟨H369.live,?_,rfl,?_,H369.direction,H369.fp⟩
    · change s369.rip + addr 7 = _;rw [H369.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H369.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s376 s369 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img376 : bytesLoaded (imageBytes (shape a)) e.base s376.mem := img369
  let s379 := compared s376
  have st376 : step i376 s376 = s379 := doCmp _ H376.live
  have f376 : Link e m a s376 s379 376 i376 [] :=
    link ha (s := s376) H376 img376 rfl (by change 376 + 3 ≤ 474;decide) st376 rfl rfl rfl rfl
  have H379 : At e s379 379 s379.mem := by
    refine ⟨H376.live,?_,rfl,?_,H376.direction,H376.fp⟩
    · change s376.rip + addr 3 = _;rw [H376.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H376.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s379 s376 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img379 : bytesLoaded (imageBytes (shape a)) e.base s379.mem := img376
  have flag379 : Cc.eval .b s379.flags = decide (a.earlier.w0 < a.threshold.w0) := by
    change Cc.eval .b (Flags.sub .q (s376.regs.get .r9) (s376.regs.get .r10) s376.flags) = _
    rw [(show s376.regs.get .r9 = addr a.earlier.w0 from rfl),(show s376.regs.get .r10 = addr a.threshold.w0 from rfl)]
    exact isLower (readEarlier0 he hp).bound (readThreshold0 he).bound _
  let s381 := {s379 with rip := e.base + addr (if decide (a.earlier.w0 < a.threshold.w0) then 471 else 381)}
  have st379 : step i379 s379 = s381 :=
    branchStep (len := 2) (off := 379) (d := 90) (dst := 471) .b e H379.pc H379.live
      (bytesLoaded_canonical_at img379 471 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag379
  have f379 : Link e m a s379 s381 379 i379 [] :=
    link ha (s := s379) H379 img379 rfl (by change 379 + 2 ≤ 474;decide) st379 rfl rfl rfl rfl
  have img381 : bytesLoaded (imageBytes (shape a)) e.base s381.mem := img379
  by_cases no379 : a.earlier.w0 < a.threshold.w0
  · have taken : At e s381 471 s381.mem :=
      ⟨H379.live,by unfold s381;rw [decide_eq_true no379];rfl,rfl,H379.regs,H379.direction,H379.fp⟩
    rw [ite_eq_left no379] at ok ⊢
    exact f365 (f369 (f376 (f379 (finishOk he ha s381 taken img381 (show Post m a 0 s365.mem.read by rw [mem];exact ok)))))
  have H381 : At e s381 381 s381.mem :=
    ⟨H379.live,by unfold s381;rw [decide_eq_false no379];rfl,rfl,H379.regs,H379.direction,H379.fp⟩
  rw [ite_eq_right no379] at ok ⊢
  exact f365 (f369 (f376 (f379 (finishBad he ha s381 H381 img381 (show Post m a 47 s365.mem.read by rw [mem];exact ok)))))

private theorem stagePrior1 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s347 : Cpu) (H347 : At e s347 347 s347.mem)
    (img347 : bytesLoaded (imageBytes (shape a)) e.base s347.mem) (mem : s347.mem.read = m)
    (v0 : s347.regs.get .rdi = addr a.block)
    (v1 : s347.regs.get .rsi = addr a.terminal)
    (v2 : s347.regs.get .rdx = addr a.parent)
    (v3 : s347.regs.get .rcx = addr a.config)
    (v4 : s347.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultPrior1 a) m) : Tracks e m a s347 (pathPrior1 e a) := by
  unfold pathPrior1
  unfold resultPrior1 at ok
  have ptr347 : s347.regs.get .rdx + addr 72 = addr (a.parent+72) := by
    rw [(show s347.regs.get .rdx = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl
  have val347 : s347.mem.readSize .q (addr (a.parent+72)) = addr a.earlier.w1 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readEarlier1 he hp).fit,
      show s347.mem.read = m from mem,(readEarlier1 he hp).value]
  let s351 := next (put s347 .r9 (addr a.earlier.w1)) 4
  have st347 : step i347 s347 = s351 := by
    refine Eq.trans (movRead s347 .r9 .rdx (addr 72) 4 H347.live) ?_
    rw [ptr347,val347] <;> rfl
  have f347 : Link e m a s347 s351 347 i347 [⟨false,addr (a.parent+72),8⟩] :=
    link ha (s := s347) H347 img347 rfl (by change 347 + 4 ≤ 474;decide) st347 rfl rfl rfl (by
      change [DataAccess.mk false (s347.regs.get .rdx + 0#64 + addr 72) 8] = _
      rw [BitVec.add_zero,ptr347])
  have H351 : At e s351 351 s351.mem := by
    refine ⟨H347.live,?_,rfl,?_,H347.direction,H347.fp⟩
    · change s347.rip + addr 4 = _;rw [H347.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H347.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s351 s347 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img351 : bytesLoaded (imageBytes (shape a)) e.base s351.mem := img347
  have ptr351 : s351.regs.get .rcx + addr 960 = addr (a.config+960) := by
    rw [(show s351.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val351 : s351.mem.readSize .q (addr (a.config+960)) = addr a.threshold.w1 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readThreshold1 he).fit,
      show s351.mem.read = m from mem,(readThreshold1 he).value]
  let s358 := next (put s351 .r10 (addr a.threshold.w1)) 7
  have st351 : step i351 s351 = s358 := by
    refine Eq.trans (movRead s351 .r10 .rcx (addr 960) 7 H351.live) ?_
    rw [ptr351,val351] <;> rfl
  have f351 : Link e m a s351 s358 351 i351 [⟨false,addr (a.config+960),8⟩] :=
    link ha (s := s351) H351 img351 rfl (by change 351 + 7 ≤ 474;decide) st351 rfl rfl rfl (by
      change [DataAccess.mk false (s351.regs.get .rcx + 0#64 + addr 960) 8] = _
      rw [BitVec.add_zero,ptr351])
  have H358 : At e s358 358 s358.mem := by
    refine ⟨H351.live,?_,rfl,?_,H351.direction,H351.fp⟩
    · change s351.rip + addr 7 = _;rw [H351.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H351.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s358 s351 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img358 : bytesLoaded (imageBytes (shape a)) e.base s358.mem := img351
  let s361 := compared s358
  have st358 : step i358 s358 = s361 := doCmp _ H358.live
  have f358 : Link e m a s358 s361 358 i358 [] :=
    link ha (s := s358) H358 img358 rfl (by change 358 + 3 ≤ 474;decide) st358 rfl rfl rfl rfl
  have H361 : At e s361 361 s361.mem := by
    refine ⟨H358.live,?_,rfl,?_,H358.direction,H358.fp⟩
    · change s358.rip + addr 3 = _;rw [H358.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H358.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s361 s358 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img361 : bytesLoaded (imageBytes (shape a)) e.base s361.mem := img358
  have flag361 : Cc.eval .b s361.flags = decide (a.earlier.w1 < a.threshold.w1) := by
    change Cc.eval .b (Flags.sub .q (s358.regs.get .r9) (s358.regs.get .r10) s358.flags) = _
    rw [(show s358.regs.get .r9 = addr a.earlier.w1 from rfl),(show s358.regs.get .r10 = addr a.threshold.w1 from rfl)]
    exact isLower (readEarlier1 he hp).bound (readThreshold1 he).bound _
  let s363 := {s361 with rip := e.base + addr (if decide (a.earlier.w1 < a.threshold.w1) then 471 else 363)}
  have st361 : step i361 s361 = s363 :=
    branchStep (len := 2) (off := 361) (d := 108) (dst := 471) .b e H361.pc H361.live
      (bytesLoaded_canonical_at img361 471 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag361
  have f361 : Link e m a s361 s363 361 i361 [] :=
    link ha (s := s361) H361 img361 rfl (by change 361 + 2 ≤ 474;decide) st361 rfl rfl rfl rfl
  have img363 : bytesLoaded (imageBytes (shape a)) e.base s363.mem := img361
  by_cases no361 : a.earlier.w1 < a.threshold.w1
  · have taken : At e s363 471 s363.mem :=
      ⟨H361.live,by unfold s363;rw [decide_eq_true no361];rfl,rfl,H361.regs,H361.direction,H361.fp⟩
    rw [ite_eq_left no361] at ok ⊢
    exact f347 (f351 (f358 (f361 (finishOk he ha s363 taken img363 (show Post m a 0 s347.mem.read by rw [mem];exact ok)))))
  have H363 : At e s363 363 s363.mem :=
    ⟨H361.live,by unfold s363;rw [decide_eq_false no361];rfl,rfl,H361.regs,H361.direction,H361.fp⟩
  rw [ite_eq_right no361] at ok ⊢
  have flag363 : Cc.eval .ne s363.flags = decide (a.threshold.w1 < a.earlier.w1) := by
    change Cc.eval .ne (Flags.sub .q (s358.regs.get .r9) (s358.regs.get .r10) s358.flags) = _
    rw [(show s358.regs.get .r9 = addr a.earlier.w1 from rfl),(show s358.regs.get .r10 = addr a.threshold.w1 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readEarlier1 he hp).bound,addr_exact (readThreshold1 he).bound] <;> omega
  let s365 := {s363 with rip := e.base + addr (if decide (a.threshold.w1 < a.earlier.w1) then 381 else 365)}
  have st363 : step i363 s363 = s365 :=
    branchStep (len := 2) (off := 363) (d := 16) (dst := 381) .ne e H363.pc H363.live
      (bytesLoaded_canonical_at img363 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag363
  have f363 : Link e m a s363 s365 363 i363 [] :=
    link ha (s := s363) H363 img363 rfl (by change 363 + 2 ≤ 474;decide) st363 rfl rfl rfl rfl
  have img365 : bytesLoaded (imageBytes (shape a)) e.base s365.mem := img363
  by_cases no363 : a.threshold.w1 < a.earlier.w1
  · have taken : At e s365 381 s365.mem :=
      ⟨H363.live,by unfold s365;rw [decide_eq_true no363];rfl,rfl,H363.regs,H363.direction,H363.fp⟩
    rw [ite_eq_left no363] at ok ⊢
    exact f347 (f351 (f358 (f361 (f363 (finishBad he ha s365 taken img365 (show Post m a 47 s347.mem.read by rw [mem];exact ok))))))
  have H365 : At e s365 365 s365.mem :=
    ⟨H363.live,by unfold s365;rw [decide_eq_false no363];rfl,rfl,H363.regs,H363.direction,H363.fp⟩
  rw [ite_eq_right no363] at ok ⊢
  exact f347 (f351 (f358 (f361 (f363 (stagePrior0 he ha ht hp s365 H365 img365 mem v0 v1 v2 v3 v4 ok)))))

private theorem stagePrior2 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s329 : Cpu) (H329 : At e s329 329 s329.mem)
    (img329 : bytesLoaded (imageBytes (shape a)) e.base s329.mem) (mem : s329.mem.read = m)
    (v0 : s329.regs.get .rdi = addr a.block)
    (v1 : s329.regs.get .rsi = addr a.terminal)
    (v2 : s329.regs.get .rdx = addr a.parent)
    (v3 : s329.regs.get .rcx = addr a.config)
    (v4 : s329.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultPrior2 a) m) : Tracks e m a s329 (pathPrior2 e a) := by
  unfold pathPrior2
  unfold resultPrior2 at ok
  have ptr329 : s329.regs.get .rdx + addr 80 = addr (a.parent+80) := by
    rw [(show s329.regs.get .rdx = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl
  have val329 : s329.mem.readSize .q (addr (a.parent+80)) = addr a.earlier.w2 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readEarlier2 he hp).fit,
      show s329.mem.read = m from mem,(readEarlier2 he hp).value]
  let s333 := next (put s329 .r9 (addr a.earlier.w2)) 4
  have st329 : step i329 s329 = s333 := by
    refine Eq.trans (movRead s329 .r9 .rdx (addr 80) 4 H329.live) ?_
    rw [ptr329,val329] <;> rfl
  have f329 : Link e m a s329 s333 329 i329 [⟨false,addr (a.parent+80),8⟩] :=
    link ha (s := s329) H329 img329 rfl (by change 329 + 4 ≤ 474;decide) st329 rfl rfl rfl (by
      change [DataAccess.mk false (s329.regs.get .rdx + 0#64 + addr 80) 8] = _
      rw [BitVec.add_zero,ptr329])
  have H333 : At e s333 333 s333.mem := by
    refine ⟨H329.live,?_,rfl,?_,H329.direction,H329.fp⟩
    · change s329.rip + addr 4 = _;rw [H329.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H329.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s333 s329 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img333 : bytesLoaded (imageBytes (shape a)) e.base s333.mem := img329
  have ptr333 : s333.regs.get .rcx + addr 968 = addr (a.config+968) := by
    rw [(show s333.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val333 : s333.mem.readSize .q (addr (a.config+968)) = addr a.threshold.w2 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readThreshold2 he).fit,
      show s333.mem.read = m from mem,(readThreshold2 he).value]
  let s340 := next (put s333 .r10 (addr a.threshold.w2)) 7
  have st333 : step i333 s333 = s340 := by
    refine Eq.trans (movRead s333 .r10 .rcx (addr 968) 7 H333.live) ?_
    rw [ptr333,val333] <;> rfl
  have f333 : Link e m a s333 s340 333 i333 [⟨false,addr (a.config+968),8⟩] :=
    link ha (s := s333) H333 img333 rfl (by change 333 + 7 ≤ 474;decide) st333 rfl rfl rfl (by
      change [DataAccess.mk false (s333.regs.get .rcx + 0#64 + addr 968) 8] = _
      rw [BitVec.add_zero,ptr333])
  have H340 : At e s340 340 s340.mem := by
    refine ⟨H333.live,?_,rfl,?_,H333.direction,H333.fp⟩
    · change s333.rip + addr 7 = _;rw [H333.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H333.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s340 s333 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img340 : bytesLoaded (imageBytes (shape a)) e.base s340.mem := img333
  let s343 := compared s340
  have st340 : step i340 s340 = s343 := doCmp _ H340.live
  have f340 : Link e m a s340 s343 340 i340 [] :=
    link ha (s := s340) H340 img340 rfl (by change 340 + 3 ≤ 474;decide) st340 rfl rfl rfl rfl
  have H343 : At e s343 343 s343.mem := by
    refine ⟨H340.live,?_,rfl,?_,H340.direction,H340.fp⟩
    · change s340.rip + addr 3 = _;rw [H340.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H340.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s343 s340 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img343 : bytesLoaded (imageBytes (shape a)) e.base s343.mem := img340
  have flag343 : Cc.eval .b s343.flags = decide (a.earlier.w2 < a.threshold.w2) := by
    change Cc.eval .b (Flags.sub .q (s340.regs.get .r9) (s340.regs.get .r10) s340.flags) = _
    rw [(show s340.regs.get .r9 = addr a.earlier.w2 from rfl),(show s340.regs.get .r10 = addr a.threshold.w2 from rfl)]
    exact isLower (readEarlier2 he hp).bound (readThreshold2 he).bound _
  let s345 := {s343 with rip := e.base + addr (if decide (a.earlier.w2 < a.threshold.w2) then 471 else 345)}
  have st343 : step i343 s343 = s345 :=
    branchStep (len := 2) (off := 343) (d := 126) (dst := 471) .b e H343.pc H343.live
      (bytesLoaded_canonical_at img343 471 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag343
  have f343 : Link e m a s343 s345 343 i343 [] :=
    link ha (s := s343) H343 img343 rfl (by change 343 + 2 ≤ 474;decide) st343 rfl rfl rfl rfl
  have img345 : bytesLoaded (imageBytes (shape a)) e.base s345.mem := img343
  by_cases no343 : a.earlier.w2 < a.threshold.w2
  · have taken : At e s345 471 s345.mem :=
      ⟨H343.live,by unfold s345;rw [decide_eq_true no343];rfl,rfl,H343.regs,H343.direction,H343.fp⟩
    rw [ite_eq_left no343] at ok ⊢
    exact f329 (f333 (f340 (f343 (finishOk he ha s345 taken img345 (show Post m a 0 s329.mem.read by rw [mem];exact ok)))))
  have H345 : At e s345 345 s345.mem :=
    ⟨H343.live,by unfold s345;rw [decide_eq_false no343];rfl,rfl,H343.regs,H343.direction,H343.fp⟩
  rw [ite_eq_right no343] at ok ⊢
  have flag345 : Cc.eval .ne s345.flags = decide (a.threshold.w2 < a.earlier.w2) := by
    change Cc.eval .ne (Flags.sub .q (s340.regs.get .r9) (s340.regs.get .r10) s340.flags) = _
    rw [(show s340.regs.get .r9 = addr a.earlier.w2 from rfl),(show s340.regs.get .r10 = addr a.threshold.w2 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readEarlier2 he hp).bound,addr_exact (readThreshold2 he).bound] <;> omega
  let s347 := {s345 with rip := e.base + addr (if decide (a.threshold.w2 < a.earlier.w2) then 381 else 347)}
  have st345 : step i345 s345 = s347 :=
    branchStep (len := 2) (off := 345) (d := 34) (dst := 381) .ne e H345.pc H345.live
      (bytesLoaded_canonical_at img345 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag345
  have f345 : Link e m a s345 s347 345 i345 [] :=
    link ha (s := s345) H345 img345 rfl (by change 345 + 2 ≤ 474;decide) st345 rfl rfl rfl rfl
  have img347 : bytesLoaded (imageBytes (shape a)) e.base s347.mem := img345
  by_cases no345 : a.threshold.w2 < a.earlier.w2
  · have taken : At e s347 381 s347.mem :=
      ⟨H345.live,by unfold s347;rw [decide_eq_true no345];rfl,rfl,H345.regs,H345.direction,H345.fp⟩
    rw [ite_eq_left no345] at ok ⊢
    exact f329 (f333 (f340 (f343 (f345 (finishBad he ha s347 taken img347 (show Post m a 47 s329.mem.read by rw [mem];exact ok))))))
  have H347 : At e s347 347 s347.mem :=
    ⟨H345.live,by unfold s347;rw [decide_eq_false no345];rfl,rfl,H345.regs,H345.direction,H345.fp⟩
  rw [ite_eq_right no345] at ok ⊢
  exact f329 (f333 (f340 (f343 (f345 (stagePrior1 he ha ht hp s347 H347 img347 mem v0 v1 v2 v3 v4 ok)))))

private theorem stagePrior3 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s307 : Cpu) (H307 : At e s307 307 s307.mem)
    (img307 : bytesLoaded (imageBytes (shape a)) e.base s307.mem) (mem : s307.mem.read = m)
    (v0 : s307.regs.get .rdi = addr a.block)
    (v1 : s307.regs.get .rsi = addr a.terminal)
    (v2 : s307.regs.get .rdx = addr a.parent)
    (v3 : s307.regs.get .rcx = addr a.config)
    (v4 : s307.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultPrior3 a) m) : Tracks e m a s307 (pathPrior3 e a) := by
  unfold pathPrior3
  unfold resultPrior3 at ok
  have ptr307 : s307.regs.get .rdx + addr 88 = addr (a.parent+88) := by
    rw [(show s307.regs.get .rdx = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl
  have val307 : s307.mem.readSize .q (addr (a.parent+88)) = addr a.earlier.w3 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readEarlier3 he hp).fit,
      show s307.mem.read = m from mem,(readEarlier3 he hp).value]
  let s311 := next (put s307 .r9 (addr a.earlier.w3)) 4
  have st307 : step i307 s307 = s311 := by
    refine Eq.trans (movRead s307 .r9 .rdx (addr 88) 4 H307.live) ?_
    rw [ptr307,val307] <;> rfl
  have f307 : Link e m a s307 s311 307 i307 [⟨false,addr (a.parent+88),8⟩] :=
    link ha (s := s307) H307 img307 rfl (by change 307 + 4 ≤ 474;decide) st307 rfl rfl rfl (by
      change [DataAccess.mk false (s307.regs.get .rdx + 0#64 + addr 88) 8] = _
      rw [BitVec.add_zero,ptr307])
  have H311 : At e s311 311 s311.mem := by
    refine ⟨H307.live,?_,rfl,?_,H307.direction,H307.fp⟩
    · change s307.rip + addr 4 = _;rw [H307.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H307.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s311 s307 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img311 : bytesLoaded (imageBytes (shape a)) e.base s311.mem := img307
  have ptr311 : s311.regs.get .rcx + addr 976 = addr (a.config+976) := by
    rw [(show s311.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val311 : s311.mem.readSize .q (addr (a.config+976)) = addr a.threshold.w3 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readThreshold3 he).fit,
      show s311.mem.read = m from mem,(readThreshold3 he).value]
  let s318 := next (put s311 .r10 (addr a.threshold.w3)) 7
  have st311 : step i311 s311 = s318 := by
    refine Eq.trans (movRead s311 .r10 .rcx (addr 976) 7 H311.live) ?_
    rw [ptr311,val311] <;> rfl
  have f311 : Link e m a s311 s318 311 i311 [⟨false,addr (a.config+976),8⟩] :=
    link ha (s := s311) H311 img311 rfl (by change 311 + 7 ≤ 474;decide) st311 rfl rfl rfl (by
      change [DataAccess.mk false (s311.regs.get .rcx + 0#64 + addr 976) 8] = _
      rw [BitVec.add_zero,ptr311])
  have H318 : At e s318 318 s318.mem := by
    refine ⟨H311.live,?_,rfl,?_,H311.direction,H311.fp⟩
    · change s311.rip + addr 7 = _;rw [H311.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H311.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s318 s311 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img318 : bytesLoaded (imageBytes (shape a)) e.base s318.mem := img311
  let s321 := compared s318
  have st318 : step i318 s318 = s321 := doCmp _ H318.live
  have f318 : Link e m a s318 s321 318 i318 [] :=
    link ha (s := s318) H318 img318 rfl (by change 318 + 3 ≤ 474;decide) st318 rfl rfl rfl rfl
  have H321 : At e s321 321 s321.mem := by
    refine ⟨H318.live,?_,rfl,?_,H318.direction,H318.fp⟩
    · change s318.rip + addr 3 = _;rw [H318.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H318.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s321 s318 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img321 : bytesLoaded (imageBytes (shape a)) e.base s321.mem := img318
  have flag321 : Cc.eval .b s321.flags = decide (a.earlier.w3 < a.threshold.w3) := by
    change Cc.eval .b (Flags.sub .q (s318.regs.get .r9) (s318.regs.get .r10) s318.flags) = _
    rw [(show s318.regs.get .r9 = addr a.earlier.w3 from rfl),(show s318.regs.get .r10 = addr a.threshold.w3 from rfl)]
    exact isLower (readEarlier3 he hp).bound (readThreshold3 he).bound _
  let s327 := {s321 with rip := e.base + addr (if decide (a.earlier.w3 < a.threshold.w3) then 471 else 327)}
  have st321 : step i321 s321 = s327 :=
    branchStep (len := 6) (off := 321) (d := 144) (dst := 471) .b e H321.pc H321.live
      (bytesLoaded_canonical_at img321 471 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag321
  have f321 : Link e m a s321 s327 321 i321 [] :=
    link ha (s := s321) H321 img321 rfl (by change 321 + 6 ≤ 474;decide) st321 rfl rfl rfl rfl
  have img327 : bytesLoaded (imageBytes (shape a)) e.base s327.mem := img321
  by_cases no321 : a.earlier.w3 < a.threshold.w3
  · have taken : At e s327 471 s327.mem :=
      ⟨H321.live,by unfold s327;rw [decide_eq_true no321];rfl,rfl,H321.regs,H321.direction,H321.fp⟩
    rw [ite_eq_left no321] at ok ⊢
    exact f307 (f311 (f318 (f321 (finishOk he ha s327 taken img327 (show Post m a 0 s307.mem.read by rw [mem];exact ok)))))
  have H327 : At e s327 327 s327.mem :=
    ⟨H321.live,by unfold s327;rw [decide_eq_false no321];rfl,rfl,H321.regs,H321.direction,H321.fp⟩
  rw [ite_eq_right no321] at ok ⊢
  have flag327 : Cc.eval .ne s327.flags = decide (a.threshold.w3 < a.earlier.w3) := by
    change Cc.eval .ne (Flags.sub .q (s318.regs.get .r9) (s318.regs.get .r10) s318.flags) = _
    rw [(show s318.regs.get .r9 = addr a.earlier.w3 from rfl),(show s318.regs.get .r10 = addr a.threshold.w3 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readEarlier3 he hp).bound,addr_exact (readThreshold3 he).bound] <;> omega
  let s329 := {s327 with rip := e.base + addr (if decide (a.threshold.w3 < a.earlier.w3) then 381 else 329)}
  have st327 : step i327 s327 = s329 :=
    branchStep (len := 2) (off := 327) (d := 52) (dst := 381) .ne e H327.pc H327.live
      (bytesLoaded_canonical_at img327 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag327
  have f327 : Link e m a s327 s329 327 i327 [] :=
    link ha (s := s327) H327 img327 rfl (by change 327 + 2 ≤ 474;decide) st327 rfl rfl rfl rfl
  have img329 : bytesLoaded (imageBytes (shape a)) e.base s329.mem := img327
  by_cases no327 : a.threshold.w3 < a.earlier.w3
  · have taken : At e s329 381 s329.mem :=
      ⟨H327.live,by unfold s329;rw [decide_eq_true no327];rfl,rfl,H327.regs,H327.direction,H327.fp⟩
    rw [ite_eq_left no327] at ok ⊢
    exact f307 (f311 (f318 (f321 (f327 (finishBad he ha s329 taken img329 (show Post m a 47 s307.mem.read by rw [mem];exact ok))))))
  have H329 : At e s329 329 s329.mem :=
    ⟨H327.live,by unfold s329;rw [decide_eq_false no327];rfl,rfl,H327.regs,H327.direction,H327.fp⟩
  rw [ite_eq_right no327] at ok ⊢
  exact f307 (f311 (f318 (f321 (f327 (stagePrior2 he ha ht hp s329 H329 img329 mem v0 v1 v2 v3 v4 ok)))))

private theorem stageReached0 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s291 : Cpu) (H291 : At e s291 291 s291.mem)
    (img291 : bytesLoaded (imageBytes (shape a)) e.base s291.mem) (mem : s291.mem.read = m)
    (v0 : s291.regs.get .rdi = addr a.block)
    (v1 : s291.regs.get .rsi = addr a.terminal)
    (v2 : s291.regs.get .rdx = addr a.parent)
    (v3 : s291.regs.get .rcx = addr a.config)
    (v4 : s291.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultReached0 a) m) : Tracks e m a s291 (pathReached0 e a) := by
  unfold pathReached0
  unfold resultReached0 at ok
  have ptr291 : s291.regs.get .rsi + addr 64 = addr (a.terminal+64) := by
    rw [(show s291.regs.get .rsi = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl
  have val291 : s291.mem.readSize .q (addr (a.terminal+64)) = addr a.total.w0 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readTotal0 he ht).fit,
      show s291.mem.read = m from mem,(readTotal0 he ht).value]
  let s295 := next (put s291 .r9 (addr a.total.w0)) 4
  have st291 : step i291 s291 = s295 := by
    refine Eq.trans (movRead s291 .r9 .rsi (addr 64) 4 H291.live) ?_
    rw [ptr291,val291] <;> rfl
  have f291 : Link e m a s291 s295 291 i291 [⟨false,addr (a.terminal+64),8⟩] :=
    link ha (s := s291) H291 img291 rfl (by change 291 + 4 ≤ 474;decide) st291 rfl rfl rfl (by
      change [DataAccess.mk false (s291.regs.get .rsi + 0#64 + addr 64) 8] = _
      rw [BitVec.add_zero,ptr291])
  have H295 : At e s295 295 s295.mem := by
    refine ⟨H291.live,?_,rfl,?_,H291.direction,H291.fp⟩
    · change s291.rip + addr 4 = _;rw [H291.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H291.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s295 s291 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img295 : bytesLoaded (imageBytes (shape a)) e.base s295.mem := img291
  have ptr295 : s295.regs.get .rcx + addr 952 = addr (a.config+952) := by
    rw [(show s295.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val295 : s295.mem.readSize .q (addr (a.config+952)) = addr a.threshold.w0 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readThreshold0 he).fit,
      show s295.mem.read = m from mem,(readThreshold0 he).value]
  let s302 := next (put s295 .r10 (addr a.threshold.w0)) 7
  have st295 : step i295 s295 = s302 := by
    refine Eq.trans (movRead s295 .r10 .rcx (addr 952) 7 H295.live) ?_
    rw [ptr295,val295] <;> rfl
  have f295 : Link e m a s295 s302 295 i295 [⟨false,addr (a.config+952),8⟩] :=
    link ha (s := s295) H295 img295 rfl (by change 295 + 7 ≤ 474;decide) st295 rfl rfl rfl (by
      change [DataAccess.mk false (s295.regs.get .rcx + 0#64 + addr 952) 8] = _
      rw [BitVec.add_zero,ptr295])
  have H302 : At e s302 302 s302.mem := by
    refine ⟨H295.live,?_,rfl,?_,H295.direction,H295.fp⟩
    · change s295.rip + addr 7 = _;rw [H295.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H295.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s302 s295 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img302 : bytesLoaded (imageBytes (shape a)) e.base s302.mem := img295
  let s305 := compared s302
  have st302 : step i302 s302 = s305 := doCmp _ H302.live
  have f302 : Link e m a s302 s305 302 i302 [] :=
    link ha (s := s302) H302 img302 rfl (by change 302 + 3 ≤ 474;decide) st302 rfl rfl rfl rfl
  have H305 : At e s305 305 s305.mem := by
    refine ⟨H302.live,?_,rfl,?_,H302.direction,H302.fp⟩
    · change s302.rip + addr 3 = _;rw [H302.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H302.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s305 s302 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img305 : bytesLoaded (imageBytes (shape a)) e.base s305.mem := img302
  have flag305 : Cc.eval .b s305.flags = decide (a.total.w0 < a.threshold.w0) := by
    change Cc.eval .b (Flags.sub .q (s302.regs.get .r9) (s302.regs.get .r10) s302.flags) = _
    rw [(show s302.regs.get .r9 = addr a.total.w0 from rfl),(show s302.regs.get .r10 = addr a.threshold.w0 from rfl)]
    exact isLower (readTotal0 he ht).bound (readThreshold0 he).bound _
  let s307 := {s305 with rip := e.base + addr (if decide (a.total.w0 < a.threshold.w0) then 381 else 307)}
  have st305 : step i305 s305 = s307 :=
    branchStep (len := 2) (off := 305) (d := 74) (dst := 381) .b e H305.pc H305.live
      (bytesLoaded_canonical_at img305 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag305
  have f305 : Link e m a s305 s307 305 i305 [] :=
    link ha (s := s305) H305 img305 rfl (by change 305 + 2 ≤ 474;decide) st305 rfl rfl rfl rfl
  have img307 : bytesLoaded (imageBytes (shape a)) e.base s307.mem := img305
  by_cases no305 : a.total.w0 < a.threshold.w0
  · have taken : At e s307 381 s307.mem :=
      ⟨H305.live,by unfold s307;rw [decide_eq_true no305];rfl,rfl,H305.regs,H305.direction,H305.fp⟩
    rw [ite_eq_left no305] at ok ⊢
    exact f291 (f295 (f302 (f305 (finishBad he ha s307 taken img307 (show Post m a 47 s291.mem.read by rw [mem];exact ok)))))
  have H307 : At e s307 307 s307.mem :=
    ⟨H305.live,by unfold s307;rw [decide_eq_false no305];rfl,rfl,H305.regs,H305.direction,H305.fp⟩
  rw [ite_eq_right no305] at ok ⊢
  exact f291 (f295 (f302 (f305 (stagePrior3 he ha ht hp s307 H307 img307 mem v0 v1 v2 v3 v4 ok))))

private theorem stageReached1 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s273 : Cpu) (H273 : At e s273 273 s273.mem)
    (img273 : bytesLoaded (imageBytes (shape a)) e.base s273.mem) (mem : s273.mem.read = m)
    (v0 : s273.regs.get .rdi = addr a.block)
    (v1 : s273.regs.get .rsi = addr a.terminal)
    (v2 : s273.regs.get .rdx = addr a.parent)
    (v3 : s273.regs.get .rcx = addr a.config)
    (v4 : s273.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultReached1 a) m) : Tracks e m a s273 (pathReached1 e a) := by
  unfold pathReached1
  unfold resultReached1 at ok
  have ptr273 : s273.regs.get .rsi + addr 72 = addr (a.terminal+72) := by
    rw [(show s273.regs.get .rsi = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl
  have val273 : s273.mem.readSize .q (addr (a.terminal+72)) = addr a.total.w1 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readTotal1 he ht).fit,
      show s273.mem.read = m from mem,(readTotal1 he ht).value]
  let s277 := next (put s273 .r9 (addr a.total.w1)) 4
  have st273 : step i273 s273 = s277 := by
    refine Eq.trans (movRead s273 .r9 .rsi (addr 72) 4 H273.live) ?_
    rw [ptr273,val273] <;> rfl
  have f273 : Link e m a s273 s277 273 i273 [⟨false,addr (a.terminal+72),8⟩] :=
    link ha (s := s273) H273 img273 rfl (by change 273 + 4 ≤ 474;decide) st273 rfl rfl rfl (by
      change [DataAccess.mk false (s273.regs.get .rsi + 0#64 + addr 72) 8] = _
      rw [BitVec.add_zero,ptr273])
  have H277 : At e s277 277 s277.mem := by
    refine ⟨H273.live,?_,rfl,?_,H273.direction,H273.fp⟩
    · change s273.rip + addr 4 = _;rw [H273.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H273.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s277 s273 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img277 : bytesLoaded (imageBytes (shape a)) e.base s277.mem := img273
  have ptr277 : s277.regs.get .rcx + addr 960 = addr (a.config+960) := by
    rw [(show s277.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val277 : s277.mem.readSize .q (addr (a.config+960)) = addr a.threshold.w1 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readThreshold1 he).fit,
      show s277.mem.read = m from mem,(readThreshold1 he).value]
  let s284 := next (put s277 .r10 (addr a.threshold.w1)) 7
  have st277 : step i277 s277 = s284 := by
    refine Eq.trans (movRead s277 .r10 .rcx (addr 960) 7 H277.live) ?_
    rw [ptr277,val277] <;> rfl
  have f277 : Link e m a s277 s284 277 i277 [⟨false,addr (a.config+960),8⟩] :=
    link ha (s := s277) H277 img277 rfl (by change 277 + 7 ≤ 474;decide) st277 rfl rfl rfl (by
      change [DataAccess.mk false (s277.regs.get .rcx + 0#64 + addr 960) 8] = _
      rw [BitVec.add_zero,ptr277])
  have H284 : At e s284 284 s284.mem := by
    refine ⟨H277.live,?_,rfl,?_,H277.direction,H277.fp⟩
    · change s277.rip + addr 7 = _;rw [H277.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H277.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s284 s277 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img284 : bytesLoaded (imageBytes (shape a)) e.base s284.mem := img277
  let s287 := compared s284
  have st284 : step i284 s284 = s287 := doCmp _ H284.live
  have f284 : Link e m a s284 s287 284 i284 [] :=
    link ha (s := s284) H284 img284 rfl (by change 284 + 3 ≤ 474;decide) st284 rfl rfl rfl rfl
  have H287 : At e s287 287 s287.mem := by
    refine ⟨H284.live,?_,rfl,?_,H284.direction,H284.fp⟩
    · change s284.rip + addr 3 = _;rw [H284.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H284.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s287 s284 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img287 : bytesLoaded (imageBytes (shape a)) e.base s287.mem := img284
  have flag287 : Cc.eval .b s287.flags = decide (a.total.w1 < a.threshold.w1) := by
    change Cc.eval .b (Flags.sub .q (s284.regs.get .r9) (s284.regs.get .r10) s284.flags) = _
    rw [(show s284.regs.get .r9 = addr a.total.w1 from rfl),(show s284.regs.get .r10 = addr a.threshold.w1 from rfl)]
    exact isLower (readTotal1 he ht).bound (readThreshold1 he).bound _
  let s289 := {s287 with rip := e.base + addr (if decide (a.total.w1 < a.threshold.w1) then 381 else 289)}
  have st287 : step i287 s287 = s289 :=
    branchStep (len := 2) (off := 287) (d := 92) (dst := 381) .b e H287.pc H287.live
      (bytesLoaded_canonical_at img287 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag287
  have f287 : Link e m a s287 s289 287 i287 [] :=
    link ha (s := s287) H287 img287 rfl (by change 287 + 2 ≤ 474;decide) st287 rfl rfl rfl rfl
  have img289 : bytesLoaded (imageBytes (shape a)) e.base s289.mem := img287
  by_cases no287 : a.total.w1 < a.threshold.w1
  · have taken : At e s289 381 s289.mem :=
      ⟨H287.live,by unfold s289;rw [decide_eq_true no287];rfl,rfl,H287.regs,H287.direction,H287.fp⟩
    rw [ite_eq_left no287] at ok ⊢
    exact f273 (f277 (f284 (f287 (finishBad he ha s289 taken img289 (show Post m a 47 s273.mem.read by rw [mem];exact ok)))))
  have H289 : At e s289 289 s289.mem :=
    ⟨H287.live,by unfold s289;rw [decide_eq_false no287];rfl,rfl,H287.regs,H287.direction,H287.fp⟩
  rw [ite_eq_right no287] at ok ⊢
  have flag289 : Cc.eval .ne s289.flags = decide (a.threshold.w1 < a.total.w1) := by
    change Cc.eval .ne (Flags.sub .q (s284.regs.get .r9) (s284.regs.get .r10) s284.flags) = _
    rw [(show s284.regs.get .r9 = addr a.total.w1 from rfl),(show s284.regs.get .r10 = addr a.threshold.w1 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readTotal1 he ht).bound,addr_exact (readThreshold1 he).bound] <;> omega
  let s291 := {s289 with rip := e.base + addr (if decide (a.threshold.w1 < a.total.w1) then 307 else 291)}
  have st289 : step i289 s289 = s291 :=
    branchStep (len := 2) (off := 289) (d := 16) (dst := 307) .ne e H289.pc H289.live
      (bytesLoaded_canonical_at img289 307 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag289
  have f289 : Link e m a s289 s291 289 i289 [] :=
    link ha (s := s289) H289 img289 rfl (by change 289 + 2 ≤ 474;decide) st289 rfl rfl rfl rfl
  have img291 : bytesLoaded (imageBytes (shape a)) e.base s291.mem := img289
  by_cases no289 : a.threshold.w1 < a.total.w1
  · have taken : At e s291 307 s291.mem :=
      ⟨H289.live,by unfold s291;rw [decide_eq_true no289];rfl,rfl,H289.regs,H289.direction,H289.fp⟩
    rw [ite_eq_left no289] at ok ⊢
    exact f273 (f277 (f284 (f287 (f289 (stagePrior3 he ha ht hp s291 taken img291 mem v0 v1 v2 v3 v4 ok)))))
  have H291 : At e s291 291 s291.mem :=
    ⟨H289.live,by unfold s291;rw [decide_eq_false no289];rfl,rfl,H289.regs,H289.direction,H289.fp⟩
  rw [ite_eq_right no289] at ok ⊢
  exact f273 (f277 (f284 (f287 (f289 (stageReached0 he ha ht hp s291 H291 img291 mem v0 v1 v2 v3 v4 ok)))))

private theorem stageReached2 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s255 : Cpu) (H255 : At e s255 255 s255.mem)
    (img255 : bytesLoaded (imageBytes (shape a)) e.base s255.mem) (mem : s255.mem.read = m)
    (v0 : s255.regs.get .rdi = addr a.block)
    (v1 : s255.regs.get .rsi = addr a.terminal)
    (v2 : s255.regs.get .rdx = addr a.parent)
    (v3 : s255.regs.get .rcx = addr a.config)
    (v4 : s255.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultReached2 a) m) : Tracks e m a s255 (pathReached2 e a) := by
  unfold pathReached2
  unfold resultReached2 at ok
  have ptr255 : s255.regs.get .rsi + addr 80 = addr (a.terminal+80) := by
    rw [(show s255.regs.get .rsi = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl
  have val255 : s255.mem.readSize .q (addr (a.terminal+80)) = addr a.total.w2 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readTotal2 he ht).fit,
      show s255.mem.read = m from mem,(readTotal2 he ht).value]
  let s259 := next (put s255 .r9 (addr a.total.w2)) 4
  have st255 : step i255 s255 = s259 := by
    refine Eq.trans (movRead s255 .r9 .rsi (addr 80) 4 H255.live) ?_
    rw [ptr255,val255] <;> rfl
  have f255 : Link e m a s255 s259 255 i255 [⟨false,addr (a.terminal+80),8⟩] :=
    link ha (s := s255) H255 img255 rfl (by change 255 + 4 ≤ 474;decide) st255 rfl rfl rfl (by
      change [DataAccess.mk false (s255.regs.get .rsi + 0#64 + addr 80) 8] = _
      rw [BitVec.add_zero,ptr255])
  have H259 : At e s259 259 s259.mem := by
    refine ⟨H255.live,?_,rfl,?_,H255.direction,H255.fp⟩
    · change s255.rip + addr 4 = _;rw [H255.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H255.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s259 s255 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img259 : bytesLoaded (imageBytes (shape a)) e.base s259.mem := img255
  have ptr259 : s259.regs.get .rcx + addr 968 = addr (a.config+968) := by
    rw [(show s259.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val259 : s259.mem.readSize .q (addr (a.config+968)) = addr a.threshold.w2 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readThreshold2 he).fit,
      show s259.mem.read = m from mem,(readThreshold2 he).value]
  let s266 := next (put s259 .r10 (addr a.threshold.w2)) 7
  have st259 : step i259 s259 = s266 := by
    refine Eq.trans (movRead s259 .r10 .rcx (addr 968) 7 H259.live) ?_
    rw [ptr259,val259] <;> rfl
  have f259 : Link e m a s259 s266 259 i259 [⟨false,addr (a.config+968),8⟩] :=
    link ha (s := s259) H259 img259 rfl (by change 259 + 7 ≤ 474;decide) st259 rfl rfl rfl (by
      change [DataAccess.mk false (s259.regs.get .rcx + 0#64 + addr 968) 8] = _
      rw [BitVec.add_zero,ptr259])
  have H266 : At e s266 266 s266.mem := by
    refine ⟨H259.live,?_,rfl,?_,H259.direction,H259.fp⟩
    · change s259.rip + addr 7 = _;rw [H259.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H259.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s266 s259 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img266 : bytesLoaded (imageBytes (shape a)) e.base s266.mem := img259
  let s269 := compared s266
  have st266 : step i266 s266 = s269 := doCmp _ H266.live
  have f266 : Link e m a s266 s269 266 i266 [] :=
    link ha (s := s266) H266 img266 rfl (by change 266 + 3 ≤ 474;decide) st266 rfl rfl rfl rfl
  have H269 : At e s269 269 s269.mem := by
    refine ⟨H266.live,?_,rfl,?_,H266.direction,H266.fp⟩
    · change s266.rip + addr 3 = _;rw [H266.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H266.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s269 s266 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img269 : bytesLoaded (imageBytes (shape a)) e.base s269.mem := img266
  have flag269 : Cc.eval .b s269.flags = decide (a.total.w2 < a.threshold.w2) := by
    change Cc.eval .b (Flags.sub .q (s266.regs.get .r9) (s266.regs.get .r10) s266.flags) = _
    rw [(show s266.regs.get .r9 = addr a.total.w2 from rfl),(show s266.regs.get .r10 = addr a.threshold.w2 from rfl)]
    exact isLower (readTotal2 he ht).bound (readThreshold2 he).bound _
  let s271 := {s269 with rip := e.base + addr (if decide (a.total.w2 < a.threshold.w2) then 381 else 271)}
  have st269 : step i269 s269 = s271 :=
    branchStep (len := 2) (off := 269) (d := 110) (dst := 381) .b e H269.pc H269.live
      (bytesLoaded_canonical_at img269 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag269
  have f269 : Link e m a s269 s271 269 i269 [] :=
    link ha (s := s269) H269 img269 rfl (by change 269 + 2 ≤ 474;decide) st269 rfl rfl rfl rfl
  have img271 : bytesLoaded (imageBytes (shape a)) e.base s271.mem := img269
  by_cases no269 : a.total.w2 < a.threshold.w2
  · have taken : At e s271 381 s271.mem :=
      ⟨H269.live,by unfold s271;rw [decide_eq_true no269];rfl,rfl,H269.regs,H269.direction,H269.fp⟩
    rw [ite_eq_left no269] at ok ⊢
    exact f255 (f259 (f266 (f269 (finishBad he ha s271 taken img271 (show Post m a 47 s255.mem.read by rw [mem];exact ok)))))
  have H271 : At e s271 271 s271.mem :=
    ⟨H269.live,by unfold s271;rw [decide_eq_false no269];rfl,rfl,H269.regs,H269.direction,H269.fp⟩
  rw [ite_eq_right no269] at ok ⊢
  have flag271 : Cc.eval .ne s271.flags = decide (a.threshold.w2 < a.total.w2) := by
    change Cc.eval .ne (Flags.sub .q (s266.regs.get .r9) (s266.regs.get .r10) s266.flags) = _
    rw [(show s266.regs.get .r9 = addr a.total.w2 from rfl),(show s266.regs.get .r10 = addr a.threshold.w2 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readTotal2 he ht).bound,addr_exact (readThreshold2 he).bound] <;> omega
  let s273 := {s271 with rip := e.base + addr (if decide (a.threshold.w2 < a.total.w2) then 307 else 273)}
  have st271 : step i271 s271 = s273 :=
    branchStep (len := 2) (off := 271) (d := 34) (dst := 307) .ne e H271.pc H271.live
      (bytesLoaded_canonical_at img271 307 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag271
  have f271 : Link e m a s271 s273 271 i271 [] :=
    link ha (s := s271) H271 img271 rfl (by change 271 + 2 ≤ 474;decide) st271 rfl rfl rfl rfl
  have img273 : bytesLoaded (imageBytes (shape a)) e.base s273.mem := img271
  by_cases no271 : a.threshold.w2 < a.total.w2
  · have taken : At e s273 307 s273.mem :=
      ⟨H271.live,by unfold s273;rw [decide_eq_true no271];rfl,rfl,H271.regs,H271.direction,H271.fp⟩
    rw [ite_eq_left no271] at ok ⊢
    exact f255 (f259 (f266 (f269 (f271 (stagePrior3 he ha ht hp s273 taken img273 mem v0 v1 v2 v3 v4 ok)))))
  have H273 : At e s273 273 s273.mem :=
    ⟨H271.live,by unfold s273;rw [decide_eq_false no271];rfl,rfl,H271.regs,H271.direction,H271.fp⟩
  rw [ite_eq_right no271] at ok ⊢
  exact f255 (f259 (f266 (f269 (f271 (stageReached1 he ha ht hp s273 H273 img273 mem v0 v1 v2 v3 v4 ok)))))

private theorem stageReached3 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s233 : Cpu) (H233 : At e s233 233 s233.mem)
    (img233 : bytesLoaded (imageBytes (shape a)) e.base s233.mem) (mem : s233.mem.read = m)
    (v0 : s233.regs.get .rdi = addr a.block)
    (v1 : s233.regs.get .rsi = addr a.terminal)
    (v2 : s233.regs.get .rdx = addr a.parent)
    (v3 : s233.regs.get .rcx = addr a.config)
    (v4 : s233.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultReached3 a) m) : Tracks e m a s233 (pathReached3 e a) := by
  unfold pathReached3
  unfold resultReached3 at ok
  have ptr233 : s233.regs.get .rsi + addr 88 = addr (a.terminal+88) := by
    rw [(show s233.regs.get .rsi = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl
  have val233 : s233.mem.readSize .q (addr (a.terminal+88)) = addr a.total.w3 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readTotal3 he ht).fit,
      show s233.mem.read = m from mem,(readTotal3 he ht).value]
  let s237 := next (put s233 .r9 (addr a.total.w3)) 4
  have st233 : step i233 s233 = s237 := by
    refine Eq.trans (movRead s233 .r9 .rsi (addr 88) 4 H233.live) ?_
    rw [ptr233,val233] <;> rfl
  have f233 : Link e m a s233 s237 233 i233 [⟨false,addr (a.terminal+88),8⟩] :=
    link ha (s := s233) H233 img233 rfl (by change 233 + 4 ≤ 474;decide) st233 rfl rfl rfl (by
      change [DataAccess.mk false (s233.regs.get .rsi + 0#64 + addr 88) 8] = _
      rw [BitVec.add_zero,ptr233])
  have H237 : At e s237 237 s237.mem := by
    refine ⟨H233.live,?_,rfl,?_,H233.direction,H233.fp⟩
    · change s233.rip + addr 4 = _;rw [H233.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H233.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s237 s233 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img237 : bytesLoaded (imageBytes (shape a)) e.base s237.mem := img233
  have ptr237 : s237.regs.get .rcx + addr 976 = addr (a.config+976) := by
    rw [(show s237.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val237 : s237.mem.readSize .q (addr (a.config+976)) = addr a.threshold.w3 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readThreshold3 he).fit,
      show s237.mem.read = m from mem,(readThreshold3 he).value]
  let s244 := next (put s237 .r10 (addr a.threshold.w3)) 7
  have st237 : step i237 s237 = s244 := by
    refine Eq.trans (movRead s237 .r10 .rcx (addr 976) 7 H237.live) ?_
    rw [ptr237,val237] <;> rfl
  have f237 : Link e m a s237 s244 237 i237 [⟨false,addr (a.config+976),8⟩] :=
    link ha (s := s237) H237 img237 rfl (by change 237 + 7 ≤ 474;decide) st237 rfl rfl rfl (by
      change [DataAccess.mk false (s237.regs.get .rcx + 0#64 + addr 976) 8] = _
      rw [BitVec.add_zero,ptr237])
  have H244 : At e s244 244 s244.mem := by
    refine ⟨H237.live,?_,rfl,?_,H237.direction,H237.fp⟩
    · change s237.rip + addr 7 = _;rw [H237.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H237.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s244 s237 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img244 : bytesLoaded (imageBytes (shape a)) e.base s244.mem := img237
  let s247 := compared s244
  have st244 : step i244 s244 = s247 := doCmp _ H244.live
  have f244 : Link e m a s244 s247 244 i244 [] :=
    link ha (s := s244) H244 img244 rfl (by change 244 + 3 ≤ 474;decide) st244 rfl rfl rfl rfl
  have H247 : At e s247 247 s247.mem := by
    refine ⟨H244.live,?_,rfl,?_,H244.direction,H244.fp⟩
    · change s244.rip + addr 3 = _;rw [H244.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H244.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s247 s244 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img247 : bytesLoaded (imageBytes (shape a)) e.base s247.mem := img244
  have flag247 : Cc.eval .b s247.flags = decide (a.total.w3 < a.threshold.w3) := by
    change Cc.eval .b (Flags.sub .q (s244.regs.get .r9) (s244.regs.get .r10) s244.flags) = _
    rw [(show s244.regs.get .r9 = addr a.total.w3 from rfl),(show s244.regs.get .r10 = addr a.threshold.w3 from rfl)]
    exact isLower (readTotal3 he ht).bound (readThreshold3 he).bound _
  let s253 := {s247 with rip := e.base + addr (if decide (a.total.w3 < a.threshold.w3) then 381 else 253)}
  have st247 : step i247 s247 = s253 :=
    branchStep (len := 6) (off := 247) (d := 128) (dst := 381) .b e H247.pc H247.live
      (bytesLoaded_canonical_at img247 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag247
  have f247 : Link e m a s247 s253 247 i247 [] :=
    link ha (s := s247) H247 img247 rfl (by change 247 + 6 ≤ 474;decide) st247 rfl rfl rfl rfl
  have img253 : bytesLoaded (imageBytes (shape a)) e.base s253.mem := img247
  by_cases no247 : a.total.w3 < a.threshold.w3
  · have taken : At e s253 381 s253.mem :=
      ⟨H247.live,by unfold s253;rw [decide_eq_true no247];rfl,rfl,H247.regs,H247.direction,H247.fp⟩
    rw [ite_eq_left no247] at ok ⊢
    exact f233 (f237 (f244 (f247 (finishBad he ha s253 taken img253 (show Post m a 47 s233.mem.read by rw [mem];exact ok)))))
  have H253 : At e s253 253 s253.mem :=
    ⟨H247.live,by unfold s253;rw [decide_eq_false no247];rfl,rfl,H247.regs,H247.direction,H247.fp⟩
  rw [ite_eq_right no247] at ok ⊢
  have flag253 : Cc.eval .ne s253.flags = decide (a.threshold.w3 < a.total.w3) := by
    change Cc.eval .ne (Flags.sub .q (s244.regs.get .r9) (s244.regs.get .r10) s244.flags) = _
    rw [(show s244.regs.get .r9 = addr a.total.w3 from rfl),(show s244.regs.get .r10 = addr a.threshold.w3 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readTotal3 he ht).bound,addr_exact (readThreshold3 he).bound] <;> omega
  let s255 := {s253 with rip := e.base + addr (if decide (a.threshold.w3 < a.total.w3) then 307 else 255)}
  have st253 : step i253 s253 = s255 :=
    branchStep (len := 2) (off := 253) (d := 52) (dst := 307) .ne e H253.pc H253.live
      (bytesLoaded_canonical_at img253 307 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag253
  have f253 : Link e m a s253 s255 253 i253 [] :=
    link ha (s := s253) H253 img253 rfl (by change 253 + 2 ≤ 474;decide) st253 rfl rfl rfl rfl
  have img255 : bytesLoaded (imageBytes (shape a)) e.base s255.mem := img253
  by_cases no253 : a.threshold.w3 < a.total.w3
  · have taken : At e s255 307 s255.mem :=
      ⟨H253.live,by unfold s255;rw [decide_eq_true no253];rfl,rfl,H253.regs,H253.direction,H253.fp⟩
    rw [ite_eq_left no253] at ok ⊢
    exact f233 (f237 (f244 (f247 (f253 (stagePrior3 he ha ht hp s255 taken img255 mem v0 v1 v2 v3 v4 ok)))))
  have H255 : At e s255 255 s255.mem :=
    ⟨H253.live,by unfold s255;rw [decide_eq_false no253];rfl,rfl,H253.regs,H253.direction,H253.fp⟩
  rw [ite_eq_right no253] at ok ⊢
  exact f233 (f237 (f244 (f247 (f253 (stageReached2 he ha ht hp s255 H255 img255 mem v0 v1 v2 v3 v4 ok)))))

private theorem stageSecond3 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s216 : Cpu) (H216 : At e s216 216 s216.mem)
    (img216 : bytesLoaded (imageBytes (shape a)) e.base s216.mem) (mem : s216.mem.read = m)
    (v0 : s216.regs.get .rdi = addr a.block)
    (v1 : s216.regs.get .rsi = addr a.terminal)
    (v2 : s216.regs.get .rdx = addr a.parent)
    (v3 : s216.regs.get .rcx = addr a.config)
    (v4 : s216.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultSecond3 a) m) : Tracks e m a s216 (pathSecond3 e a) := by
  unfold pathSecond3
  unfold resultSecond3 at ok
  have ptr216 : s216.regs.get .rsi + addr 56 = addr (a.terminal+56) := by
    rw [(show s216.regs.get .rsi = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl
  have val216 : s216.mem.readSize .q (addr (a.terminal+56)) = addr a.linkHash.w3 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readLinkHash3 he ht).fit,
      show s216.mem.read = m from mem,(readLinkHash3 he ht).value]
  let s220 := next (put s216 .r9 (addr a.linkHash.w3)) 4
  have st216 : step i216 s216 = s220 := by
    refine Eq.trans (movRead s216 .r9 .rsi (addr 56) 4 H216.live) ?_
    rw [ptr216,val216] <;> rfl
  have f216 : Link e m a s216 s220 216 i216 [⟨false,addr (a.terminal+56),8⟩] :=
    link ha (s := s216) H216 img216 rfl (by change 216 + 4 ≤ 474;decide) st216 rfl rfl rfl (by
      change [DataAccess.mk false (s216.regs.get .rsi + 0#64 + addr 56) 8] = _
      rw [BitVec.add_zero,ptr216])
  have H220 : At e s220 220 s220.mem := by
    refine ⟨H216.live,?_,rfl,?_,H216.direction,H216.fp⟩
    · change s216.rip + addr 4 = _;rw [H216.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H216.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s220 s216 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img220 : bytesLoaded (imageBytes (shape a)) e.base s220.mem := img216
  have ptr220 : s220.regs.get .rdx + addr 24 = addr (a.parent+24) := by
    rw [(show s220.regs.get .rdx = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl
  have val220 : s220.mem.readSize .q (addr (a.parent+24)) = addr a.priorHash.w3 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPriorHash3 he hp).fit,
      show s220.mem.read = m from mem,(readPriorHash3 he hp).value]
  let s224 := next (put s220 .r10 (addr a.priorHash.w3)) 4
  have st220 : step i220 s220 = s224 := by
    refine Eq.trans (movRead s220 .r10 .rdx (addr 24) 4 H220.live) ?_
    rw [ptr220,val220] <;> rfl
  have f220 : Link e m a s220 s224 220 i220 [⟨false,addr (a.parent+24),8⟩] :=
    link ha (s := s220) H220 img220 rfl (by change 220 + 4 ≤ 474;decide) st220 rfl rfl rfl (by
      change [DataAccess.mk false (s220.regs.get .rdx + 0#64 + addr 24) 8] = _
      rw [BitVec.add_zero,ptr220])
  have H224 : At e s224 224 s224.mem := by
    refine ⟨H220.live,?_,rfl,?_,H220.direction,H220.fp⟩
    · change s220.rip + addr 4 = _;rw [H220.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H220.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s224 s220 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img224 : bytesLoaded (imageBytes (shape a)) e.base s224.mem := img220
  let s227 := compared s224
  have st224 : step i224 s224 = s227 := doCmp _ H224.live
  have f224 : Link e m a s224 s227 224 i224 [] :=
    link ha (s := s224) H224 img224 rfl (by change 224 + 3 ≤ 474;decide) st224 rfl rfl rfl rfl
  have H227 : At e s227 227 s227.mem := by
    refine ⟨H224.live,?_,rfl,?_,H224.direction,H224.fp⟩
    · change s224.rip + addr 3 = _;rw [H224.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H224.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s227 s224 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img227 : bytesLoaded (imageBytes (shape a)) e.base s227.mem := img224
  have flag227 : Cc.eval .ne s227.flags = decide (a.linkHash.w3 ≠ a.priorHash.w3) := by
    change Cc.eval .ne (Flags.sub .q (s224.regs.get .r9) (s224.regs.get .r10) s224.flags) = _
    rw [(show s224.regs.get .r9 = addr a.linkHash.w3 from rfl),(show s224.regs.get .r10 = addr a.priorHash.w3 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readLinkHash3 he ht).bound,addr_exact (readPriorHash3 he hp).bound] <;> omega
  let s233 := {s227 with rip := e.base + addr (if decide (a.linkHash.w3 ≠ a.priorHash.w3) then 381 else 233)}
  have st227 : step i227 s227 = s233 :=
    branchStep (len := 6) (off := 227) (d := 148) (dst := 381) .ne e H227.pc H227.live
      (bytesLoaded_canonical_at img227 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag227
  have f227 : Link e m a s227 s233 227 i227 [] :=
    link ha (s := s227) H227 img227 rfl (by change 227 + 6 ≤ 474;decide) st227 rfl rfl rfl rfl
  have img233 : bytesLoaded (imageBytes (shape a)) e.base s233.mem := img227
  by_cases no227 : a.linkHash.w3 ≠ a.priorHash.w3
  · have taken : At e s233 381 s233.mem :=
      ⟨H227.live,by unfold s233;rw [decide_eq_true no227];rfl,rfl,H227.regs,H227.direction,H227.fp⟩
    rw [ite_eq_left no227] at ok ⊢
    exact f216 (f220 (f224 (f227 (finishBad he ha s233 taken img233 (show Post m a 47 s216.mem.read by rw [mem];exact ok)))))
  have H233 : At e s233 233 s233.mem :=
    ⟨H227.live,by unfold s233;rw [decide_eq_false no227];rfl,rfl,H227.regs,H227.direction,H227.fp⟩
  rw [ite_eq_right no227] at ok ⊢
  exact f216 (f220 (f224 (f227 (stageReached3 he ha ht hp s233 H233 img233 mem v0 v1 v2 v3 v4 ok))))

private theorem stageSecond2 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s199 : Cpu) (H199 : At e s199 199 s199.mem)
    (img199 : bytesLoaded (imageBytes (shape a)) e.base s199.mem) (mem : s199.mem.read = m)
    (v0 : s199.regs.get .rdi = addr a.block)
    (v1 : s199.regs.get .rsi = addr a.terminal)
    (v2 : s199.regs.get .rdx = addr a.parent)
    (v3 : s199.regs.get .rcx = addr a.config)
    (v4 : s199.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultSecond2 a) m) : Tracks e m a s199 (pathSecond2 e a) := by
  unfold pathSecond2
  unfold resultSecond2 at ok
  have ptr199 : s199.regs.get .rsi + addr 48 = addr (a.terminal+48) := by
    rw [(show s199.regs.get .rsi = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl
  have val199 : s199.mem.readSize .q (addr (a.terminal+48)) = addr a.linkHash.w2 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readLinkHash2 he ht).fit,
      show s199.mem.read = m from mem,(readLinkHash2 he ht).value]
  let s203 := next (put s199 .r9 (addr a.linkHash.w2)) 4
  have st199 : step i199 s199 = s203 := by
    refine Eq.trans (movRead s199 .r9 .rsi (addr 48) 4 H199.live) ?_
    rw [ptr199,val199] <;> rfl
  have f199 : Link e m a s199 s203 199 i199 [⟨false,addr (a.terminal+48),8⟩] :=
    link ha (s := s199) H199 img199 rfl (by change 199 + 4 ≤ 474;decide) st199 rfl rfl rfl (by
      change [DataAccess.mk false (s199.regs.get .rsi + 0#64 + addr 48) 8] = _
      rw [BitVec.add_zero,ptr199])
  have H203 : At e s203 203 s203.mem := by
    refine ⟨H199.live,?_,rfl,?_,H199.direction,H199.fp⟩
    · change s199.rip + addr 4 = _;rw [H199.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H199.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s203 s199 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img203 : bytesLoaded (imageBytes (shape a)) e.base s203.mem := img199
  have ptr203 : s203.regs.get .rdx + addr 16 = addr (a.parent+16) := by
    rw [(show s203.regs.get .rdx = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl
  have val203 : s203.mem.readSize .q (addr (a.parent+16)) = addr a.priorHash.w2 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPriorHash2 he hp).fit,
      show s203.mem.read = m from mem,(readPriorHash2 he hp).value]
  let s207 := next (put s203 .r10 (addr a.priorHash.w2)) 4
  have st203 : step i203 s203 = s207 := by
    refine Eq.trans (movRead s203 .r10 .rdx (addr 16) 4 H203.live) ?_
    rw [ptr203,val203] <;> rfl
  have f203 : Link e m a s203 s207 203 i203 [⟨false,addr (a.parent+16),8⟩] :=
    link ha (s := s203) H203 img203 rfl (by change 203 + 4 ≤ 474;decide) st203 rfl rfl rfl (by
      change [DataAccess.mk false (s203.regs.get .rdx + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr203])
  have H207 : At e s207 207 s207.mem := by
    refine ⟨H203.live,?_,rfl,?_,H203.direction,H203.fp⟩
    · change s203.rip + addr 4 = _;rw [H203.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H203.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s207 s203 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img207 : bytesLoaded (imageBytes (shape a)) e.base s207.mem := img203
  let s210 := compared s207
  have st207 : step i207 s207 = s210 := doCmp _ H207.live
  have f207 : Link e m a s207 s210 207 i207 [] :=
    link ha (s := s207) H207 img207 rfl (by change 207 + 3 ≤ 474;decide) st207 rfl rfl rfl rfl
  have H210 : At e s210 210 s210.mem := by
    refine ⟨H207.live,?_,rfl,?_,H207.direction,H207.fp⟩
    · change s207.rip + addr 3 = _;rw [H207.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H207.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s210 s207 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img210 : bytesLoaded (imageBytes (shape a)) e.base s210.mem := img207
  have flag210 : Cc.eval .ne s210.flags = decide (a.linkHash.w2 ≠ a.priorHash.w2) := by
    change Cc.eval .ne (Flags.sub .q (s207.regs.get .r9) (s207.regs.get .r10) s207.flags) = _
    rw [(show s207.regs.get .r9 = addr a.linkHash.w2 from rfl),(show s207.regs.get .r10 = addr a.priorHash.w2 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readLinkHash2 he ht).bound,addr_exact (readPriorHash2 he hp).bound] <;> omega
  let s216 := {s210 with rip := e.base + addr (if decide (a.linkHash.w2 ≠ a.priorHash.w2) then 381 else 216)}
  have st210 : step i210 s210 = s216 :=
    branchStep (len := 6) (off := 210) (d := 165) (dst := 381) .ne e H210.pc H210.live
      (bytesLoaded_canonical_at img210 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag210
  have f210 : Link e m a s210 s216 210 i210 [] :=
    link ha (s := s210) H210 img210 rfl (by change 210 + 6 ≤ 474;decide) st210 rfl rfl rfl rfl
  have img216 : bytesLoaded (imageBytes (shape a)) e.base s216.mem := img210
  by_cases no210 : a.linkHash.w2 ≠ a.priorHash.w2
  · have taken : At e s216 381 s216.mem :=
      ⟨H210.live,by unfold s216;rw [decide_eq_true no210];rfl,rfl,H210.regs,H210.direction,H210.fp⟩
    rw [ite_eq_left no210] at ok ⊢
    exact f199 (f203 (f207 (f210 (finishBad he ha s216 taken img216 (show Post m a 47 s199.mem.read by rw [mem];exact ok)))))
  have H216 : At e s216 216 s216.mem :=
    ⟨H210.live,by unfold s216;rw [decide_eq_false no210];rfl,rfl,H210.regs,H210.direction,H210.fp⟩
  rw [ite_eq_right no210] at ok ⊢
  exact f199 (f203 (f207 (f210 (stageSecond3 he ha ht hp s216 H216 img216 mem v0 v1 v2 v3 v4 ok))))

private theorem stageSecond1 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s182 : Cpu) (H182 : At e s182 182 s182.mem)
    (img182 : bytesLoaded (imageBytes (shape a)) e.base s182.mem) (mem : s182.mem.read = m)
    (v0 : s182.regs.get .rdi = addr a.block)
    (v1 : s182.regs.get .rsi = addr a.terminal)
    (v2 : s182.regs.get .rdx = addr a.parent)
    (v3 : s182.regs.get .rcx = addr a.config)
    (v4 : s182.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultSecond1 a) m) : Tracks e m a s182 (pathSecond1 e a) := by
  unfold pathSecond1
  unfold resultSecond1 at ok
  have ptr182 : s182.regs.get .rsi + addr 40 = addr (a.terminal+40) := by
    rw [(show s182.regs.get .rsi = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl
  have val182 : s182.mem.readSize .q (addr (a.terminal+40)) = addr a.linkHash.w1 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readLinkHash1 he ht).fit,
      show s182.mem.read = m from mem,(readLinkHash1 he ht).value]
  let s186 := next (put s182 .r9 (addr a.linkHash.w1)) 4
  have st182 : step i182 s182 = s186 := by
    refine Eq.trans (movRead s182 .r9 .rsi (addr 40) 4 H182.live) ?_
    rw [ptr182,val182] <;> rfl
  have f182 : Link e m a s182 s186 182 i182 [⟨false,addr (a.terminal+40),8⟩] :=
    link ha (s := s182) H182 img182 rfl (by change 182 + 4 ≤ 474;decide) st182 rfl rfl rfl (by
      change [DataAccess.mk false (s182.regs.get .rsi + 0#64 + addr 40) 8] = _
      rw [BitVec.add_zero,ptr182])
  have H186 : At e s186 186 s186.mem := by
    refine ⟨H182.live,?_,rfl,?_,H182.direction,H182.fp⟩
    · change s182.rip + addr 4 = _;rw [H182.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H182.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s186 s182 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img186 : bytesLoaded (imageBytes (shape a)) e.base s186.mem := img182
  have ptr186 : s186.regs.get .rdx + addr 8 = addr (a.parent+8) := by
    rw [(show s186.regs.get .rdx = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl
  have val186 : s186.mem.readSize .q (addr (a.parent+8)) = addr a.priorHash.w1 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPriorHash1 he hp).fit,
      show s186.mem.read = m from mem,(readPriorHash1 he hp).value]
  let s190 := next (put s186 .r10 (addr a.priorHash.w1)) 4
  have st186 : step i186 s186 = s190 := by
    refine Eq.trans (movRead s186 .r10 .rdx (addr 8) 4 H186.live) ?_
    rw [ptr186,val186] <;> rfl
  have f186 : Link e m a s186 s190 186 i186 [⟨false,addr (a.parent+8),8⟩] :=
    link ha (s := s186) H186 img186 rfl (by change 186 + 4 ≤ 474;decide) st186 rfl rfl rfl (by
      change [DataAccess.mk false (s186.regs.get .rdx + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr186])
  have H190 : At e s190 190 s190.mem := by
    refine ⟨H186.live,?_,rfl,?_,H186.direction,H186.fp⟩
    · change s186.rip + addr 4 = _;rw [H186.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H186.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s190 s186 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img190 : bytesLoaded (imageBytes (shape a)) e.base s190.mem := img186
  let s193 := compared s190
  have st190 : step i190 s190 = s193 := doCmp _ H190.live
  have f190 : Link e m a s190 s193 190 i190 [] :=
    link ha (s := s190) H190 img190 rfl (by change 190 + 3 ≤ 474;decide) st190 rfl rfl rfl rfl
  have H193 : At e s193 193 s193.mem := by
    refine ⟨H190.live,?_,rfl,?_,H190.direction,H190.fp⟩
    · change s190.rip + addr 3 = _;rw [H190.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H190.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s193 s190 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img193 : bytesLoaded (imageBytes (shape a)) e.base s193.mem := img190
  have flag193 : Cc.eval .ne s193.flags = decide (a.linkHash.w1 ≠ a.priorHash.w1) := by
    change Cc.eval .ne (Flags.sub .q (s190.regs.get .r9) (s190.regs.get .r10) s190.flags) = _
    rw [(show s190.regs.get .r9 = addr a.linkHash.w1 from rfl),(show s190.regs.get .r10 = addr a.priorHash.w1 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readLinkHash1 he ht).bound,addr_exact (readPriorHash1 he hp).bound] <;> omega
  let s199 := {s193 with rip := e.base + addr (if decide (a.linkHash.w1 ≠ a.priorHash.w1) then 381 else 199)}
  have st193 : step i193 s193 = s199 :=
    branchStep (len := 6) (off := 193) (d := 182) (dst := 381) .ne e H193.pc H193.live
      (bytesLoaded_canonical_at img193 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag193
  have f193 : Link e m a s193 s199 193 i193 [] :=
    link ha (s := s193) H193 img193 rfl (by change 193 + 6 ≤ 474;decide) st193 rfl rfl rfl rfl
  have img199 : bytesLoaded (imageBytes (shape a)) e.base s199.mem := img193
  by_cases no193 : a.linkHash.w1 ≠ a.priorHash.w1
  · have taken : At e s199 381 s199.mem :=
      ⟨H193.live,by unfold s199;rw [decide_eq_true no193];rfl,rfl,H193.regs,H193.direction,H193.fp⟩
    rw [ite_eq_left no193] at ok ⊢
    exact f182 (f186 (f190 (f193 (finishBad he ha s199 taken img199 (show Post m a 47 s182.mem.read by rw [mem];exact ok)))))
  have H199 : At e s199 199 s199.mem :=
    ⟨H193.live,by unfold s199;rw [decide_eq_false no193];rfl,rfl,H193.regs,H193.direction,H193.fp⟩
  rw [ite_eq_right no193] at ok ⊢
  exact f182 (f186 (f190 (f193 (stageSecond2 he ha ht hp s199 H199 img199 mem v0 v1 v2 v3 v4 ok))))

private theorem stageSecond0 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s166 : Cpu) (H166 : At e s166 166 s166.mem)
    (img166 : bytesLoaded (imageBytes (shape a)) e.base s166.mem) (mem : s166.mem.read = m)
    (v0 : s166.regs.get .rdi = addr a.block)
    (v1 : s166.regs.get .rsi = addr a.terminal)
    (v2 : s166.regs.get .rdx = addr a.parent)
    (v3 : s166.regs.get .rcx = addr a.config)
    (v4 : s166.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultSecond0 a) m) : Tracks e m a s166 (pathSecond0 e a) := by
  unfold pathSecond0
  unfold resultSecond0 at ok
  have ptr166 : s166.regs.get .rsi + addr 32 = addr (a.terminal+32) := by
    rw [(show s166.regs.get .rsi = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl
  have val166 : s166.mem.readSize .q (addr (a.terminal+32)) = addr a.linkHash.w0 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readLinkHash0 he ht).fit,
      show s166.mem.read = m from mem,(readLinkHash0 he ht).value]
  let s170 := next (put s166 .r9 (addr a.linkHash.w0)) 4
  have st166 : step i166 s166 = s170 := by
    refine Eq.trans (movRead s166 .r9 .rsi (addr 32) 4 H166.live) ?_
    rw [ptr166,val166] <;> rfl
  have f166 : Link e m a s166 s170 166 i166 [⟨false,addr (a.terminal+32),8⟩] :=
    link ha (s := s166) H166 img166 rfl (by change 166 + 4 ≤ 474;decide) st166 rfl rfl rfl (by
      change [DataAccess.mk false (s166.regs.get .rsi + 0#64 + addr 32) 8] = _
      rw [BitVec.add_zero,ptr166])
  have H170 : At e s170 170 s170.mem := by
    refine ⟨H166.live,?_,rfl,?_,H166.direction,H166.fp⟩
    · change s166.rip + addr 4 = _;rw [H166.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H166.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s170 s166 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img170 : bytesLoaded (imageBytes (shape a)) e.base s170.mem := img166
  have ptr170 : s170.regs.get .rdx + addr 0 = addr a.parent := by
    rw [(show s170.regs.get .rdx = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl
  have val170 : s170.mem.readSize .q (addr a.parent) = addr a.priorHash.w0 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPriorHash0 he hp).fit,
      show s170.mem.read = m from mem,(readPriorHash0 he hp).value]
  let s173 := next (put s170 .r10 (addr a.priorHash.w0)) 3
  have st170 : step i170 s170 = s173 := by
    refine Eq.trans (movRead s170 .r10 .rdx (addr 0) 3 H170.live) ?_
    rw [ptr170,val170] <;> rfl
  have f170 : Link e m a s170 s173 170 i170 [⟨false,addr a.parent,8⟩] :=
    link ha (s := s170) H170 img170 rfl (by change 170 + 3 ≤ 474;decide) st170 rfl rfl rfl (by
      change [DataAccess.mk false (s170.regs.get .rdx + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr170])
  have H173 : At e s173 173 s173.mem := by
    refine ⟨H170.live,?_,rfl,?_,H170.direction,H170.fp⟩
    · change s170.rip + addr 3 = _;rw [H170.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H170.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s173 s170 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img173 : bytesLoaded (imageBytes (shape a)) e.base s173.mem := img170
  let s176 := compared s173
  have st173 : step i173 s173 = s176 := doCmp _ H173.live
  have f173 : Link e m a s173 s176 173 i173 [] :=
    link ha (s := s173) H173 img173 rfl (by change 173 + 3 ≤ 474;decide) st173 rfl rfl rfl rfl
  have H176 : At e s176 176 s176.mem := by
    refine ⟨H173.live,?_,rfl,?_,H173.direction,H173.fp⟩
    · change s173.rip + addr 3 = _;rw [H173.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H173.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s176 s173 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img176 : bytesLoaded (imageBytes (shape a)) e.base s176.mem := img173
  have flag176 : Cc.eval .ne s176.flags = decide (a.linkHash.w0 ≠ a.priorHash.w0) := by
    change Cc.eval .ne (Flags.sub .q (s173.regs.get .r9) (s173.regs.get .r10) s173.flags) = _
    rw [(show s173.regs.get .r9 = addr a.linkHash.w0 from rfl),(show s173.regs.get .r10 = addr a.priorHash.w0 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readLinkHash0 he ht).bound,addr_exact (readPriorHash0 he hp).bound] <;> omega
  let s182 := {s176 with rip := e.base + addr (if decide (a.linkHash.w0 ≠ a.priorHash.w0) then 381 else 182)}
  have st176 : step i176 s176 = s182 :=
    branchStep (len := 6) (off := 176) (d := 199) (dst := 381) .ne e H176.pc H176.live
      (bytesLoaded_canonical_at img176 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag176
  have f176 : Link e m a s176 s182 176 i176 [] :=
    link ha (s := s176) H176 img176 rfl (by change 176 + 6 ≤ 474;decide) st176 rfl rfl rfl rfl
  have img182 : bytesLoaded (imageBytes (shape a)) e.base s182.mem := img176
  by_cases no176 : a.linkHash.w0 ≠ a.priorHash.w0
  · have taken : At e s182 381 s182.mem :=
      ⟨H176.live,by unfold s182;rw [decide_eq_true no176];rfl,rfl,H176.regs,H176.direction,H176.fp⟩
    rw [ite_eq_left no176] at ok ⊢
    exact f166 (f170 (f173 (f176 (finishBad he ha s182 taken img182 (show Post m a 47 s166.mem.read by rw [mem];exact ok)))))
  have H182 : At e s182 182 s182.mem :=
    ⟨H176.live,by unfold s182;rw [decide_eq_false no176];rfl,rfl,H176.regs,H176.direction,H176.fp⟩
  rw [ite_eq_right no176] at ok ⊢
  exact f166 (f170 (f173 (f176 (stageSecond1 he ha ht hp s182 H182 img182 mem v0 v1 v2 v3 v4 ok))))

private theorem stageFirst3 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s149 : Cpu) (H149 : At e s149 149 s149.mem)
    (img149 : bytesLoaded (imageBytes (shape a)) e.base s149.mem) (mem : s149.mem.read = m)
    (v0 : s149.regs.get .rdi = addr a.block)
    (v1 : s149.regs.get .rsi = addr a.terminal)
    (v2 : s149.regs.get .rdx = addr a.parent)
    (v3 : s149.regs.get .rcx = addr a.config)
    (v4 : s149.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultFirst3 a) m) : Tracks e m a s149 (pathFirst3 e a) := by
  unfold pathFirst3
  unfold resultFirst3 at ok
  have ptr149 : s149.regs.get .r8 + addr 32 = addr ((payload a)+32) := by
    rw [(show s149.regs.get .r8 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl
  have val149 : s149.mem.readSize .q (addr ((payload a)+32)) = addr a.payloadHash.w3 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPayloadHash3 he).fit,
      show s149.mem.read = m from mem,(readPayloadHash3 he).value]
  let s153 := next (put s149 .r9 (addr a.payloadHash.w3)) 4
  have st149 : step i149 s149 = s153 := by
    refine Eq.trans (movRead s149 .r9 .r8 (addr 32) 4 H149.live) ?_
    rw [ptr149,val149] <;> rfl
  have f149 : Link e m a s149 s153 149 i149 [⟨false,addr ((payload a)+32),8⟩] :=
    link ha (s := s149) H149 img149 rfl (by change 149 + 4 ≤ 474;decide) st149 rfl rfl rfl (by
      change [DataAccess.mk false (s149.regs.get .r8 + 0#64 + addr 32) 8] = _
      rw [BitVec.add_zero,ptr149])
  have H153 : At e s153 153 s153.mem := by
    refine ⟨H149.live,?_,rfl,?_,H149.direction,H149.fp⟩
    · change s149.rip + addr 4 = _;rw [H149.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H149.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s153 s149 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img153 : bytesLoaded (imageBytes (shape a)) e.base s153.mem := img149
  have ptr153 : s153.regs.get .rsi + addr 24 = addr (a.terminal+24) := by
    rw [(show s153.regs.get .rsi = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl
  have val153 : s153.mem.readSize .q (addr (a.terminal+24)) = addr a.terminalHash.w3 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readTerminalHash3 he ht).fit,
      show s153.mem.read = m from mem,(readTerminalHash3 he ht).value]
  let s157 := next (put s153 .r10 (addr a.terminalHash.w3)) 4
  have st153 : step i153 s153 = s157 := by
    refine Eq.trans (movRead s153 .r10 .rsi (addr 24) 4 H153.live) ?_
    rw [ptr153,val153] <;> rfl
  have f153 : Link e m a s153 s157 153 i153 [⟨false,addr (a.terminal+24),8⟩] :=
    link ha (s := s153) H153 img153 rfl (by change 153 + 4 ≤ 474;decide) st153 rfl rfl rfl (by
      change [DataAccess.mk false (s153.regs.get .rsi + 0#64 + addr 24) 8] = _
      rw [BitVec.add_zero,ptr153])
  have H157 : At e s157 157 s157.mem := by
    refine ⟨H153.live,?_,rfl,?_,H153.direction,H153.fp⟩
    · change s153.rip + addr 4 = _;rw [H153.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H153.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s157 s153 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img157 : bytesLoaded (imageBytes (shape a)) e.base s157.mem := img153
  let s160 := compared s157
  have st157 : step i157 s157 = s160 := doCmp _ H157.live
  have f157 : Link e m a s157 s160 157 i157 [] :=
    link ha (s := s157) H157 img157 rfl (by change 157 + 3 ≤ 474;decide) st157 rfl rfl rfl rfl
  have H160 : At e s160 160 s160.mem := by
    refine ⟨H157.live,?_,rfl,?_,H157.direction,H157.fp⟩
    · change s157.rip + addr 3 = _;rw [H157.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H157.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s160 s157 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img160 : bytesLoaded (imageBytes (shape a)) e.base s160.mem := img157
  have flag160 : Cc.eval .ne s160.flags = decide (a.payloadHash.w3 ≠ a.terminalHash.w3) := by
    change Cc.eval .ne (Flags.sub .q (s157.regs.get .r9) (s157.regs.get .r10) s157.flags) = _
    rw [(show s157.regs.get .r9 = addr a.payloadHash.w3 from rfl),(show s157.regs.get .r10 = addr a.terminalHash.w3 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readPayloadHash3 he).bound,addr_exact (readTerminalHash3 he ht).bound] <;> omega
  let s166 := {s160 with rip := e.base + addr (if decide (a.payloadHash.w3 ≠ a.terminalHash.w3) then 381 else 166)}
  have st160 : step i160 s160 = s166 :=
    branchStep (len := 6) (off := 160) (d := 215) (dst := 381) .ne e H160.pc H160.live
      (bytesLoaded_canonical_at img160 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag160
  have f160 : Link e m a s160 s166 160 i160 [] :=
    link ha (s := s160) H160 img160 rfl (by change 160 + 6 ≤ 474;decide) st160 rfl rfl rfl rfl
  have img166 : bytesLoaded (imageBytes (shape a)) e.base s166.mem := img160
  by_cases no160 : a.payloadHash.w3 ≠ a.terminalHash.w3
  · have taken : At e s166 381 s166.mem :=
      ⟨H160.live,by unfold s166;rw [decide_eq_true no160];rfl,rfl,H160.regs,H160.direction,H160.fp⟩
    rw [ite_eq_left no160] at ok ⊢
    exact f149 (f153 (f157 (f160 (finishBad he ha s166 taken img166 (show Post m a 47 s149.mem.read by rw [mem];exact ok)))))
  have H166 : At e s166 166 s166.mem :=
    ⟨H160.live,by unfold s166;rw [decide_eq_false no160];rfl,rfl,H160.regs,H160.direction,H160.fp⟩
  rw [ite_eq_right no160] at ok ⊢
  exact f149 (f153 (f157 (f160 (stageSecond0 he ha ht hp s166 H166 img166 mem v0 v1 v2 v3 v4 ok))))

private theorem stageFirst2 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s132 : Cpu) (H132 : At e s132 132 s132.mem)
    (img132 : bytesLoaded (imageBytes (shape a)) e.base s132.mem) (mem : s132.mem.read = m)
    (v0 : s132.regs.get .rdi = addr a.block)
    (v1 : s132.regs.get .rsi = addr a.terminal)
    (v2 : s132.regs.get .rdx = addr a.parent)
    (v3 : s132.regs.get .rcx = addr a.config)
    (v4 : s132.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultFirst2 a) m) : Tracks e m a s132 (pathFirst2 e a) := by
  unfold pathFirst2
  unfold resultFirst2 at ok
  have ptr132 : s132.regs.get .r8 + addr 24 = addr ((payload a)+24) := by
    rw [(show s132.regs.get .r8 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl
  have val132 : s132.mem.readSize .q (addr ((payload a)+24)) = addr a.payloadHash.w2 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPayloadHash2 he).fit,
      show s132.mem.read = m from mem,(readPayloadHash2 he).value]
  let s136 := next (put s132 .r9 (addr a.payloadHash.w2)) 4
  have st132 : step i132 s132 = s136 := by
    refine Eq.trans (movRead s132 .r9 .r8 (addr 24) 4 H132.live) ?_
    rw [ptr132,val132] <;> rfl
  have f132 : Link e m a s132 s136 132 i132 [⟨false,addr ((payload a)+24),8⟩] :=
    link ha (s := s132) H132 img132 rfl (by change 132 + 4 ≤ 474;decide) st132 rfl rfl rfl (by
      change [DataAccess.mk false (s132.regs.get .r8 + 0#64 + addr 24) 8] = _
      rw [BitVec.add_zero,ptr132])
  have H136 : At e s136 136 s136.mem := by
    refine ⟨H132.live,?_,rfl,?_,H132.direction,H132.fp⟩
    · change s132.rip + addr 4 = _;rw [H132.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H132.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s136 s132 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img136 : bytesLoaded (imageBytes (shape a)) e.base s136.mem := img132
  have ptr136 : s136.regs.get .rsi + addr 16 = addr (a.terminal+16) := by
    rw [(show s136.regs.get .rsi = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl
  have val136 : s136.mem.readSize .q (addr (a.terminal+16)) = addr a.terminalHash.w2 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readTerminalHash2 he ht).fit,
      show s136.mem.read = m from mem,(readTerminalHash2 he ht).value]
  let s140 := next (put s136 .r10 (addr a.terminalHash.w2)) 4
  have st136 : step i136 s136 = s140 := by
    refine Eq.trans (movRead s136 .r10 .rsi (addr 16) 4 H136.live) ?_
    rw [ptr136,val136] <;> rfl
  have f136 : Link e m a s136 s140 136 i136 [⟨false,addr (a.terminal+16),8⟩] :=
    link ha (s := s136) H136 img136 rfl (by change 136 + 4 ≤ 474;decide) st136 rfl rfl rfl (by
      change [DataAccess.mk false (s136.regs.get .rsi + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr136])
  have H140 : At e s140 140 s140.mem := by
    refine ⟨H136.live,?_,rfl,?_,H136.direction,H136.fp⟩
    · change s136.rip + addr 4 = _;rw [H136.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H136.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s140 s136 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img140 : bytesLoaded (imageBytes (shape a)) e.base s140.mem := img136
  let s143 := compared s140
  have st140 : step i140 s140 = s143 := doCmp _ H140.live
  have f140 : Link e m a s140 s143 140 i140 [] :=
    link ha (s := s140) H140 img140 rfl (by change 140 + 3 ≤ 474;decide) st140 rfl rfl rfl rfl
  have H143 : At e s143 143 s143.mem := by
    refine ⟨H140.live,?_,rfl,?_,H140.direction,H140.fp⟩
    · change s140.rip + addr 3 = _;rw [H140.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H140.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s143 s140 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img143 : bytesLoaded (imageBytes (shape a)) e.base s143.mem := img140
  have flag143 : Cc.eval .ne s143.flags = decide (a.payloadHash.w2 ≠ a.terminalHash.w2) := by
    change Cc.eval .ne (Flags.sub .q (s140.regs.get .r9) (s140.regs.get .r10) s140.flags) = _
    rw [(show s140.regs.get .r9 = addr a.payloadHash.w2 from rfl),(show s140.regs.get .r10 = addr a.terminalHash.w2 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readPayloadHash2 he).bound,addr_exact (readTerminalHash2 he ht).bound] <;> omega
  let s149 := {s143 with rip := e.base + addr (if decide (a.payloadHash.w2 ≠ a.terminalHash.w2) then 381 else 149)}
  have st143 : step i143 s143 = s149 :=
    branchStep (len := 6) (off := 143) (d := 232) (dst := 381) .ne e H143.pc H143.live
      (bytesLoaded_canonical_at img143 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag143
  have f143 : Link e m a s143 s149 143 i143 [] :=
    link ha (s := s143) H143 img143 rfl (by change 143 + 6 ≤ 474;decide) st143 rfl rfl rfl rfl
  have img149 : bytesLoaded (imageBytes (shape a)) e.base s149.mem := img143
  by_cases no143 : a.payloadHash.w2 ≠ a.terminalHash.w2
  · have taken : At e s149 381 s149.mem :=
      ⟨H143.live,by unfold s149;rw [decide_eq_true no143];rfl,rfl,H143.regs,H143.direction,H143.fp⟩
    rw [ite_eq_left no143] at ok ⊢
    exact f132 (f136 (f140 (f143 (finishBad he ha s149 taken img149 (show Post m a 47 s132.mem.read by rw [mem];exact ok)))))
  have H149 : At e s149 149 s149.mem :=
    ⟨H143.live,by unfold s149;rw [decide_eq_false no143];rfl,rfl,H143.regs,H143.direction,H143.fp⟩
  rw [ite_eq_right no143] at ok ⊢
  exact f132 (f136 (f140 (f143 (stageFirst3 he ha ht hp s149 H149 img149 mem v0 v1 v2 v3 v4 ok))))

private theorem stageFirst1 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s115 : Cpu) (H115 : At e s115 115 s115.mem)
    (img115 : bytesLoaded (imageBytes (shape a)) e.base s115.mem) (mem : s115.mem.read = m)
    (v0 : s115.regs.get .rdi = addr a.block)
    (v1 : s115.regs.get .rsi = addr a.terminal)
    (v2 : s115.regs.get .rdx = addr a.parent)
    (v3 : s115.regs.get .rcx = addr a.config)
    (v4 : s115.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultFirst1 a) m) : Tracks e m a s115 (pathFirst1 e a) := by
  unfold pathFirst1
  unfold resultFirst1 at ok
  have ptr115 : s115.regs.get .r8 + addr 16 = addr ((payload a)+16) := by
    rw [(show s115.regs.get .r8 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl
  have val115 : s115.mem.readSize .q (addr ((payload a)+16)) = addr a.payloadHash.w1 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPayloadHash1 he).fit,
      show s115.mem.read = m from mem,(readPayloadHash1 he).value]
  let s119 := next (put s115 .r9 (addr a.payloadHash.w1)) 4
  have st115 : step i115 s115 = s119 := by
    refine Eq.trans (movRead s115 .r9 .r8 (addr 16) 4 H115.live) ?_
    rw [ptr115,val115] <;> rfl
  have f115 : Link e m a s115 s119 115 i115 [⟨false,addr ((payload a)+16),8⟩] :=
    link ha (s := s115) H115 img115 rfl (by change 115 + 4 ≤ 474;decide) st115 rfl rfl rfl (by
      change [DataAccess.mk false (s115.regs.get .r8 + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr115])
  have H119 : At e s119 119 s119.mem := by
    refine ⟨H115.live,?_,rfl,?_,H115.direction,H115.fp⟩
    · change s115.rip + addr 4 = _;rw [H115.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H115.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s119 s115 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img119 : bytesLoaded (imageBytes (shape a)) e.base s119.mem := img115
  have ptr119 : s119.regs.get .rsi + addr 8 = addr (a.terminal+8) := by
    rw [(show s119.regs.get .rsi = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl
  have val119 : s119.mem.readSize .q (addr (a.terminal+8)) = addr a.terminalHash.w1 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readTerminalHash1 he ht).fit,
      show s119.mem.read = m from mem,(readTerminalHash1 he ht).value]
  let s123 := next (put s119 .r10 (addr a.terminalHash.w1)) 4
  have st119 : step i119 s119 = s123 := by
    refine Eq.trans (movRead s119 .r10 .rsi (addr 8) 4 H119.live) ?_
    rw [ptr119,val119] <;> rfl
  have f119 : Link e m a s119 s123 119 i119 [⟨false,addr (a.terminal+8),8⟩] :=
    link ha (s := s119) H119 img119 rfl (by change 119 + 4 ≤ 474;decide) st119 rfl rfl rfl (by
      change [DataAccess.mk false (s119.regs.get .rsi + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr119])
  have H123 : At e s123 123 s123.mem := by
    refine ⟨H119.live,?_,rfl,?_,H119.direction,H119.fp⟩
    · change s119.rip + addr 4 = _;rw [H119.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H119.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s123 s119 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img123 : bytesLoaded (imageBytes (shape a)) e.base s123.mem := img119
  let s126 := compared s123
  have st123 : step i123 s123 = s126 := doCmp _ H123.live
  have f123 : Link e m a s123 s126 123 i123 [] :=
    link ha (s := s123) H123 img123 rfl (by change 123 + 3 ≤ 474;decide) st123 rfl rfl rfl rfl
  have H126 : At e s126 126 s126.mem := by
    refine ⟨H123.live,?_,rfl,?_,H123.direction,H123.fp⟩
    · change s123.rip + addr 3 = _;rw [H123.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H123.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s126 s123 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img126 : bytesLoaded (imageBytes (shape a)) e.base s126.mem := img123
  have flag126 : Cc.eval .ne s126.flags = decide (a.payloadHash.w1 ≠ a.terminalHash.w1) := by
    change Cc.eval .ne (Flags.sub .q (s123.regs.get .r9) (s123.regs.get .r10) s123.flags) = _
    rw [(show s123.regs.get .r9 = addr a.payloadHash.w1 from rfl),(show s123.regs.get .r10 = addr a.terminalHash.w1 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readPayloadHash1 he).bound,addr_exact (readTerminalHash1 he ht).bound] <;> omega
  let s132 := {s126 with rip := e.base + addr (if decide (a.payloadHash.w1 ≠ a.terminalHash.w1) then 381 else 132)}
  have st126 : step i126 s126 = s132 :=
    branchStep (len := 6) (off := 126) (d := 249) (dst := 381) .ne e H126.pc H126.live
      (bytesLoaded_canonical_at img126 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag126
  have f126 : Link e m a s126 s132 126 i126 [] :=
    link ha (s := s126) H126 img126 rfl (by change 126 + 6 ≤ 474;decide) st126 rfl rfl rfl rfl
  have img132 : bytesLoaded (imageBytes (shape a)) e.base s132.mem := img126
  by_cases no126 : a.payloadHash.w1 ≠ a.terminalHash.w1
  · have taken : At e s132 381 s132.mem :=
      ⟨H126.live,by unfold s132;rw [decide_eq_true no126];rfl,rfl,H126.regs,H126.direction,H126.fp⟩
    rw [ite_eq_left no126] at ok ⊢
    exact f115 (f119 (f123 (f126 (finishBad he ha s132 taken img132 (show Post m a 47 s115.mem.read by rw [mem];exact ok)))))
  have H132 : At e s132 132 s132.mem :=
    ⟨H126.live,by unfold s132;rw [decide_eq_false no126];rfl,rfl,H126.regs,H126.direction,H126.fp⟩
  rw [ite_eq_right no126] at ok ⊢
  exact f115 (f119 (f123 (f126 (stageFirst2 he ha ht hp s132 H132 img132 mem v0 v1 v2 v3 v4 ok))))

private theorem stageFirst0 (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s99 : Cpu) (H99 : At e s99 99 s99.mem)
    (img99 : bytesLoaded (imageBytes (shape a)) e.base s99.mem) (mem : s99.mem.read = m)
    (v0 : s99.regs.get .rdi = addr a.block)
    (v1 : s99.regs.get .rsi = addr a.terminal)
    (v2 : s99.regs.get .rdx = addr a.parent)
    (v3 : s99.regs.get .rcx = addr a.config)
    (v4 : s99.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultFirst0 a) m) : Tracks e m a s99 (pathFirst0 e a) := by
  unfold pathFirst0
  unfold resultFirst0 at ok
  have ptr99 : s99.regs.get .r8 + addr 8 = addr ((payload a)+8) := by
    rw [(show s99.regs.get .r8 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl
  have val99 : s99.mem.readSize .q (addr ((payload a)+8)) = addr a.payloadHash.w0 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPayloadHash0 he).fit,
      show s99.mem.read = m from mem,(readPayloadHash0 he).value]
  let s103 := next (put s99 .r9 (addr a.payloadHash.w0)) 4
  have st99 : step i99 s99 = s103 := by
    refine Eq.trans (movRead s99 .r9 .r8 (addr 8) 4 H99.live) ?_
    rw [ptr99,val99] <;> rfl
  have f99 : Link e m a s99 s103 99 i99 [⟨false,addr ((payload a)+8),8⟩] :=
    link ha (s := s99) H99 img99 rfl (by change 99 + 4 ≤ 474;decide) st99 rfl rfl rfl (by
      change [DataAccess.mk false (s99.regs.get .r8 + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr99])
  have H103 : At e s103 103 s103.mem := by
    refine ⟨H99.live,?_,rfl,?_,H99.direction,H99.fp⟩
    · change s99.rip + addr 4 = _;rw [H99.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H99.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s103 s99 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img103 : bytesLoaded (imageBytes (shape a)) e.base s103.mem := img99
  have ptr103 : s103.regs.get .rsi + addr 0 = addr a.terminal := by
    rw [(show s103.regs.get .rsi = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl
  have val103 : s103.mem.readSize .q (addr a.terminal) = addr a.terminalHash.w0 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readTerminalHash0 he ht).fit,
      show s103.mem.read = m from mem,(readTerminalHash0 he ht).value]
  let s106 := next (put s103 .r10 (addr a.terminalHash.w0)) 3
  have st103 : step i103 s103 = s106 := by
    refine Eq.trans (movRead s103 .r10 .rsi (addr 0) 3 H103.live) ?_
    rw [ptr103,val103] <;> rfl
  have f103 : Link e m a s103 s106 103 i103 [⟨false,addr a.terminal,8⟩] :=
    link ha (s := s103) H103 img103 rfl (by change 103 + 3 ≤ 474;decide) st103 rfl rfl rfl (by
      change [DataAccess.mk false (s103.regs.get .rsi + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr103])
  have H106 : At e s106 106 s106.mem := by
    refine ⟨H103.live,?_,rfl,?_,H103.direction,H103.fp⟩
    · change s103.rip + addr 3 = _;rw [H103.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H103.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s106 s103 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img106 : bytesLoaded (imageBytes (shape a)) e.base s106.mem := img103
  let s109 := compared s106
  have st106 : step i106 s106 = s109 := doCmp _ H106.live
  have f106 : Link e m a s106 s109 106 i106 [] :=
    link ha (s := s106) H106 img106 rfl (by change 106 + 3 ≤ 474;decide) st106 rfl rfl rfl rfl
  have H109 : At e s109 109 s109.mem := by
    refine ⟨H106.live,?_,rfl,?_,H106.direction,H106.fp⟩
    · change s106.rip + addr 3 = _;rw [H106.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H106.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s109 s106 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img109 : bytesLoaded (imageBytes (shape a)) e.base s109.mem := img106
  have flag109 : Cc.eval .ne s109.flags = decide (a.payloadHash.w0 ≠ a.terminalHash.w0) := by
    change Cc.eval .ne (Flags.sub .q (s106.regs.get .r9) (s106.regs.get .r10) s106.flags) = _
    rw [(show s106.regs.get .r9 = addr a.payloadHash.w0 from rfl),(show s106.regs.get .r10 = addr a.terminalHash.w0 from rfl)]
    rw [neq]
    apply decide_eq_decide.mpr
    rw [ne_eq,← BitVec.toNat_inj,addr_exact (readPayloadHash0 he).bound,addr_exact (readTerminalHash0 he ht).bound] <;> omega
  let s115 := {s109 with rip := e.base + addr (if decide (a.payloadHash.w0 ≠ a.terminalHash.w0) then 381 else 115)}
  have st109 : step i109 s109 = s115 :=
    branchStep (len := 6) (off := 109) (d := 266) (dst := 381) .ne e H109.pc H109.live
      (bytesLoaded_canonical_at img109 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag109
  have f109 : Link e m a s109 s115 109 i109 [] :=
    link ha (s := s109) H109 img109 rfl (by change 109 + 6 ≤ 474;decide) st109 rfl rfl rfl rfl
  have img115 : bytesLoaded (imageBytes (shape a)) e.base s115.mem := img109
  by_cases no109 : a.payloadHash.w0 ≠ a.terminalHash.w0
  · have taken : At e s115 381 s115.mem :=
      ⟨H109.live,by unfold s115;rw [decide_eq_true no109];rfl,rfl,H109.regs,H109.direction,H109.fp⟩
    rw [ite_eq_left no109] at ok ⊢
    exact f99 (f103 (f106 (f109 (finishBad he ha s115 taken img115 (show Post m a 47 s99.mem.read by rw [mem];exact ok)))))
  have H115 : At e s115 115 s115.mem :=
    ⟨H109.live,by unfold s115;rw [decide_eq_false no109];rfl,rfl,H109.regs,H109.direction,H109.fp⟩
  rw [ite_eq_right no109] at ok ⊢
  exact f99 (f103 (f106 (f109 (stageFirst1 he ha ht hp s115 H115 img115 mem v0 v1 v2 v3 v4 ok))))

private theorem stageParentPresent (he : Entry m a) (ha : admitted e m a) (ht : a.terminal ≠ 0)
    (s90 : Cpu) (H90 : At e s90 90 s90.mem)
    (img90 : bytesLoaded (imageBytes (shape a)) e.base s90.mem) (mem : s90.mem.read = m)
    (v0 : s90.regs.get .rdi = addr a.block)
    (v1 : s90.regs.get .rsi = addr a.terminal)
    (v2 : s90.regs.get .rdx = addr a.parent)
    (v3 : s90.regs.get .rcx = addr a.config)
    (v4 : s90.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultParentPresent a) m) : Tracks e m a s90 (pathParentPresent e a) := by
  unfold pathParentPresent
  unfold resultParentPresent at ok
  let s93 := tested s90 .rdx
  have st90 : step i90 s90 = s93 := doTest _ _ H90.live
  have f90 : Link e m a s90 s93 90 i90 [] :=
    link ha (s := s90) H90 img90 rfl (by change 90 + 3 ≤ 474;decide) st90 rfl rfl rfl rfl
  have H93 : At e s93 93 s93.mem := by
    refine ⟨H90.live,?_,rfl,?_,H90.direction,H90.fp⟩
    · change s90.rip + addr 3 = _;rw [H90.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H90.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s93 s90 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img93 : bytesLoaded (imageBytes (shape a)) e.base s93.mem := img90
  have flag93 : Cc.eval .e s93.flags = decide (a.parent = 0) := by
    have eq : addr a.parent = 0 ↔ a.parent = 0 := by
      rw [← BitVec.toNat_inj,addr_exact (parentBound he)];rfl
    rw [show s93 = tested s90 .rdx from rfl,testFlag,(show s90.regs.get .rdx = addr a.parent from v2)]
    exact decide_eq_decide.mpr eq
  let s99 := {s93 with rip := e.base + addr (if decide (a.parent = 0) then 381 else 99)}
  have st93 : step i93 s93 = s99 :=
    branchStep (len := 6) (off := 93) (d := 282) (dst := 381) .e e H93.pc H93.live
      (bytesLoaded_canonical_at img93 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag93
  have f93 : Link e m a s93 s99 93 i93 [] :=
    link ha (s := s93) H93 img93 rfl (by change 93 + 6 ≤ 474;decide) st93 rfl rfl rfl rfl
  have img99 : bytesLoaded (imageBytes (shape a)) e.base s99.mem := img93
  by_cases hp : a.parent = 0
  · have taken : At e s99 381 s99.mem :=
      ⟨H93.live,by unfold s99;rw [decide_eq_true hp];rfl,rfl,H93.regs,H93.direction,H93.fp⟩
    rw [ite_eq_left hp] at ok ⊢
    exact f90 (f93 (finishBad he ha s99 taken img99 (show Post m a 47 s90.mem.read by rw [mem];exact ok)))
  have H99 : At e s99 99 s99.mem :=
    ⟨H93.live,by unfold s99;rw [decide_eq_false hp];rfl,rfl,H93.regs,H93.direction,H93.fp⟩
  rw [ite_eq_right hp] at ok ⊢
  exact f90 (f93 (stageFirst0 he ha ht hp s99 H99 img99 mem v0 v1 v2 v3 v4 ok))

private theorem stageBlockPresent (he : Entry m a) (ha : admitted e m a)
    (s81 : Cpu) (H81 : At e s81 81 s81.mem)
    (img81 : bytesLoaded (imageBytes (shape a)) e.base s81.mem) (mem : s81.mem.read = m)
    (v0 : s81.regs.get .rdi = addr a.block)
    (v1 : s81.regs.get .rsi = addr a.terminal)
    (v2 : s81.regs.get .rdx = addr a.parent)
    (v3 : s81.regs.get .rcx = addr a.config)
    (v4 : s81.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultBlockPresent a) m) : Tracks e m a s81 (pathBlockPresent e a) := by
  unfold pathBlockPresent
  unfold resultBlockPresent at ok
  let s84 := tested s81 .rsi
  have st81 : step i81 s81 = s84 := doTest _ _ H81.live
  have f81 : Link e m a s81 s84 81 i81 [] :=
    link ha (s := s81) H81 img81 rfl (by change 81 + 3 ≤ 474;decide) st81 rfl rfl rfl rfl
  have H84 : At e s84 84 s84.mem := by
    refine ⟨H81.live,?_,rfl,?_,H81.direction,H81.fp⟩
    · change s81.rip + addr 3 = _;rw [H81.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H81.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s84 s81 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img84 : bytesLoaded (imageBytes (shape a)) e.base s84.mem := img81
  have flag84 : Cc.eval .e s84.flags = decide (a.terminal = 0) := by
    have eq : addr a.terminal = 0 ↔ a.terminal = 0 := by
      rw [← BitVec.toNat_inj,addr_exact (terminalBound he)];rfl
    rw [show s84 = tested s81 .rsi from rfl,testFlag,(show s81.regs.get .rsi = addr a.terminal from v1)]
    exact decide_eq_decide.mpr eq
  let s90 := {s84 with rip := e.base + addr (if decide (a.terminal = 0) then 381 else 90)}
  have st84 : step i84 s84 = s90 :=
    branchStep (len := 6) (off := 84) (d := 291) (dst := 381) .e e H84.pc H84.live
      (bytesLoaded_canonical_at img84 381 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag84
  have f84 : Link e m a s84 s90 84 i84 [] :=
    link ha (s := s84) H84 img84 rfl (by change 84 + 6 ≤ 474;decide) st84 rfl rfl rfl rfl
  have img90 : bytesLoaded (imageBytes (shape a)) e.base s90.mem := img84
  by_cases ht : a.terminal = 0
  · have taken : At e s90 381 s90.mem :=
      ⟨H84.live,by unfold s90;rw [decide_eq_true ht];rfl,rfl,H84.regs,H84.direction,H84.fp⟩
    rw [ite_eq_left ht] at ok ⊢
    exact f81 (f84 (finishBad he ha s90 taken img90 (show Post m a 47 s81.mem.read by rw [mem];exact ok)))
  have H90 : At e s90 90 s90.mem :=
    ⟨H84.live,by unfold s90;rw [decide_eq_false ht];rfl,rfl,H84.regs,H84.direction,H84.fp⟩
  rw [ite_eq_right ht] at ok ⊢
  exact f81 (f84 (stageParentPresent he ha ht s90 H90 img90 mem v0 v1 v2 v3 v4 ok))

private theorem stageHash3 (he : Entry m a) (ha : admitted e m a)
    (s65 : Cpu) (H65 : At e s65 65 s65.mem)
    (img65 : bytesLoaded (imageBytes (shape a)) e.base s65.mem) (mem : s65.mem.read = m)
    (v0 : s65.regs.get .rdi = addr a.block)
    (v1 : s65.regs.get .rsi = addr a.terminal)
    (v2 : s65.regs.get .rdx = addr a.parent)
    (v3 : s65.regs.get .rcx = addr a.config)
    (v4 : s65.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultHash3 a) m) : Tracks e m a s65 (pathHash3 e a) := by
  unfold pathHash3
  unfold resultHash3 at ok
  have ptr65 : s65.regs.get .rcx + addr 1008 = addr (a.config+1008) := by
    rw [(show s65.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val65 : s65.mem.readSize .q (addr (a.config+1008)) = addr a.overrideHash.w3 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readOverrideHash3 he).fit,
      show s65.mem.read = m from mem,(readOverrideHash3 he).value]
  let s72 := next (put s65 .r9 (addr a.overrideHash.w3)) 7
  have st65 : step i65 s65 = s72 := by
    refine Eq.trans (movRead s65 .r9 .rcx (addr 1008) 7 H65.live) ?_
    rw [ptr65,val65] <;> rfl
  have f65 : Link e m a s65 s72 65 i65 [⟨false,addr (a.config+1008),8⟩] :=
    link ha (s := s65) H65 img65 rfl (by change 65 + 7 ≤ 474;decide) st65 rfl rfl rfl (by
      change [DataAccess.mk false (s65.regs.get .rcx + 0#64 + addr 1008) 8] = _
      rw [BitVec.add_zero,ptr65])
  have H72 : At e s72 72 s72.mem := by
    refine ⟨H65.live,?_,rfl,?_,H65.direction,H65.fp⟩
    · change s65.rip + addr 7 = _;rw [H65.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H65.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s72 s65 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img72 : bytesLoaded (imageBytes (shape a)) e.base s72.mem := img65
  let s75 := tested s72 .r9
  have st72 : step i72 s72 = s75 := doTest _ _ H72.live
  have f72 : Link e m a s72 s75 72 i72 [] :=
    link ha (s := s72) H72 img72 rfl (by change 72 + 3 ≤ 474;decide) st72 rfl rfl rfl rfl
  have H75 : At e s75 75 s75.mem := by
    refine ⟨H72.live,?_,rfl,?_,H72.direction,H72.fp⟩
    · change s72.rip + addr 3 = _;rw [H72.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H72.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s75 s72 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img75 : bytesLoaded (imageBytes (shape a)) e.base s75.mem := img72
  have flag75 : Cc.eval .ne s75.flags = decide (a.overrideHash.w3 ≠ 0) := by
    have eq : addr a.overrideHash.w3 = 0 ↔ a.overrideHash.w3 = 0 := by
      rw [← BitVec.toNat_inj,addr_exact (readOverrideHash3 he).bound];rfl
    change (!Cc.eval .e (tested s72 .r9).flags) = _
    rw [testFlag,(show s72.regs.get .r9 = addr a.overrideHash.w3 from rfl)]
    by_cases h : a.overrideHash.w3 = 0
    · rw [decide_eq_true (eq.mpr h),decide_eq_false (fun hn => hn h)];rfl
    · rw [decide_eq_false (mt eq.mp h),decide_eq_true h];rfl
  let s81 := {s75 with rip := e.base + addr (if decide (a.overrideHash.w3 ≠ 0) then 387 else 81)}
  have st75 : step i75 s75 = s81 :=
    branchStep (len := 6) (off := 75) (d := 306) (dst := 387) .ne e H75.pc H75.live
      (bytesLoaded_canonical_at img75 387 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag75
  have f75 : Link e m a s75 s81 75 i75 [] :=
    link ha (s := s75) H75 img75 rfl (by change 75 + 6 ≤ 474;decide) st75 rfl rfl rfl rfl
  have img81 : bytesLoaded (imageBytes (shape a)) e.base s81.mem := img75
  by_cases no75 : a.overrideHash.w3 ≠ 0
  · have taken : At e s81 387 s81.mem :=
      ⟨H75.live,by unfold s81;rw [decide_eq_true no75];rfl,rfl,H75.regs,H75.direction,H75.fp⟩
    rw [ite_eq_left no75] at ok ⊢
    exact f65 (f72 (f75 (stageActivation he ha s81 taken img81 mem v0 v1 v2 v3 v4 ok)))
  have H81 : At e s81 81 s81.mem :=
    ⟨H75.live,by unfold s81;rw [decide_eq_false no75];rfl,rfl,H75.regs,H75.direction,H75.fp⟩
  rw [ite_eq_right no75] at ok ⊢
  exact f65 (f72 (f75 (stageBlockPresent he ha s81 H81 img81 mem v0 v1 v2 v3 v4 ok)))

private theorem stageHash2 (he : Entry m a) (ha : admitted e m a)
    (s49 : Cpu) (H49 : At e s49 49 s49.mem)
    (img49 : bytesLoaded (imageBytes (shape a)) e.base s49.mem) (mem : s49.mem.read = m)
    (v0 : s49.regs.get .rdi = addr a.block)
    (v1 : s49.regs.get .rsi = addr a.terminal)
    (v2 : s49.regs.get .rdx = addr a.parent)
    (v3 : s49.regs.get .rcx = addr a.config)
    (v4 : s49.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultHash2 a) m) : Tracks e m a s49 (pathHash2 e a) := by
  unfold pathHash2
  unfold resultHash2 at ok
  have ptr49 : s49.regs.get .rcx + addr 1000 = addr (a.config+1000) := by
    rw [(show s49.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val49 : s49.mem.readSize .q (addr (a.config+1000)) = addr a.overrideHash.w2 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readOverrideHash2 he).fit,
      show s49.mem.read = m from mem,(readOverrideHash2 he).value]
  let s56 := next (put s49 .r9 (addr a.overrideHash.w2)) 7
  have st49 : step i49 s49 = s56 := by
    refine Eq.trans (movRead s49 .r9 .rcx (addr 1000) 7 H49.live) ?_
    rw [ptr49,val49] <;> rfl
  have f49 : Link e m a s49 s56 49 i49 [⟨false,addr (a.config+1000),8⟩] :=
    link ha (s := s49) H49 img49 rfl (by change 49 + 7 ≤ 474;decide) st49 rfl rfl rfl (by
      change [DataAccess.mk false (s49.regs.get .rcx + 0#64 + addr 1000) 8] = _
      rw [BitVec.add_zero,ptr49])
  have H56 : At e s56 56 s56.mem := by
    refine ⟨H49.live,?_,rfl,?_,H49.direction,H49.fp⟩
    · change s49.rip + addr 7 = _;rw [H49.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H49.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s56 s49 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img56 : bytesLoaded (imageBytes (shape a)) e.base s56.mem := img49
  let s59 := tested s56 .r9
  have st56 : step i56 s56 = s59 := doTest _ _ H56.live
  have f56 : Link e m a s56 s59 56 i56 [] :=
    link ha (s := s56) H56 img56 rfl (by change 56 + 3 ≤ 474;decide) st56 rfl rfl rfl rfl
  have H59 : At e s59 59 s59.mem := by
    refine ⟨H56.live,?_,rfl,?_,H56.direction,H56.fp⟩
    · change s56.rip + addr 3 = _;rw [H56.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H56.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s59 s56 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img59 : bytesLoaded (imageBytes (shape a)) e.base s59.mem := img56
  have flag59 : Cc.eval .ne s59.flags = decide (a.overrideHash.w2 ≠ 0) := by
    have eq : addr a.overrideHash.w2 = 0 ↔ a.overrideHash.w2 = 0 := by
      rw [← BitVec.toNat_inj,addr_exact (readOverrideHash2 he).bound];rfl
    change (!Cc.eval .e (tested s56 .r9).flags) = _
    rw [testFlag,(show s56.regs.get .r9 = addr a.overrideHash.w2 from rfl)]
    by_cases h : a.overrideHash.w2 = 0
    · rw [decide_eq_true (eq.mpr h),decide_eq_false (fun hn => hn h)];rfl
    · rw [decide_eq_false (mt eq.mp h),decide_eq_true h];rfl
  let s65 := {s59 with rip := e.base + addr (if decide (a.overrideHash.w2 ≠ 0) then 387 else 65)}
  have st59 : step i59 s59 = s65 :=
    branchStep (len := 6) (off := 59) (d := 322) (dst := 387) .ne e H59.pc H59.live
      (bytesLoaded_canonical_at img59 387 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag59
  have f59 : Link e m a s59 s65 59 i59 [] :=
    link ha (s := s59) H59 img59 rfl (by change 59 + 6 ≤ 474;decide) st59 rfl rfl rfl rfl
  have img65 : bytesLoaded (imageBytes (shape a)) e.base s65.mem := img59
  by_cases no59 : a.overrideHash.w2 ≠ 0
  · have taken : At e s65 387 s65.mem :=
      ⟨H59.live,by unfold s65;rw [decide_eq_true no59];rfl,rfl,H59.regs,H59.direction,H59.fp⟩
    rw [ite_eq_left no59] at ok ⊢
    exact f49 (f56 (f59 (stageActivation he ha s65 taken img65 mem v0 v1 v2 v3 v4 ok)))
  have H65 : At e s65 65 s65.mem :=
    ⟨H59.live,by unfold s65;rw [decide_eq_false no59];rfl,rfl,H59.regs,H59.direction,H59.fp⟩
  rw [ite_eq_right no59] at ok ⊢
  exact f49 (f56 (f59 (stageHash3 he ha s65 H65 img65 mem v0 v1 v2 v3 v4 ok)))

private theorem stageHash1 (he : Entry m a) (ha : admitted e m a)
    (s33 : Cpu) (H33 : At e s33 33 s33.mem)
    (img33 : bytesLoaded (imageBytes (shape a)) e.base s33.mem) (mem : s33.mem.read = m)
    (v0 : s33.regs.get .rdi = addr a.block)
    (v1 : s33.regs.get .rsi = addr a.terminal)
    (v2 : s33.regs.get .rdx = addr a.parent)
    (v3 : s33.regs.get .rcx = addr a.config)
    (v4 : s33.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultHash1 a) m) : Tracks e m a s33 (pathHash1 e a) := by
  unfold pathHash1
  unfold resultHash1 at ok
  have ptr33 : s33.regs.get .rcx + addr 992 = addr (a.config+992) := by
    rw [(show s33.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val33 : s33.mem.readSize .q (addr (a.config+992)) = addr a.overrideHash.w1 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readOverrideHash1 he).fit,
      show s33.mem.read = m from mem,(readOverrideHash1 he).value]
  let s40 := next (put s33 .r9 (addr a.overrideHash.w1)) 7
  have st33 : step i33 s33 = s40 := by
    refine Eq.trans (movRead s33 .r9 .rcx (addr 992) 7 H33.live) ?_
    rw [ptr33,val33] <;> rfl
  have f33 : Link e m a s33 s40 33 i33 [⟨false,addr (a.config+992),8⟩] :=
    link ha (s := s33) H33 img33 rfl (by change 33 + 7 ≤ 474;decide) st33 rfl rfl rfl (by
      change [DataAccess.mk false (s33.regs.get .rcx + 0#64 + addr 992) 8] = _
      rw [BitVec.add_zero,ptr33])
  have H40 : At e s40 40 s40.mem := by
    refine ⟨H33.live,?_,rfl,?_,H33.direction,H33.fp⟩
    · change s33.rip + addr 7 = _;rw [H33.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H33.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s40 s33 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img40 : bytesLoaded (imageBytes (shape a)) e.base s40.mem := img33
  let s43 := tested s40 .r9
  have st40 : step i40 s40 = s43 := doTest _ _ H40.live
  have f40 : Link e m a s40 s43 40 i40 [] :=
    link ha (s := s40) H40 img40 rfl (by change 40 + 3 ≤ 474;decide) st40 rfl rfl rfl rfl
  have H43 : At e s43 43 s43.mem := by
    refine ⟨H40.live,?_,rfl,?_,H40.direction,H40.fp⟩
    · change s40.rip + addr 3 = _;rw [H40.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H40.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s43 s40 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img43 : bytesLoaded (imageBytes (shape a)) e.base s43.mem := img40
  have flag43 : Cc.eval .ne s43.flags = decide (a.overrideHash.w1 ≠ 0) := by
    have eq : addr a.overrideHash.w1 = 0 ↔ a.overrideHash.w1 = 0 := by
      rw [← BitVec.toNat_inj,addr_exact (readOverrideHash1 he).bound];rfl
    change (!Cc.eval .e (tested s40 .r9).flags) = _
    rw [testFlag,(show s40.regs.get .r9 = addr a.overrideHash.w1 from rfl)]
    by_cases h : a.overrideHash.w1 = 0
    · rw [decide_eq_true (eq.mpr h),decide_eq_false (fun hn => hn h)];rfl
    · rw [decide_eq_false (mt eq.mp h),decide_eq_true h];rfl
  let s49 := {s43 with rip := e.base + addr (if decide (a.overrideHash.w1 ≠ 0) then 387 else 49)}
  have st43 : step i43 s43 = s49 :=
    branchStep (len := 6) (off := 43) (d := 338) (dst := 387) .ne e H43.pc H43.live
      (bytesLoaded_canonical_at img43 387 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag43
  have f43 : Link e m a s43 s49 43 i43 [] :=
    link ha (s := s43) H43 img43 rfl (by change 43 + 6 ≤ 474;decide) st43 rfl rfl rfl rfl
  have img49 : bytesLoaded (imageBytes (shape a)) e.base s49.mem := img43
  by_cases no43 : a.overrideHash.w1 ≠ 0
  · have taken : At e s49 387 s49.mem :=
      ⟨H43.live,by unfold s49;rw [decide_eq_true no43];rfl,rfl,H43.regs,H43.direction,H43.fp⟩
    rw [ite_eq_left no43] at ok ⊢
    exact f33 (f40 (f43 (stageActivation he ha s49 taken img49 mem v0 v1 v2 v3 v4 ok)))
  have H49 : At e s49 49 s49.mem :=
    ⟨H43.live,by unfold s49;rw [decide_eq_false no43];rfl,rfl,H43.regs,H43.direction,H43.fp⟩
  rw [ite_eq_right no43] at ok ⊢
  exact f33 (f40 (f43 (stageHash2 he ha s49 H49 img49 mem v0 v1 v2 v3 v4 ok)))

private theorem stageHash0 (he : Entry m a) (ha : admitted e m a)
    (s17 : Cpu) (H17 : At e s17 17 s17.mem)
    (img17 : bytesLoaded (imageBytes (shape a)) e.base s17.mem) (mem : s17.mem.read = m)
    (v0 : s17.regs.get .rdi = addr a.block)
    (v1 : s17.regs.get .rsi = addr a.terminal)
    (v2 : s17.regs.get .rdx = addr a.parent)
    (v3 : s17.regs.get .rcx = addr a.config)
    (v4 : s17.regs.get .r8 = addr (payload a))
    (ok : Post m a (resultHash0 a) m) : Tracks e m a s17 (pathHash0 e a) := by
  unfold pathHash0
  unfold resultHash0 at ok
  have ptr17 : s17.regs.get .rcx + addr 984 = addr (a.config+984) := by
    rw [(show s17.regs.get .rcx = addr a.config from v3),← BitVec.ofNat_add] <;> rfl
  have val17 : s17.mem.readSize .q (addr (a.config+984)) = addr a.overrideHash.w0 := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readOverrideHash0 he).fit,
      show s17.mem.read = m from mem,(readOverrideHash0 he).value]
  let s24 := next (put s17 .r9 (addr a.overrideHash.w0)) 7
  have st17 : step i17 s17 = s24 := by
    refine Eq.trans (movRead s17 .r9 .rcx (addr 984) 7 H17.live) ?_
    rw [ptr17,val17] <;> rfl
  have f17 : Link e m a s17 s24 17 i17 [⟨false,addr (a.config+984),8⟩] :=
    link ha (s := s17) H17 img17 rfl (by change 17 + 7 ≤ 474;decide) st17 rfl rfl rfl (by
      change [DataAccess.mk false (s17.regs.get .rcx + 0#64 + addr 984) 8] = _
      rw [BitVec.add_zero,ptr17])
  have H24 : At e s24 24 s24.mem := by
    refine ⟨H17.live,?_,rfl,?_,H17.direction,H17.fp⟩
    · change s17.rip + addr 7 = _;rw [H17.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H17.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s24 s17 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img24 : bytesLoaded (imageBytes (shape a)) e.base s24.mem := img17
  let s27 := tested s24 .r9
  have st24 : step i24 s24 = s27 := doTest _ _ H24.live
  have f24 : Link e m a s24 s27 24 i24 [] :=
    link ha (s := s24) H24 img24 rfl (by change 24 + 3 ≤ 474;decide) st24 rfl rfl rfl rfl
  have H27 : At e s27 27 s27.mem := by
    refine ⟨H24.live,?_,rfl,?_,H24.direction,H24.fp⟩
    · change s24.rip + addr 3 = _;rw [H24.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H24.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s27 s24 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img27 : bytesLoaded (imageBytes (shape a)) e.base s27.mem := img24
  have flag27 : Cc.eval .ne s27.flags = decide (a.overrideHash.w0 ≠ 0) := by
    have eq : addr a.overrideHash.w0 = 0 ↔ a.overrideHash.w0 = 0 := by
      rw [← BitVec.toNat_inj,addr_exact (readOverrideHash0 he).bound];rfl
    change (!Cc.eval .e (tested s24 .r9).flags) = _
    rw [testFlag,(show s24.regs.get .r9 = addr a.overrideHash.w0 from rfl)]
    by_cases h : a.overrideHash.w0 = 0
    · rw [decide_eq_true (eq.mpr h),decide_eq_false (fun hn => hn h)];rfl
    · rw [decide_eq_false (mt eq.mp h),decide_eq_true h];rfl
  let s33 := {s27 with rip := e.base + addr (if decide (a.overrideHash.w0 ≠ 0) then 387 else 33)}
  have st27 : step i27 s27 = s33 :=
    branchStep (len := 6) (off := 27) (d := 354) (dst := 387) .ne e H27.pc H27.live
      (bytesLoaded_canonical_at img27 387 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag27
  have f27 : Link e m a s27 s33 27 i27 [] :=
    link ha (s := s27) H27 img27 rfl (by change 27 + 6 ≤ 474;decide) st27 rfl rfl rfl rfl
  have img33 : bytesLoaded (imageBytes (shape a)) e.base s33.mem := img27
  by_cases no27 : a.overrideHash.w0 ≠ 0
  · have taken : At e s33 387 s33.mem :=
      ⟨H27.live,by unfold s33;rw [decide_eq_true no27];rfl,rfl,H27.regs,H27.direction,H27.fp⟩
    rw [ite_eq_left no27] at ok ⊢
    exact f17 (f24 (f27 (stageActivation he ha s33 taken img33 mem v0 v1 v2 v3 v4 ok)))
  have H33 : At e s33 33 s33.mem :=
    ⟨H27.live,by unfold s33;rw [decide_eq_false no27];rfl,rfl,H27.regs,H27.direction,H27.fp⟩
  rw [ite_eq_right no27] at ok ⊢
  exact f17 (f24 (f27 (stageHash1 he ha s33 H33 img33 mem v0 v1 v2 v3 v4 ok)))

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  change Tracks e m a e.cpu (itinerary e a)
  let s0 := e.cpu
  have H0 : At e s0 0 s0.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have img0 := loaded ha H0
  have mem : s0.mem.read = m := funext ha.2.memory

  have v0 : s0.regs.get .rdi = addr a.block := ha.2.argValues 0 (by simp [argsList])
  have v1 : s0.regs.get .rsi = addr a.terminal := ha.2.argValues 1 (by simp [argsList])
  have v2 : s0.regs.get .rdx = addr a.parent := ha.2.argValues 2 (by simp [argsList])
  have v3 : s0.regs.get .rcx = addr a.config := ha.2.argValues 3 (by simp [argsList])
  have ptr0 : s0.regs.get .rdi + addr 88 = addr (a.block+88) := by
    rw [(show s0.regs.get .rdi = addr a.block from v0),← BitVec.ofNat_add] <;> rfl
  have val0 : s0.mem.readSize .q (addr (a.block+88)) = addr a.bodyOff := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readBodyOff he).fit,
      show s0.mem.read = m from mem,(readBodyOff he).value]
  let s4 := next (put s0 .r8 (addr a.bodyOff)) 4
  have st0 : step i0 s0 = s4 := by
    refine Eq.trans (movRead s0 .r8 .rdi (addr 88) 4 H0.live) ?_
    rw [ptr0,val0] <;> rfl
  have f0 : Link e m a s0 s4 0 i0 [⟨false,addr (a.block+88),8⟩] :=
    link ha (s := s0) H0 img0 rfl (by change 0 + 4 ≤ 474;decide) st0 rfl rfl rfl (by
      change [DataAccess.mk false (s0.regs.get .rdi + 0#64 + addr 88) 8] = _
      rw [BitVec.add_zero,ptr0])
  have H4 : At e s4 4 s4.mem := by
    refine ⟨H0.live,?_,rfl,?_,H0.direction,H0.fp⟩
    · change s0.rip + addr 4 = _;rw [H0.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H0.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s4 s0 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img4 : bytesLoaded (imageBytes (shape a)) e.base s4.mem := img0
  let s7 := next {put s4 .r8 (s4.regs.get .r8 + s4.regs.get .rdi) with
    flags := Flags.add .q (s4.regs.get .r8) (s4.regs.get .rdi) s4.flags} 3
  have st4 : step i4 s4 = s7 := insert s4 .rdi H4.live
  have arg7 : s7.regs.get .r8 = addr (body a) := by
    change s4.regs.get .r8 + s4.regs.get .rdi = _
    rw [(show s4.regs.get .r8 = addr a.bodyOff from rfl),(show s4.regs.get .rdi = addr a.block from v0),← BitVec.ofNat_add,Nat.add_comm a.bodyOff] <;> rfl
  have f4 : Link e m a s4 s7 4 i4 [] :=
    link ha (s := s4) H4 img4 rfl (by change 4 + 3 ≤ 474;decide) st4 rfl rfl rfl rfl
  have H7 : At e s7 7 s7.mem := by
    refine ⟨H4.live,?_,rfl,?_,H4.direction,H4.fp⟩
    · change s4.rip + addr 3 = _;rw [H4.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H4.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s7 s4 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img7 : bytesLoaded (imageBytes (shape a)) e.base s7.mem := img4
  have ptr7 : s7.regs.get .r8 + addr (payloadField a.preset) = addr (body a + payloadField a.preset) := by
    rw [(show s7.regs.get .r8 = addr (body a) from arg7),← BitVec.ofNat_add] <;> rfl
  have val7 : s7.mem.readSize .q (addr (body a + payloadField a.preset)) = addr a.payloadOff := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (readPayloadOff he).fit,
      show s7.mem.read = m from mem,(readPayloadOff he).value]
  let s14 := next (put s7 .r9 (addr a.payloadOff)) 7
  have st7 : step (i7 (shape a)) s7 = s14 := by
    refine Eq.trans (movRead s7 .r9 .r8 (addr (payloadField a.preset)) 7 H7.live) ?_
    rw [ptr7,val7] <;> rfl
  have f7 : Link e m a s7 s14 7 (i7 (shape a)) [⟨false,addr (body a + payloadField a.preset),8⟩] :=
    link ha (s := s7) H7 img7 rfl (by change 7 + 7 ≤ 474;decide) st7 rfl rfl rfl (by
      change [DataAccess.mk false (s7.regs.get .r8 + 0#64 + addr (payloadField a.preset)) 8] = _
      rw [BitVec.add_zero,ptr7])
  have H14 : At e s14 14 s14.mem := by
    refine ⟨H7.live,?_,rfl,?_,H7.direction,H7.fp⟩
    · change s7.rip + addr 7 = _;rw [H7.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H7.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s14 s7 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img14 : bytesLoaded (imageBytes (shape a)) e.base s14.mem := img7
  let s17 := next {put s14 .r8 (s14.regs.get .r8 + s14.regs.get .r9) with
    flags := Flags.add .q (s14.regs.get .r8) (s14.regs.get .r9) s14.flags} 3
  have st14 : step i14 s14 = s17 := insert s14 .r9 H14.live
  have arg17 : s17.regs.get .r8 = addr (payload a) := by
    change s14.regs.get .r8 + s14.regs.get .r9 = _
    rw [(show s14.regs.get .r8 = addr (body a) from arg7),(show s14.regs.get .r9 = addr a.payloadOff from rfl),← BitVec.ofNat_add] <;> rfl
  have f14 : Link e m a s14 s17 14 i14 [] :=
    link ha (s := s14) H14 img14 rfl (by change 14 + 3 ≤ 474;decide) st14 rfl rfl rfl rfl
  have H17 : At e s17 17 s17.mem := by
    refine ⟨H14.live,?_,rfl,?_,H14.direction,H14.fp⟩
    · change s14.rip + addr 3 = _;rw [H14.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H14.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s17 s14 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img17 : bytesLoaded (imageBytes (shape a)) e.base s17.mem := img14
  exact f0 (f4 (f7 (f14 (stageHash0 he ha s17 H17 img17 mem v0 v1 v2 v3 arg17 (post m a)))))

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Allowed e a (accesses e m a) := (bounded e m a he).access
private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e (shape a)) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  rcases allowed e m a he x hraw with rfl | ⟨d,n,fit,perm,rfl⟩ | ⟨d,n,fit,perm,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  all_goals
    rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h : j < n := List.mem_range.mp hj
    apply perm (addr d + addr j)
    unfold Fits at fit
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn


theorem short (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  refine ⟨(bounded e m a he).length,?_⟩
  unfold trace itinerary;exact List.cons_ne_nil _ _

attribute [local irreducible] result
private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (accesses e m a)) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → spec.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := h
  refine ⟨⟨f, project e f tr, ⟨tr, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have w := dataAllowed ha.1 he hacc true
  have r := dataAllowed ha.1 he hacc false
  have hh := stackExact hsp hn
  refine ⟨⟨?_,fun q hq => Or.inl (w q hq),fun q hq => Or.inl (r q hq),
    fun q hq _ _ => hs.2 q hq, fun _ _ h => h.elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := short e m a he
  exact contractAt e m a he ha _ hlen hn (execution e m a he ha)

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl
private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have eq : itinerary e₁ a = itinerary e₂ a := by
    simp only [itinerary,pathBad,pathOk,pathOverride3,pathOverride2,pathOverride1,pathOverride0,pathActivation,pathPrior0,pathPrior1,pathPrior2,pathPrior3,pathReached0,pathReached1,pathReached2,pathReached3,pathSecond3,pathSecond2,pathSecond1,pathSecond0,pathFirst3,pathFirst2,pathFirst1,pathFirst0,pathParentPresent,pathBlockPresent,pathHash3,pathHash2,pathHash1,pathHash0,pathStart,returnData,hp.1,hp.2.2.2.2.2.1]

  exact ⟨congrArg Path.log eq,congrArg Path.data eq⟩
theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.ValidateMergeBlock.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath he₁ hpub hm).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000

  let args : Args := ⟨.minimal,0x20000,0,0,0x31000,1160,104,512,0,0,zero,zero,zero,zero,zero,zero,zero,zero⟩
  let mem : Mem := ((mkCodeMem base (imageBytes .minimal)).write 0x20058 104).write 0x201f1 2
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.block)).set .rcx (addr args.config)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (intro h; exact (h rfl).elim)
      | (intro i hi;change i < 0 at hi;omega)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimal) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show lengthOf .minimal = 474 by decide]; bv_omega
      · change ¬Readable args p
        simp only [Readable,args,Within,ne_eq,not_true_eq_false,false_and,or_false]
        omega
      · intro w;exact w.elim
    · intro p h;exact h.elim

end Lantern.Proofs.X86_64.lantern_validate_merge_block

namespace Lantern.X86_64.lantern_validate_merge_block

abbrev machine := Lantern.Proofs.X86_64.lantern_validate_merge_block.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_validate_merge_block.stepBound

theorem equal : Lantern.Reference.ValidateMergeBlock.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_validate_merge_block.equal

theorem publicTrace : Lantern.Reference.ValidateMergeBlock.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_validate_merge_block.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ValidateMergeBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_validate_merge_block.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_validate_merge_block.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_validate_merge_block.controlTrace

end Lantern.X86_64.lantern_validate_merge_block
