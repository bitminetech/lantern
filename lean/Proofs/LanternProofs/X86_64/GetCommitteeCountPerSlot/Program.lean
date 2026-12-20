import LanternProofs.X86_64.lantern_get_seed.Linked
import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternModels.X86_64.lantern_get_committee_count_per_slotImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


theorem reloc0 : lantern_get_committee_count_per_slot.relocations0 = [
  ⟨0x6a, "lantern_get_seed", "rel32"⟩,
  ⟨0x83, "lantern_committee_key", "rel32"⟩,
  ⟨0x13c, "lantern_committee_find", "rel32"⟩
] := by decide

theorem reloc1 : lantern_get_committee_count_per_slot.relocations1 = [
  ⟨0x6a, "lantern_get_seed", "rel32"⟩,
  ⟨0x83, "lantern_committee_key", "rel32"⟩,
  ⟨0x13c, "lantern_committee_find", "rel32"⟩
] := by decide

structure Calls where
  seed : BitVec 64
  key : BitVec 64
  find : BitVec 64

def length (pr : Preset) : Nat := (if pr = .mainnet then 518 else 515)

def seedSite (_pr : Preset) : Nat := 105
def keySite (_pr : Preset) : Nat := 130
def findSite (_pr : Preset) : Nat := 315


def rawImage : Preset → ByteArray
  | .mainnet => lantern_get_committee_count_per_slot.bytes0
  | .minimal => lantern_get_committee_count_per_slot.bytes1

def linkedBytes (pr : Preset) (c : Calls) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := length pr) fun j =>
    if 106 ≤ j.val ∧ j.val < 110 then UInt8.ofNat (c.seed.toNat >>> (8 * (j.val - 106)))
    else if 131 ≤ j.val ∧ j.val < 135 then UInt8.ofNat (c.key.toNat >>> (8 * (j.val - 131)))
    else if 316 ≤ j.val ∧ j.val < 320 then UInt8.ofNat (c.find.toNat >>> (8 * (j.val - 316)))
    else (rawImage pr)[j.val]!)

theorem bodySize (pr : Preset) (c : Calls) :
    (linkedBytes pr c).size = length pr := Array.size_ofFn

abbrev i0 : Instr := ⟨.push .q (.reg .rbx),1⟩
abbrev i1 : Instr := ⟨.push .q (.reg .rbp),1⟩
abbrev i2 : Instr := ⟨.push .q (.reg .r12),2⟩
abbrev i4 : Instr := ⟨.push .q (.reg .r13),2⟩
abbrev i6 : Instr := ⟨.push .q (.reg .r14),2⟩
abbrev i8 : Instr := ⟨.push .q (.reg .r15),2⟩
abbrev i10 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 280),7⟩
abbrev i17 : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi),3⟩
abbrev i20 : Instr := ⟨.mov .q (.reg .rbp) (.reg .rsi),3⟩
abbrev i23 : Instr := ⟨.mov .q (.reg .r15) (.reg .rdx),3⟩
abbrev i26 : Instr := ⟨.mov .q (.reg .r12) (.reg .rcx),3⟩
abbrev i29 : Instr := ⟨.mov .q (.reg .r13) (.reg .r8),3⟩
abbrev i32 (pr : Preset) : Instr := (if pr = .mainnet then ⟨.mov .q (.reg .r10) (.mem {base := some .rbx, disp := 524592}),7⟩ else ⟨.mov .q (.reg .r10) (.mem {base := some .rbx, disp := 4400}),7⟩)
abbrev i39 : Instr := ⟨.lea .q .r10 {index := some .r10, scale := .s8, disp := 24},8⟩
abbrev i47 : Instr := ⟨.imulr .q .r10 (.reg .r10) (some 1),4⟩
abbrev i51 : Instr := ⟨.mov .q (.reg .r11) (.imm 1048576),7⟩
abbrev i58 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .r11),3⟩
abbrev i61 : Instr := ⟨.bin .cmp .q (.mem {base := some .r12}) (.reg .r10),4⟩
abbrev i65 (pr : Preset) : Instr := (if pr = .mainnet then ⟨.jcc .b (424),6⟩ else ⟨.jcc .b (421),6⟩)
abbrev i71 : Instr := ⟨.bin .test .q (.reg .r15) (.reg .r15),3⟩
abbrev i74 : Instr := ⟨.jcc .e (291),6⟩
abbrev i80 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rbx),3⟩
abbrev i83 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rbp),3⟩
abbrev i86 : Instr := ⟨.lea .q .rdx {base := some .rsp, disp := 32},5⟩
abbrev i91 : Instr := ⟨.mov .d (.mem {base := some .rdx, disp := 32}) (.imm 1),7⟩
abbrev i98 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rdx),3⟩
abbrev i101 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 32),4⟩
abbrev i105 (c : Calls) : Instr := ⟨.call (.rel c.seed),5⟩
abbrev i110 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i113 : Instr := ⟨.jcc .ne (252),6⟩
abbrev i119 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rbx),3⟩
abbrev i122 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rbp),3⟩
abbrev i125 : Instr := ⟨.lea .q .rdx {base := some .rsp, disp := 32},5⟩
abbrev i130 (c : Calls) : Instr := ⟨.call (.rel c.key),5⟩
abbrev i135 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i138 : Instr := ⟨.jcc .ne (227),6⟩
abbrev i144 : Instr := ⟨.mov .q (.reg .rdi) (.reg .r15),3⟩
abbrev i147 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp}),4⟩
abbrev i151 : Instr := ⟨.lea .q .rdx {base := some .rsp, disp := 32},5⟩
abbrev i156 : Instr := ⟨.lea .q .rcx {base := some .rsp, disp := 128},8⟩
abbrev i164 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.imm 1),7⟩
abbrev i171 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 8}) (.reg .rsi),4⟩
abbrev i175 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 16}) (.imm 4),8⟩
abbrev i183 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}),3⟩
abbrev i186 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 24}) (.reg .rax),4⟩
abbrev i190 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 8}),4⟩
abbrev i194 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 32}) (.reg .rax),4⟩
abbrev i198 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 16}),4⟩
abbrev i202 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 40}) (.reg .rax),4⟩
abbrev i206 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 24}),4⟩
abbrev i210 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 48}) (.reg .rax),4⟩
abbrev i214 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 32}),4⟩
abbrev i218 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 56}) (.reg .rax),4⟩
abbrev i222 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 40}),4⟩
abbrev i226 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 64}) (.reg .rax),4⟩
abbrev i230 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 48}),4⟩
abbrev i234 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 72}) (.reg .rax),4⟩
abbrev i238 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 56}),4⟩
abbrev i242 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 80}) (.reg .rax),4⟩
abbrev i246 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 64}),4⟩
abbrev i250 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 88}) (.reg .rax),4⟩
abbrev i254 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 72}),4⟩
abbrev i258 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 96}) (.reg .rax),4⟩
abbrev i262 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 80}),4⟩
abbrev i266 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 104}) (.reg .rax),4⟩
abbrev i270 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 88}),4⟩
abbrev i274 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 112}) (.reg .rax),4⟩
abbrev i278 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}),4⟩
abbrev i282 : Instr := ⟨.lea .q .rax {index := some .rax, scale := .s8, disp := 152},8⟩
abbrev i290 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 120}) (.reg .rax),4⟩
abbrev i294 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 24),4⟩
abbrev i298 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 136}) (.reg .rdi),7⟩
abbrev i305 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rcx),3⟩
abbrev i308 : Instr := ⟨.lea .q .rdx {base := some .rcx, disp := 128},7⟩
abbrev i315 (c : Calls) : Instr := ⟨.call (.rel c.find),5⟩
abbrev i320 : Instr := ⟨.lea .q .rcx {base := some .rsp, disp := 128},8⟩
abbrev i328 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 128}),7⟩
abbrev i335 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx),3⟩
abbrev i338 : Instr := ⟨.imulr .q .rax (.mem {base := some .rcx, disp := 120}) none,5⟩
abbrev i343 : Instr := ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx, disp := 136}),7⟩
abbrev i350 : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx),2⟩
abbrev i352 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.imm 18446744073709551615),4⟩
abbrev i356 : Instr := ⟨.cmov .e .q .rax (.reg .rcx),4⟩
abbrev i360 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i363 : Instr := ⟨.jcc .e (6),2⟩
abbrev i365 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rax, disp := 16}),4⟩
abbrev i369 (pr : Preset) : Instr := (if pr = .mainnet then ⟨.jmp (.rel (72)),2⟩ else ⟨.jmp (.rel (69)),2⟩)
abbrev i371 (pr : Preset) : Instr := (if pr = .mainnet then ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 524592}),7⟩ else ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 4400}),7⟩)
abbrev i378 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i383 (pr : Preset) : Instr := (if pr = .mainnet then ⟨.bin .cmp .q (.reg .rcx) (.imm 8192),7⟩ else ⟨.bin .cmp .q (.reg .rcx) (.imm 64),4⟩)
abbrev i390 : Instr := ⟨.jcc .b (79),2⟩
abbrev i392 (pr : Preset) : Instr := (if pr = .mainnet then ⟨.mov .q (.reg .r9) (.mem {base := some .rbx, disp := 524584}),7⟩ else ⟨.mov .q (.reg .r9) (.mem {base := some .rbx, disp := 4392}),7⟩)
abbrev i399 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rbx),3⟩
abbrev i402 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rbp}),4⟩
abbrev i406 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i408 : Instr := ⟨.bin .cmp .q (.mem {base := some .r9, disp := 104}) (.reg .r8),4⟩
abbrev i412 : Instr := ⟨.jcc .a (17),2⟩
abbrev i414 : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .r9, disp := 112}),4⟩
abbrev i418 : Instr := ⟨.jcc .ae (11),2⟩
abbrev i420 : Instr := ⟨.un .inc .q (.reg .rax),3⟩
abbrev i423 (pr : Preset) : Instr := (if pr = .mainnet then ⟨.bin .cmp .q (.reg .rax) (.imm 262144),6⟩ else ⟨.bin .cmp .q (.reg .rax) (.imm 128),6⟩)
abbrev i429 : Instr := ⟨.jcc .ae (12),2⟩
abbrev i431 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 128),7⟩
abbrev i438 : Instr := ⟨.un .dec .q (.reg .rcx),3⟩
abbrev i441 : Instr := ⟨.jcc .ne (-35),2⟩
abbrev i443 (pr : Preset) : Instr := (if pr = .mainnet then ⟨.shift .shr .q (.reg .rax) (.imm8 12),4⟩ else ⟨.shift .shr .q (.reg .rax) (.imm8 5),4⟩)
abbrev i447 (pr : Preset) : Instr := (if pr = .mainnet then ⟨.mov .d (.reg .rcx) (.imm 64),5⟩ else ⟨.mov .d (.reg .rcx) (.imm 4),5⟩)
abbrev i452 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩
abbrev i455 : Instr := ⟨.cmov .ae .q .rax (.reg .rcx),4⟩
abbrev i459 : Instr := ⟨.mov .d (.reg .rcx) (.imm 1),5⟩
abbrev i464 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i467 : Instr := ⟨.cmov .e .q .rax (.reg .rcx),4⟩
abbrev i471 : Instr := ⟨.mov .q (.mem {base := some .r13}) (.reg .rax),4⟩
abbrev i475 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i477 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 280),7⟩
abbrev i484 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i486 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i488 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i490 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i492 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i493 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i494 : Instr := ⟨.ret,1⟩
abbrev i495 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i500 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 280),7⟩
abbrev i507 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i509 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i511 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i513 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i515 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i516 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i517 : Instr := ⟨.ret,1⟩

def program (pr : Preset) (c : Calls) : List (Nat × Instr × List UInt8) :=
  [(0,i0,([0x53] : List UInt8)),
   (1,i1,([0x55] : List UInt8)),
   (2,i2,([0x41, 0x54] : List UInt8)),
   (4,i4,([0x41, 0x55] : List UInt8)),
   (6,i6,([0x41, 0x56] : List UInt8)),
   (8,i8,([0x41, 0x57] : List UInt8)),
   (10,i10,([0x48, 0x81, 0xec, 0x18, 0x1, 0x0, 0x0] : List UInt8)),
   (17,i17,([0x48, 0x89, 0xfb] : List UInt8)),
   (20,i20,([0x48, 0x89, 0xf5] : List UInt8)),
   (23,i23,([0x49, 0x89, 0xd7] : List UInt8)),
   (26,i26,([0x49, 0x89, 0xcc] : List UInt8)),
   (29,i29,([0x4d, 0x89, 0xc5] : List UInt8)),
   (32,i32 pr,((if pr = .mainnet then [0x4c, 0x8b, 0x93, 0x30, 0x1, 0x8, 0x0] else [0x4c, 0x8b, 0x93, 0x30, 0x11, 0x0, 0x0]) : List UInt8)),
   (39,i39,([0x4e, 0x8d, 0x14, 0xd5, 0x18, 0x0, 0x0, 0x0] : List UInt8)),
   (47,i47,([0x4d, 0x6b, 0xd2, 0x1] : List UInt8)),
   (51,i51,([0x49, 0xc7, 0xc3, 0x0, 0x0, 0x10, 0x0] : List UInt8)),
   (58,i58,([0x4d, 0x1, 0xda] : List UInt8)),
   (61,i61,([0x4d, 0x39, 0x14, 0x24] : List UInt8)),
   (65,i65 pr,((if pr = .mainnet then [0xf, 0x82, 0xa8, 0x1, 0x0, 0x0] else [0xf, 0x82, 0xa5, 0x1, 0x0, 0x0]) : List UInt8)),
   (71,i71,([0x4d, 0x85, 0xff] : List UInt8)),
   (74,i74,([0xf, 0x84, 0x23, 0x1, 0x0, 0x0] : List UInt8)),
   (80,i80,([0x48, 0x89, 0xdf] : List UInt8)),
   (83,i83,([0x48, 0x89, 0xee] : List UInt8)),
   (86,i86,([0x48, 0x8d, 0x54, 0x24, 0x20] : List UInt8)),
   (91,i91,([0xc7, 0x42, 0x20, 0x1, 0x0, 0x0, 0x0] : List UInt8)),
   (98,i98,([0x48, 0x89, 0xd1] : List UInt8)),
   (101,i101,([0x48, 0x83, 0xc2, 0x20] : List UInt8)),
   (105,i105 c,([0xe8, 0x0, 0x0, 0x0, 0x0] : List UInt8)),
   (110,i110,([0x48, 0x85, 0xc0] : List UInt8)),
   (113,i113,([0xf, 0x85, 0xfc, 0x0, 0x0, 0x0] : List UInt8)),
   (119,i119,([0x48, 0x89, 0xdf] : List UInt8)),
   (122,i122,([0x48, 0x89, 0xee] : List UInt8)),
   (125,i125,([0x48, 0x8d, 0x54, 0x24, 0x20] : List UInt8)),
   (130,i130 c,([0xe8, 0x0, 0x0, 0x0, 0x0] : List UInt8)),
   (135,i135,([0x48, 0x85, 0xc0] : List UInt8)),
   (138,i138,([0xf, 0x85, 0xe3, 0x0, 0x0, 0x0] : List UInt8)),
   (144,i144,([0x4c, 0x89, 0xff] : List UInt8)),
   (147,i147,([0x48, 0x8b, 0x75, 0x0] : List UInt8)),
   (151,i151,([0x48, 0x8d, 0x54, 0x24, 0x20] : List UInt8)),
   (156,i156,([0x48, 0x8d, 0x8c, 0x24, 0x80, 0x0, 0x0, 0x0] : List UInt8)),
   (164,i164,([0x48, 0xc7, 0x1, 0x1, 0x0, 0x0, 0x0] : List UInt8)),
   (171,i171,([0x48, 0x89, 0x71, 0x8] : List UInt8)),
   (175,i175,([0x48, 0xc7, 0x41, 0x10, 0x4, 0x0, 0x0, 0x0] : List UInt8)),
   (183,i183,([0x48, 0x8b, 0x2] : List UInt8)),
   (186,i186,([0x48, 0x89, 0x41, 0x18] : List UInt8)),
   (190,i190,([0x48, 0x8b, 0x42, 0x8] : List UInt8)),
   (194,i194,([0x48, 0x89, 0x41, 0x20] : List UInt8)),
   (198,i198,([0x48, 0x8b, 0x42, 0x10] : List UInt8)),
   (202,i202,([0x48, 0x89, 0x41, 0x28] : List UInt8)),
   (206,i206,([0x48, 0x8b, 0x42, 0x18] : List UInt8)),
   (210,i210,([0x48, 0x89, 0x41, 0x30] : List UInt8)),
   (214,i214,([0x48, 0x8b, 0x42, 0x20] : List UInt8)),
   (218,i218,([0x48, 0x89, 0x41, 0x38] : List UInt8)),
   (222,i222,([0x48, 0x8b, 0x42, 0x28] : List UInt8)),
   (226,i226,([0x48, 0x89, 0x41, 0x40] : List UInt8)),
   (230,i230,([0x48, 0x8b, 0x42, 0x30] : List UInt8)),
   (234,i234,([0x48, 0x89, 0x41, 0x48] : List UInt8)),
   (238,i238,([0x48, 0x8b, 0x42, 0x38] : List UInt8)),
   (242,i242,([0x48, 0x89, 0x41, 0x50] : List UInt8)),
   (246,i246,([0x48, 0x8b, 0x42, 0x40] : List UInt8)),
   (250,i250,([0x48, 0x89, 0x41, 0x58] : List UInt8)),
   (254,i254,([0x48, 0x8b, 0x42, 0x48] : List UInt8)),
   (258,i258,([0x48, 0x89, 0x41, 0x60] : List UInt8)),
   (262,i262,([0x48, 0x8b, 0x42, 0x50] : List UInt8)),
   (266,i266,([0x48, 0x89, 0x41, 0x68] : List UInt8)),
   (270,i270,([0x48, 0x8b, 0x42, 0x58] : List UInt8)),
   (274,i274,([0x48, 0x89, 0x41, 0x70] : List UInt8)),
   (278,i278,([0x48, 0x8b, 0x47, 0x8] : List UInt8)),
   (282,i282,([0x48, 0x8d, 0x4, 0xc5, 0x98, 0x0, 0x0, 0x0] : List UInt8)),
   (290,i290,([0x48, 0x89, 0x41, 0x78] : List UInt8)),
   (294,i294,([0x48, 0x83, 0xc7, 0x18] : List UInt8)),
   (298,i298,([0x48, 0x89, 0xb9, 0x88, 0x0, 0x0, 0x0] : List UInt8)),
   (305,i305,([0x48, 0x89, 0xce] : List UInt8)),
   (308,i308,([0x48, 0x8d, 0x91, 0x80, 0x0, 0x0, 0x0] : List UInt8)),
   (315,i315 c,([0xe8, 0x0, 0x0, 0x0, 0x0] : List UInt8)),
   (320,i320,([0x48, 0x8d, 0x8c, 0x24, 0x80, 0x0, 0x0, 0x0] : List UInt8)),
   (328,i328,([0x48, 0x8b, 0x91, 0x80, 0x0, 0x0, 0x0] : List UInt8)),
   (335,i335,([0x48, 0x89, 0xd0] : List UInt8)),
   (338,i338,([0x48, 0xf, 0xaf, 0x41, 0x78] : List UInt8)),
   (343,i343,([0x48, 0x3, 0x81, 0x88, 0x0, 0x0, 0x0] : List UInt8)),
   (350,i350,([0x31, 0xc9] : List UInt8)),
   (352,i352,([0x48, 0x83, 0xfa, 0xff] : List UInt8)),
   (356,i356,([0x48, 0xf, 0x44, 0xc1] : List UInt8)),
   (360,i360,([0x48, 0x85, 0xc0] : List UInt8)),
   (363,i363,([0x74, 0x6] : List UInt8)),
   (365,i365,([0x48, 0x8b, 0x40, 0x10] : List UInt8)),
   (369,i369 pr,((if pr = .mainnet then [0xeb, 0x48] else [0xeb, 0x45]) : List UInt8)),
   (371,i371 pr,((if pr = .mainnet then [0x48, 0x8b, 0x8b, 0x30, 0x1, 0x8, 0x0] else [0x48, 0x8b, 0x8b, 0x30, 0x11, 0x0, 0x0]) : List UInt8)),
   (378,i378,([0xb8, 0x1, 0x0, 0x0, 0x0] : List UInt8)),
   (383,i383 pr,((if pr = .mainnet then [0x48, 0x81, 0xf9, 0x0, 0x20, 0x0, 0x0] else [0x48, 0x83, 0xf9, 0x40]) : List UInt8)),
   ((if pr = .mainnet then 390 else 387),i390,([0x72, 0x4f] : List UInt8)),
   ((if pr = .mainnet then 392 else 389),i392 pr,((if pr = .mainnet then [0x4c, 0x8b, 0x8b, 0x28, 0x1, 0x8, 0x0] else [0x4c, 0x8b, 0x8b, 0x28, 0x11, 0x0, 0x0]) : List UInt8)),
   ((if pr = .mainnet then 399 else 396),i399,([0x49, 0x1, 0xd9] : List UInt8)),
   ((if pr = .mainnet then 402 else 399),i402,([0x4c, 0x8b, 0x45, 0x0] : List UInt8)),
   ((if pr = .mainnet then 406 else 403),i406,([0x31, 0xc0] : List UInt8)),
   ((if pr = .mainnet then 408 else 405),i408,([0x4d, 0x39, 0x41, 0x68] : List UInt8)),
   ((if pr = .mainnet then 412 else 409),i412,([0x77, 0x11] : List UInt8)),
   ((if pr = .mainnet then 414 else 411),i414,([0x4d, 0x3b, 0x41, 0x70] : List UInt8)),
   ((if pr = .mainnet then 418 else 415),i418,([0x73, 0xb] : List UInt8)),
   ((if pr = .mainnet then 420 else 417),i420,([0x48, 0xff, 0xc0] : List UInt8)),
   ((if pr = .mainnet then 423 else 420),i423 pr,((if pr = .mainnet then [0x48, 0x3d, 0x0, 0x0, 0x4, 0x0] else [0x48, 0x3d, 0x80, 0x0, 0x0, 0x0]) : List UInt8)),
   ((if pr = .mainnet then 429 else 426),i429,([0x73, 0xc] : List UInt8)),
   ((if pr = .mainnet then 431 else 428),i431,([0x49, 0x81, 0xc1, 0x80, 0x0, 0x0, 0x0] : List UInt8)),
   ((if pr = .mainnet then 438 else 435),i438,([0x48, 0xff, 0xc9] : List UInt8)),
   ((if pr = .mainnet then 441 else 438),i441,([0x75, 0xdd] : List UInt8)),
   ((if pr = .mainnet then 443 else 440),i443 pr,((if pr = .mainnet then [0x48, 0xc1, 0xe8, 0xc] else [0x48, 0xc1, 0xe8, 0x5]) : List UInt8)),
   ((if pr = .mainnet then 447 else 444),i447 pr,((if pr = .mainnet then [0xb9, 0x40, 0x0, 0x0, 0x0] else [0xb9, 0x4, 0x0, 0x0, 0x0]) : List UInt8)),
   ((if pr = .mainnet then 452 else 449),i452,([0x48, 0x39, 0xc8] : List UInt8)),
   ((if pr = .mainnet then 455 else 452),i455,([0x48, 0xf, 0x43, 0xc1] : List UInt8)),
   ((if pr = .mainnet then 459 else 456),i459,([0xb9, 0x1, 0x0, 0x0, 0x0] : List UInt8)),
   ((if pr = .mainnet then 464 else 461),i464,([0x48, 0x85, 0xc0] : List UInt8)),
   ((if pr = .mainnet then 467 else 464),i467,([0x48, 0xf, 0x44, 0xc1] : List UInt8)),
   ((if pr = .mainnet then 471 else 468),i471,([0x49, 0x89, 0x45, 0x0] : List UInt8)),
   ((if pr = .mainnet then 475 else 472),i475,([0x31, 0xc0] : List UInt8)),
   ((if pr = .mainnet then 477 else 474),i477,([0x48, 0x81, 0xc4, 0x18, 0x1, 0x0, 0x0] : List UInt8)),
   ((if pr = .mainnet then 484 else 481),i484,([0x41, 0x5f] : List UInt8)),
   ((if pr = .mainnet then 486 else 483),i486,([0x41, 0x5e] : List UInt8)),
   ((if pr = .mainnet then 488 else 485),i488,([0x41, 0x5d] : List UInt8)),
   ((if pr = .mainnet then 490 else 487),i490,([0x41, 0x5c] : List UInt8)),
   ((if pr = .mainnet then 492 else 489),i492,([0x5d] : List UInt8)),
   ((if pr = .mainnet then 493 else 490),i493,([0x5b] : List UInt8)),
   ((if pr = .mainnet then 494 else 491),i494,([0xc3] : List UInt8)),
   ((if pr = .mainnet then 495 else 492),i495,([0xb8, 0x1, 0x0, 0x0, 0x0] : List UInt8)),
   ((if pr = .mainnet then 500 else 497),i500,([0x48, 0x81, 0xc4, 0x18, 0x1, 0x0, 0x0] : List UInt8)),
   ((if pr = .mainnet then 507 else 504),i507,([0x41, 0x5f] : List UInt8)),
   ((if pr = .mainnet then 509 else 506),i509,([0x41, 0x5e] : List UInt8)),
   ((if pr = .mainnet then 511 else 508),i511,([0x41, 0x5d] : List UInt8)),
   ((if pr = .mainnet then 513 else 510),i513,([0x41, 0x5c] : List UInt8)),
   ((if pr = .mainnet then 515 else 512),i515,([0x5d] : List UInt8)),
   ((if pr = .mainnet then 516 else 513),i516,([0x5b] : List UInt8)),
   ((if pr = .mainnet then 517 else 514),i517,([0xc3] : List UInt8))]

theorem encodingMatches (pr : Preset) :
    (program pr ⟨0,0,0⟩).flatMap (·.2.2) = (rawImage pr).data.toList := by
  cases pr <;> decide

def instrAt (pr : Preset) (c : Calls) (offset : Nat) : Option Instr :=
  ((program pr c).find? (·.1 == offset)).map (·.2.1)

def rel (site dest : Val) := dest - (site+5)
theorem reaches (site dest : Val) : site+5+rel site dest = dest := by
  unfold rel
  bv_omega

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
