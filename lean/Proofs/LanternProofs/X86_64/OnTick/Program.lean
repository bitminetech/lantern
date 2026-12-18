import LanternReference.OnTick
import LanternModels.X86_64.lantern_on_tickImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.OnTick

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.OnTick
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_on_tick.bytes0
  | .minimal => lantern_on_tick.bytes1

abbrev i0 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}),3⟩
abbrev i3 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 16}),4⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}),4⟩
abbrev i11 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 416}),7⟩
abbrev i18 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rcx),3⟩
abbrev i21 : Instr := ⟨.jcc .b 230,6⟩
abbrev i27 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩
abbrev i30 : Instr := ⟨.jcc .b 221,6⟩
abbrev i36 : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.imm 0),7⟩
abbrev i43 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .r8),4⟩
abbrev i47 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rcx),3⟩
abbrev i50 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
abbrev i52 : Instr := ⟨.muldiv .div .q (.reg .r10),3⟩
abbrev i55 : Instr := ⟨.mov .q (.reg .r9) (.reg .rax),3⟩
abbrev i58 : Instr := ⟨.mov .q (.reg .rax) (.reg .r8),3⟩
abbrev i61 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rcx),3⟩
abbrev i64 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
abbrev i66 : Instr := ⟨.muldiv .div .q (.reg .r10),3⟩
abbrev i69 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rax),3⟩
abbrev i72 : Instr := ⟨.jcc .ae 176,6⟩
abbrev i78 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 184}) (.imm 0),11⟩
abbrev i89 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 192}) (.imm 0),11⟩
abbrev i100 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 200}) (.imm 0),11⟩
abbrev i111 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 208}) (.imm 0),11⟩
abbrev i122 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 (BitVec.ofNat 8 (ComputeEpochAtSlot.log2SlotsPerEpoch pr))),4⟩
abbrev i126 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (ComputeEpochAtSlot.log2SlotsPerEpoch pr))),4⟩
abbrev i130 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rax),3⟩
abbrev i133 : Instr := ⟨.jcc .ae 119,2⟩
abbrev i135 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 24}),4⟩
abbrev i139 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 104}),4⟩
abbrev i143 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .rax),3⟩
abbrev i146 : Instr := ⟨.jcc .ae 42,2⟩
abbrev i148 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax),4⟩
abbrev i152 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 112}),4⟩
abbrev i156 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .rax),4⟩
abbrev i160 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 120}),4⟩
abbrev i164 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 40}) (.reg .rax),4⟩
abbrev i168 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 128}),7⟩
abbrev i175 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax),4⟩
abbrev i179 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 136}),7⟩
abbrev i186 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 56}) (.reg .rax),4⟩
abbrev i190 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 64}),4⟩
abbrev i194 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 144}),7⟩
abbrev i201 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .rax),3⟩
abbrev i204 : Instr := ⟨.jcc .ae 48,2⟩
abbrev i206 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 64}) (.reg .rax),4⟩
abbrev i210 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 152}),7⟩
abbrev i217 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 72}) (.reg .rax),4⟩
abbrev i221 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 160}),7⟩
abbrev i228 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 80}) (.reg .rax),4⟩
abbrev i232 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 168}),7⟩
abbrev i239 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 88}) (.reg .rax),4⟩
abbrev i243 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 176}),7⟩
abbrev i250 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 96}) (.reg .rax),4⟩
abbrev i254 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i256 : Instr := ⟨.ret,1⟩
abbrev i257 : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.imm 4),7⟩
abbrev i264 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i266 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x4c, 0x8b, 0x6]),
   (3,i3,[0x48, 0x8b, 0x4f, 0x10]),
   (7,i7,[0x48, 0x8b, 0x47, 0x8]),
   (11,i11,[0x4c, 0x8b, 0x97, 0xa0, 0x1, 0x0, 0x0]),
   (18,i18,[0x49, 0x39, 0xc8]),
   (21,i21,[0xf, 0x82, 0xe6, 0x0, 0x0, 0x0]),
   (27,i27,[0x48, 0x39, 0xc8]),
   (30,i30,[0xf, 0x82, 0xdd, 0x0, 0x0, 0x0]),
   (36,i36,[0x48, 0xc7, 0x2, 0x0, 0x0, 0x0, 0x0]),
   (43,i43,[0x4c, 0x89, 0x47, 0x8]),
   (47,i47,[0x48, 0x29, 0xc8]),
   (50,i50,[0x31, 0xd2]),
   (52,i52,[0x49, 0xf7, 0xf2]),
   (55,i55,[0x49, 0x89, 0xc1]),
   (58,i58,[0x4c, 0x89, 0xc0]),
   (61,i61,[0x48, 0x29, 0xc8]),
   (64,i64,[0x31, 0xd2]),
   (66,i66,[0x49, 0xf7, 0xf2]),
   (69,i69,[0x49, 0x39, 0xc1]),
   (72,i72,[0xf, 0x83, 0xb0, 0x0, 0x0, 0x0]),
   (78,i78,[0x48, 0xc7, 0x87, 0xb8, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
   (89,i89,[0x48, 0xc7, 0x87, 0xc0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
   (100,i100,[0x48, 0xc7, 0x87, 0xc8, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
   (111,i111,[0x48, 0xc7, 0x87, 0xd0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
   (122,i122 pr,[0x49, 0xc1, 0xe9, (if pr = .mainnet then 5 else 3)]),
   (126,i126 pr,[0x48, 0xc1, 0xe8, (if pr = .mainnet then 5 else 3)]),
   (130,i130,[0x49, 0x39, 0xc1]),
   (133,i133,[0x73, 0x77]),
   (135,i135,[0x48, 0x8b, 0x4f, 0x18]),
   (139,i139,[0x48, 0x8b, 0x47, 0x68]),
   (143,i143,[0x48, 0x39, 0xc1]),
   (146,i146,[0x73, 0x2a]),
   (148,i148,[0x48, 0x89, 0x47, 0x18]),
   (152,i152,[0x48, 0x8b, 0x47, 0x70]),
   (156,i156,[0x48, 0x89, 0x47, 0x20]),
   (160,i160,[0x48, 0x8b, 0x47, 0x78]),
   (164,i164,[0x48, 0x89, 0x47, 0x28]),
   (168,i168,[0x48, 0x8b, 0x87, 0x80, 0x0, 0x0, 0x0]),
   (175,i175,[0x48, 0x89, 0x47, 0x30]),
   (179,i179,[0x48, 0x8b, 0x87, 0x88, 0x0, 0x0, 0x0]),
   (186,i186,[0x48, 0x89, 0x47, 0x38]),
   (190,i190,[0x48, 0x8b, 0x4f, 0x40]),
   (194,i194,[0x48, 0x8b, 0x87, 0x90, 0x0, 0x0, 0x0]),
   (201,i201,[0x48, 0x39, 0xc1]),
   (204,i204,[0x73, 0x30]),
   (206,i206,[0x48, 0x89, 0x47, 0x40]),
   (210,i210,[0x48, 0x8b, 0x87, 0x98, 0x0, 0x0, 0x0]),
   (217,i217,[0x48, 0x89, 0x47, 0x48]),
   (221,i221,[0x48, 0x8b, 0x87, 0xa0, 0x0, 0x0, 0x0]),
   (228,i228,[0x48, 0x89, 0x47, 0x50]),
   (232,i232,[0x48, 0x8b, 0x87, 0xa8, 0x0, 0x0, 0x0]),
   (239,i239,[0x48, 0x89, 0x47, 0x58]),
   (243,i243,[0x48, 0x8b, 0x87, 0xb0, 0x0, 0x0, 0x0]),
   (250,i250,[0x48, 0x89, 0x47, 0x60]),
   (254,i254,[0x31, 0xc0]),
   (256,i256,[0xc3]),
   (257,i257,[0x48, 0xc7, 0x2, 0x4, 0x0, 0x0, 0x0]),
   (264,i264,[0x31, 0xc0]),
   (266,i266,[0xc3])]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 267 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.OnTick
