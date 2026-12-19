import LanternReference.AddBuilderToRegistry
import LanternModels.X86_64.lantern_add_builder_to_registryImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_add_builder_to_registry.bytes0
  | .minimal => lantern_add_builder_to_registry.bytes1

abbrev i0 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i4 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .r11) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr))),4⟩
abbrev i8 (pr : Preset) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2737400 else 10616)}),7⟩
abbrev i15 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi),3⟩
abbrev i18 (pr : Preset) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2737408 else 10624)}),7⟩
abbrev i25 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i28 : Instr := ⟨.jcc .e 23,2⟩
abbrev i30 : Instr := ⟨.bin .cmp .q (.mem {base := some .rax, disp := 88}) (.reg .r11),4⟩
abbrev i34 : Instr := ⟨.jcc .a 7,2⟩
abbrev i36 : Instr := ⟨.bin .cmp .q (.mem {base := some .rax, disp := 72}) (.imm 0),5⟩
abbrev i41 : Instr := ⟨.jcc .e 51,2⟩
abbrev i43 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 96),4⟩
abbrev i47 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i51 : Instr := ⟨.jmp (.rel (-28)),2⟩
abbrev i53 (pr : Preset) : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2742032 else 11544)}),7⟩
abbrev i60 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rdi),3⟩
abbrev i63 : Instr := ⟨.bin .sub .q (.reg .r11) (.reg .rax),3⟩
abbrev i66 : Instr := ⟨.bin .cmp .q (.reg .r11) (.imm 96),4⟩
abbrev i70 : Instr := ⟨.jcc .b 288,6⟩
abbrev i76 (pr : Preset) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2737408 else 10624)}),7⟩
abbrev i83 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 1),4⟩
abbrev i87 (pr : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := (if pr = .mainnet then 2737408 else 10624)}) (.reg .r10),7⟩
abbrev i94 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}),3⟩
abbrev i97 : Instr := ⟨.mov .q (.mem {base := some .rax}) (.reg .r10),3⟩
abbrev i100 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i104 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .r10),4⟩
abbrev i108 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 16}),4⟩
abbrev i112 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .r10),4⟩
abbrev i116 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 24}),4⟩
abbrev i120 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.reg .r10),4⟩
abbrev i124 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 32}),4⟩
abbrev i128 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 32}) (.reg .r10),4⟩
abbrev i132 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 40}),4⟩
abbrev i136 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 40}) (.reg .r10),4⟩
abbrev i140 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rdx}),4⟩
abbrev i144 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 48}) (.reg .r10),4⟩
abbrev i148 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 64}) (.imm 0),8⟩
abbrev i156 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx}),4⟩
abbrev i160 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 49}) (.reg .r10),4⟩
abbrev i164 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 1}),5⟩
abbrev i169 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 50}) (.reg .r10),4⟩
abbrev i173 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 2}),5⟩
abbrev i178 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 51}) (.reg .r10),4⟩
abbrev i182 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 3}),5⟩
abbrev i187 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 52}) (.reg .r10),4⟩
abbrev i191 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 4}),5⟩
abbrev i196 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 53}) (.reg .r10),4⟩
abbrev i200 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 5}),5⟩
abbrev i205 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 54}) (.reg .r10),4⟩
abbrev i209 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 6}),5⟩
abbrev i214 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 55}) (.reg .r10),4⟩
abbrev i218 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 7}),5⟩
abbrev i223 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 56}) (.reg .r10),4⟩
abbrev i227 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 8}),5⟩
abbrev i232 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 57}) (.reg .r10),4⟩
abbrev i236 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 9}),5⟩
abbrev i241 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 58}) (.reg .r10),4⟩
abbrev i245 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 10}),5⟩
abbrev i250 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 59}) (.reg .r10),4⟩
abbrev i254 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 11}),5⟩
abbrev i259 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 60}) (.reg .r10),4⟩
abbrev i263 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 12}),5⟩
abbrev i268 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 61}) (.reg .r10),4⟩
abbrev i272 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 13}),5⟩
abbrev i277 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 62}) (.reg .r10),4⟩
abbrev i281 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 14}),5⟩
abbrev i286 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 63}) (.reg .r10),4⟩
abbrev i290 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 15}),5⟩
abbrev i295 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 64}) (.reg .r10),4⟩
abbrev i299 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 16}),5⟩
abbrev i304 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 65}) (.reg .r10),4⟩
abbrev i308 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 17}),5⟩
abbrev i313 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 66}) (.reg .r10),4⟩
abbrev i317 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 18}),5⟩
abbrev i322 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 67}) (.reg .r10),4⟩
abbrev i326 : Instr := ⟨.movx .zero .d .b .r10 (.mem {base := some .rcx, disp := 19}),5⟩
abbrev i331 : Instr := ⟨.mov .b (.mem {base := some .rax, disp := 68}) (.reg .r10),4⟩
abbrev i335 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .r8}),3⟩
abbrev i338 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 72}) (.reg .r10),4⟩
abbrev i342 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .r9}),3⟩
abbrev i345 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .r10) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr))),4⟩
abbrev i349 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 80}) (.reg .r10),4⟩
abbrev i353 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 88}) (.imm 18446744073709551615),8⟩
abbrev i361 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i363 : Instr := ⟨.ret,1⟩
abbrev i364 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i369 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x4c, 0x8b, 0x5f, 0x30]),
   (4,i4 pr,[0x49, 0xc1, 0xeb, (if pr = .mainnet then 5 else 3)]),
   (8,i8 pr,[0x48, 0x8b, 0x87, (if pr = .mainnet then 248 else 120), (if pr = .mainnet then 196 else 41), (if pr = .mainnet then 41 else 0), 0x0]),
   (15,i15,[0x48, 0x1, 0xf8]),
   (18,i18 pr,[0x4c, 0x8b, 0x97, (if pr = .mainnet then 0 else 128), (if pr = .mainnet then 197 else 41), (if pr = .mainnet then 41 else 0), 0x0]),
   (25,i25,[0x4d, 0x85, 0xd2]),
   (28,i28,[0x74, 0x17]),
   (30,i30,[0x4c, 0x39, 0x58, 0x58]),
   (34,i34,[0x77, 0x7]),
   (36,i36,[0x48, 0x83, 0x78, 0x48, 0x0]),
   (41,i41,[0x74, 0x33]),
   (43,i43,[0x48, 0x83, 0xc0, 0x60]),
   (47,i47,[0x49, 0x83, 0xea, 0x1]),
   (51,i51,[0xeb, 0xe4]),
   (53,i53 pr,[0x4c, 0x8b, 0x9f, (if pr = .mainnet then 16 else 24), (if pr = .mainnet then 215 else 45), (if pr = .mainnet then 41 else 0), 0x0]),
   (60,i60,[0x49, 0x1, 0xfb]),
   (63,i63,[0x49, 0x29, 0xc3]),
   (66,i66,[0x49, 0x83, 0xfb, 0x60]),
   (70,i70,[0xf, 0x82, 0x20, 0x1, 0x0, 0x0]),
   (76,i76 pr,[0x4c, 0x8b, 0x97, (if pr = .mainnet then 0 else 128), (if pr = .mainnet then 197 else 41), (if pr = .mainnet then 41 else 0), 0x0]),
   (83,i83,[0x49, 0x83, 0xc2, 0x1]),
   (87,i87 pr,[0x4c, 0x89, 0x97, (if pr = .mainnet then 0 else 128), (if pr = .mainnet then 197 else 41), (if pr = .mainnet then 41 else 0), 0x0]),
   (94,i94,[0x4c, 0x8b, 0x16]),
   (97,i97,[0x4c, 0x89, 0x10]),
   (100,i100,[0x4c, 0x8b, 0x56, 0x8]),
   (104,i104,[0x4c, 0x89, 0x50, 0x8]),
   (108,i108,[0x4c, 0x8b, 0x56, 0x10]),
   (112,i112,[0x4c, 0x89, 0x50, 0x10]),
   (116,i116,[0x4c, 0x8b, 0x56, 0x18]),
   (120,i120,[0x4c, 0x89, 0x50, 0x18]),
   (124,i124,[0x4c, 0x8b, 0x56, 0x20]),
   (128,i128,[0x4c, 0x89, 0x50, 0x20]),
   (132,i132,[0x4c, 0x8b, 0x56, 0x28]),
   (136,i136,[0x4c, 0x89, 0x50, 0x28]),
   (140,i140,[0x44, 0xf, 0xb6, 0x12]),
   (144,i144,[0x4c, 0x89, 0x50, 0x30]),
   (148,i148,[0x48, 0xc7, 0x40, 0x40, 0x0, 0x0, 0x0, 0x0]),
   (156,i156,[0x44, 0xf, 0xb6, 0x11]),
   (160,i160,[0x44, 0x88, 0x50, 0x31]),
   (164,i164,[0x44, 0xf, 0xb6, 0x51, 0x1]),
   (169,i169,[0x44, 0x88, 0x50, 0x32]),
   (173,i173,[0x44, 0xf, 0xb6, 0x51, 0x2]),
   (178,i178,[0x44, 0x88, 0x50, 0x33]),
   (182,i182,[0x44, 0xf, 0xb6, 0x51, 0x3]),
   (187,i187,[0x44, 0x88, 0x50, 0x34]),
   (191,i191,[0x44, 0xf, 0xb6, 0x51, 0x4]),
   (196,i196,[0x44, 0x88, 0x50, 0x35]),
   (200,i200,[0x44, 0xf, 0xb6, 0x51, 0x5]),
   (205,i205,[0x44, 0x88, 0x50, 0x36]),
   (209,i209,[0x44, 0xf, 0xb6, 0x51, 0x6]),
   (214,i214,[0x44, 0x88, 0x50, 0x37]),
   (218,i218,[0x44, 0xf, 0xb6, 0x51, 0x7]),
   (223,i223,[0x44, 0x88, 0x50, 0x38]),
   (227,i227,[0x44, 0xf, 0xb6, 0x51, 0x8]),
   (232,i232,[0x44, 0x88, 0x50, 0x39]),
   (236,i236,[0x44, 0xf, 0xb6, 0x51, 0x9]),
   (241,i241,[0x44, 0x88, 0x50, 0x3a]),
   (245,i245,[0x44, 0xf, 0xb6, 0x51, 0xa]),
   (250,i250,[0x44, 0x88, 0x50, 0x3b]),
   (254,i254,[0x44, 0xf, 0xb6, 0x51, 0xb]),
   (259,i259,[0x44, 0x88, 0x50, 0x3c]),
   (263,i263,[0x44, 0xf, 0xb6, 0x51, 0xc]),
   (268,i268,[0x44, 0x88, 0x50, 0x3d]),
   (272,i272,[0x44, 0xf, 0xb6, 0x51, 0xd]),
   (277,i277,[0x44, 0x88, 0x50, 0x3e]),
   (281,i281,[0x44, 0xf, 0xb6, 0x51, 0xe]),
   (286,i286,[0x44, 0x88, 0x50, 0x3f]),
   (290,i290,[0x44, 0xf, 0xb6, 0x51, 0xf]),
   (295,i295,[0x44, 0x88, 0x50, 0x40]),
   (299,i299,[0x44, 0xf, 0xb6, 0x51, 0x10]),
   (304,i304,[0x44, 0x88, 0x50, 0x41]),
   (308,i308,[0x44, 0xf, 0xb6, 0x51, 0x11]),
   (313,i313,[0x44, 0x88, 0x50, 0x42]),
   (317,i317,[0x44, 0xf, 0xb6, 0x51, 0x12]),
   (322,i322,[0x44, 0x88, 0x50, 0x43]),
   (326,i326,[0x44, 0xf, 0xb6, 0x51, 0x13]),
   (331,i331,[0x44, 0x88, 0x50, 0x44]),
   (335,i335,[0x4d, 0x8b, 0x10]),
   (338,i338,[0x4c, 0x89, 0x50, 0x48]),
   (342,i342,[0x4d, 0x8b, 0x11]),
   (345,i345 pr,[0x49, 0xc1, 0xea, (if pr = .mainnet then 5 else 3)]),
   (349,i349,[0x4c, 0x89, 0x50, 0x50]),
   (353,i353,[0x48, 0xc7, 0x40, 0x58, 0xff, 0xff, 0xff, 0xff]),
   (361,i361,[0x31, 0xc0]),
   (363,i363,[0xc3]),
   (364,i364,[0xb8, 0x1, 0x0, 0x0, 0x0]),
   (369,i369,[0xc3])]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 370 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.AddBuilderToRegistry
