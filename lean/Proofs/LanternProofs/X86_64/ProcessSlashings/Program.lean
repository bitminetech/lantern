import LanternReference.GetIndexForNewBuilder
import LanternReference.ProcessSlashings
import LanternModels.X86_64.lantern_process_slashingsImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Mode → ByteArray
  | .phase0 => lantern_process_slashings.bytes0
  | .altair => lantern_process_slashings.bytes1
  | .bellatrix => lantern_process_slashings.bytes2
  | .electra => lantern_process_slashings.bytes3
  | .smallAltair => lantern_process_slashings.bytes4
  | .smallBellatrix => lantern_process_slashings.bytes5
  | .smallElectra => lantern_process_slashings.bytes6

abbrev i0 (pr : Mode) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := (match pr with | .phase0 => 524592 | .altair => 524592 | .bellatrix => 524592 | .electra => 524592 | .smallAltair => 4400 | .smallBellatrix => 4400 | .smallElectra => 4400)}),7⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .rax) (.reg .r8),3⟩
abbrev i10 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 3),4⟩
abbrev i14 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 32),4⟩
abbrev i18 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}),3⟩
abbrev i21 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .rax),3⟩
abbrev i24 : Instr := ⟨.jcc .b (413),6⟩
abbrev i30 (pr : Mode) : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := (match pr with | .phase0 => 524584 | .altair => 524584 | .bellatrix => 524584 | .electra => 524584 | .smallAltair => 4392 | .smallBellatrix => 4392 | .smallElectra => 4392)}),7⟩
abbrev i37 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i40 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i44 (pr : Mode) : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr.preset))),4⟩
abbrev i48 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11),3⟩
abbrev i51 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩
abbrev i54 : Instr := ⟨.jcc .e (44),2⟩
abbrev i56 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 104}),4⟩
abbrev i60 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i63 : Instr := ⟨.jcc .b (22),2⟩
abbrev i65 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 112}),4⟩
abbrev i69 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i72 : Instr := ⟨.jcc .ae (13),2⟩
abbrev i74 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 80}),4⟩
abbrev i78 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rax),3⟩
abbrev i81 : Instr := ⟨.jcc .b (345),6⟩
abbrev i87 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 128),7⟩
abbrev i94 : Instr := ⟨.bin .sub .q (.reg .r8) (.imm 1),4⟩
abbrev i98 : Instr := ⟨.jmp (.rel (-49)),2⟩
abbrev i100 : Instr := ⟨.mov .d (.reg .rax) (.imm 1000000000),5⟩
abbrev i105 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .rax),3⟩
abbrev i108 : Instr := ⟨.jcc .ae (3),2⟩
abbrev i110 : Instr := ⟨.mov .q (.reg .r11) (.reg .rax),3⟩
abbrev i113 (pr : Mode) : Instr := ⟨.mov .d (.reg .rsi) (.imm (match pr with | .phase0 => 2621768 | .altair => 2621768 | .bellatrix => 2621768 | .electra => 2621768 | .smallAltair => 6472 | .smallBellatrix => 6472 | .smallElectra => 6472)),5⟩
abbrev i118 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i121 (pr : Mode) : Instr := ⟨.mov .d (.reg .r8) (.imm (match pr with | .phase0 => 8192 | .altair => 8192 | .bellatrix => 8192 | .electra => 8192 | .smallAltair => 64 | .smallBellatrix => 64 | .smallElectra => 64)),6⟩
abbrev i127 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i129 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi}),3⟩
abbrev i132 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r9),3⟩
abbrev i135 : Instr := ⟨.jcc .b (291),6⟩
abbrev i141 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i145 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r9),3⟩
abbrev i148 : Instr := ⟨.jcc .b (278),6⟩
abbrev i154 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 16}),4⟩
abbrev i158 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r9),3⟩
abbrev i161 : Instr := ⟨.jcc .b (265),6⟩
abbrev i167 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 24}),4⟩
abbrev i171 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r9),3⟩
abbrev i174 : Instr := ⟨.jcc .b (252),6⟩
abbrev i180 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 32),4⟩
abbrev i184 : Instr := ⟨.bin .sub .q (.reg .r8) (.imm 4),4⟩
abbrev i188 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩
abbrev i191 : Instr := ⟨.jcc .ne (-64),2⟩
abbrev i193 (pr : Mode) : Instr := ⟨.mov .d (.reg .r10) (.imm (match pr with | .phase0 => 1 | .altair => 2 | .bellatrix => 3 | .electra => 3 | .smallAltair => 2 | .smallBellatrix => 3 | .smallElectra => 3)),6⟩
abbrev i199 : Instr := ⟨.muldiv .mul .q (.reg .r10),3⟩
abbrev i202 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
abbrev i205 : Instr := ⟨.jcc .ne (221),6⟩
abbrev i211 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11),3⟩
abbrev i214 : Instr := ⟨.jcc .b (3),2⟩
abbrev i216 : Instr := ⟨.mov .q (.reg .rax) (.reg .r11),3⟩
abbrev i219 : Instr := ⟨.mov .q (.reg .r10) (.reg .rax),3⟩
abbrev i222 (pr : Mode) : Instr := ⟨.mov .d (.reg .rdx) (.imm (match pr with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 1)),5⟩
abbrev i227 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
abbrev i230 : Instr := ⟨.jcc .e (31),2⟩
abbrev i232 : Instr := ⟨.mov .q (.reg .rax) (.reg .r11),3⟩
abbrev i235 : Instr := ⟨.mov .d (.reg .r8) (.imm 1000000000),6⟩
abbrev i241 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
abbrev i243 : Instr := ⟨.muldiv .div .q (.reg .r8),3⟩
abbrev i246 : Instr := ⟨.mov .q (.reg .r8) (.reg .rax),3⟩
abbrev i249 : Instr := ⟨.mov .q (.reg .rax) (.reg .r10),3⟩
abbrev i252 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
abbrev i254 : Instr := ⟨.muldiv .div .q (.reg .r8),3⟩
abbrev i257 : Instr := ⟨.mov .q (.reg .r10) (.reg .rax),3⟩
abbrev i260 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11),3⟩
abbrev i263 (pr : Mode) : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := (match pr with | .phase0 => 524584 | .altair => 524584 | .bellatrix => 524584 | .electra => 524584 | .smallAltair => 4392 | .smallBellatrix => 4392 | .smallElectra => 4392)}),7⟩
abbrev i270 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i273 (pr : Mode) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := (match pr with | .phase0 => 524592 | .altair => 524592 | .bellatrix => 524592 | .electra => 524592 | .smallAltair => 4400 | .smallBellatrix => 4400 | .smallElectra => 4400)}),7⟩
abbrev i280 (pr : Mode) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := (match pr with | .phase0 => 524600 | .altair => 524600 | .bellatrix => 524600 | .electra => 524600 | .smallAltair => 4408 | .smallBellatrix => 4408 | .smallElectra => 4408)}),7⟩
abbrev i287 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi),3⟩
abbrev i290 : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i294 (pr : Mode) : Instr := ⟨.shift .shr .q (.reg .rdi) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr.preset))),4⟩
abbrev i298 (pr : Mode) : Instr := ⟨.mov .d (.reg .rax) (.imm (match pr with | .phase0 => 4096 | .altair => 4096 | .bellatrix => 4096 | .electra => 4096 | .smallAltair => 32 | .smallBellatrix => 32 | .smallElectra => 32)),5⟩
abbrev i303 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax),3⟩
abbrev i306 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩
abbrev i309 : Instr := ⟨.jcc .e (115),2⟩
abbrev i311 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 88}),4⟩
abbrev i315 : Instr := ⟨.bin .and .q (.reg .rax) (.imm 255),6⟩
abbrev i321 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i324 : Instr := ⟨.jcc .e (83),2⟩
abbrev i326 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 120}),4⟩
abbrev i330 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rdi),3⟩
abbrev i333 : Instr := ⟨.jcc .ne (74),2⟩
abbrev i335 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 80}),4⟩
abbrev i339 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 9),4⟩
abbrev i343 : Instr := ⟨.mov .q (.reg .rdx) (.imm 19342813113834067),10⟩
abbrev i353 : Instr := ⟨.muldiv .mul .q (.reg .rdx),3⟩
abbrev i356 : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 11),4⟩
abbrev i360 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx),3⟩
abbrev i363 : Instr := ⟨.muldiv .mul .q (.reg .r10),3⟩
abbrev i366 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
abbrev i369 : Instr := ⟨.jcc .ne (61),2⟩
abbrev i371 : Instr := ⟨.bin .test .q (.reg .r11) (.reg .r11),3⟩
abbrev i374 : Instr := ⟨.jcc .e (16),2⟩
abbrev i376 : Instr := ⟨.muldiv .div .q (.reg .r11),3⟩
abbrev i379 : Instr := ⟨.mov .d (.reg .rdx) (.imm 1000000000),5⟩
abbrev i384 : Instr := ⟨.muldiv .mul .q (.reg .rdx),3⟩
abbrev i387 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
abbrev i390 : Instr := ⟨.jcc .ne (40),2⟩
abbrev i392 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r9}),3⟩
abbrev i395 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i398 : Instr := ⟨.jcc .ae (3),2⟩
abbrev i400 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx),3⟩
abbrev i403 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i406 : Instr := ⟨.mov .q (.mem {base := some .r9}) (.reg .rdx),3⟩
abbrev i409 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 128),7⟩
abbrev i416 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 8),4⟩
abbrev i420 : Instr := ⟨.bin .sub .q (.reg .r8) (.imm 1),4⟩
abbrev i424 : Instr := ⟨.jmp (.rel (-120)),2⟩
abbrev i426 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i428 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax),3⟩
abbrev i431 : Instr := ⟨.ret,1⟩
abbrev i432 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩
abbrev i437 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax),3⟩
abbrev i440 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i442 : Instr := ⟨.ret,1⟩
abbrev i443 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i448 : Instr := ⟨.ret,1⟩

def program (pr : Mode) : List (Nat × Instr × List UInt8) :=
  [(0,i0 pr,([76, 139, 135, 48, (match pr with | .phase0 => 1 | .altair => 1 | .bellatrix => 1 | .electra => 1 | .smallAltair => 17 | .smallBellatrix => 17 | .smallElectra => 17), (match pr with | .phase0 => 8 | .altair => 8 | .bellatrix => 8 | .electra => 8 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0), 0] : List UInt8)),
   (7,i7,([0x4c, 0x89, 0xc0] : List UInt8)),
   (10,i10,([0x48, 0xc1, 0xe0, 0x3] : List UInt8)),
   (14,i14,([0x48, 0x83, 0xc0, 0x20] : List UInt8)),
   (18,i18,([0x4c, 0x8b, 0x1a] : List UInt8)),
   (21,i21,([0x49, 0x39, 0xc3] : List UInt8)),
   (24,i24,([0xf, 0x82, 0x9d, 0x1, 0x0, 0x0] : List UInt8)),
   (30,i30 pr,([72, 139, 183, 40, (match pr with | .phase0 => 1 | .altair => 1 | .bellatrix => 1 | .electra => 1 | .smallAltair => 17 | .smallBellatrix => 17 | .smallElectra => 17), (match pr with | .phase0 => 8 | .altair => 8 | .bellatrix => 8 | .electra => 8 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0), 0] : List UInt8)),
   (37,i37,([0x48, 0x1, 0xfe] : List UInt8)),
   (40,i40,([0x48, 0x8b, 0x57, 0x30] : List UInt8)),
   (44,i44 pr,([72, 193, 234, (match pr with | .phase0 => 5 | .altair => 5 | .bellatrix => 5 | .electra => 5 | .smallAltair => 3 | .smallBellatrix => 3 | .smallElectra => 3)] : List UInt8)),
   (48,i48,([0x45, 0x31, 0xdb] : List UInt8)),
   (51,i51,([0x4d, 0x85, 0xc0] : List UInt8)),
   (54,i54,([0x74, 0x2c] : List UInt8)),
   (56,i56,([0x48, 0x8b, 0x46, 0x68] : List UInt8)),
   (60,i60,([0x48, 0x39, 0xc2] : List UInt8)),
   (63,i63,([0x72, 0x16] : List UInt8)),
   (65,i65,([0x48, 0x8b, 0x46, 0x70] : List UInt8)),
   (69,i69,([0x48, 0x39, 0xc2] : List UInt8)),
   (72,i72,([0x73, 0xd] : List UInt8)),
   (74,i74,([0x48, 0x8b, 0x46, 0x50] : List UInt8)),
   (78,i78,([0x49, 0x1, 0xc3] : List UInt8)),
   (81,i81,([0xf, 0x82, 0x59, 0x1, 0x0, 0x0] : List UInt8)),
   (87,i87,([0x48, 0x81, 0xc6, 0x80, 0x0, 0x0, 0x0] : List UInt8)),
   (94,i94,([0x49, 0x83, 0xe8, 0x1] : List UInt8)),
   (98,i98,([0xeb, 0xcf] : List UInt8)),
   (100,i100,([0xb8, 0x0, 0xca, 0x9a, 0x3b] : List UInt8)),
   (105,i105,([0x49, 0x39, 0xc3] : List UInt8)),
   (108,i108,([0x73, 0x3] : List UInt8)),
   (110,i110,([0x49, 0x89, 0xc3] : List UInt8)),
   (113,i113 pr,([190, 72, (match pr with | .phase0 => 1 | .altair => 1 | .bellatrix => 1 | .electra => 1 | .smallAltair => 25 | .smallBellatrix => 25 | .smallElectra => 25), (match pr with | .phase0 => 40 | .altair => 40 | .bellatrix => 40 | .electra => 40 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0), 0] : List UInt8)),
   (118,i118,([0x48, 0x1, 0xfe] : List UInt8)),
   (121,i121 pr,([65, 184, (match pr with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 0 | .smallAltair => 64 | .smallBellatrix => 64 | .smallElectra => 64), (match pr with | .phase0 => 32 | .altair => 32 | .bellatrix => 32 | .electra => 32 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0), 0, 0] : List UInt8)),
   (127,i127,([0x31, 0xc0] : List UInt8)),
   (129,i129,([0x4c, 0x8b, 0xe] : List UInt8)),
   (132,i132,([0x4c, 0x1, 0xc8] : List UInt8)),
   (135,i135,([0xf, 0x82, 0x23, 0x1, 0x0, 0x0] : List UInt8)),
   (141,i141,([0x4c, 0x8b, 0x4e, 0x8] : List UInt8)),
   (145,i145,([0x4c, 0x1, 0xc8] : List UInt8)),
   (148,i148,([0xf, 0x82, 0x16, 0x1, 0x0, 0x0] : List UInt8)),
   (154,i154,([0x4c, 0x8b, 0x4e, 0x10] : List UInt8)),
   (158,i158,([0x4c, 0x1, 0xc8] : List UInt8)),
   (161,i161,([0xf, 0x82, 0x9, 0x1, 0x0, 0x0] : List UInt8)),
   (167,i167,([0x4c, 0x8b, 0x4e, 0x18] : List UInt8)),
   (171,i171,([0x4c, 0x1, 0xc8] : List UInt8)),
   (174,i174,([0xf, 0x82, 0xfc, 0x0, 0x0, 0x0] : List UInt8)),
   (180,i180,([0x48, 0x83, 0xc6, 0x20] : List UInt8)),
   (184,i184,([0x49, 0x83, 0xe8, 0x4] : List UInt8)),
   (188,i188,([0x4d, 0x85, 0xc0] : List UInt8)),
   (191,i191,([0x75, 0xc0] : List UInt8)),
   (193,i193 pr,([65, 186, (match pr with | .phase0 => 1 | .altair => 2 | .bellatrix => 3 | .electra => 3 | .smallAltair => 2 | .smallBellatrix => 3 | .smallElectra => 3), 0, 0, 0] : List UInt8)),
   (199,i199,([0x49, 0xf7, 0xe2] : List UInt8)),
   (202,i202,([0x48, 0x85, 0xd2] : List UInt8)),
   (205,i205,([0xf, 0x85, 0xdd, 0x0, 0x0, 0x0] : List UInt8)),
   (211,i211,([0x4c, 0x39, 0xd8] : List UInt8)),
   (214,i214,([0x72, 0x3] : List UInt8)),
   (216,i216,([0x4c, 0x89, 0xd8] : List UInt8)),
   (219,i219,([0x49, 0x89, 0xc2] : List UInt8)),
   (222,i222 pr,([186, (match pr with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 1), 0, 0, 0] : List UInt8)),
   (227,i227,([0x48, 0x85, 0xd2] : List UInt8)),
   (230,i230,([0x74, 0x1f] : List UInt8)),
   (232,i232,([0x4c, 0x89, 0xd8] : List UInt8)),
   (235,i235,([0x41, 0xb8, 0x0, 0xca, 0x9a, 0x3b] : List UInt8)),
   (241,i241,([0x31, 0xd2] : List UInt8)),
   (243,i243,([0x49, 0xf7, 0xf0] : List UInt8)),
   (246,i246,([0x49, 0x89, 0xc0] : List UInt8)),
   (249,i249,([0x4c, 0x89, 0xd0] : List UInt8)),
   (252,i252,([0x31, 0xd2] : List UInt8)),
   (254,i254,([0x49, 0xf7, 0xf0] : List UInt8)),
   (257,i257,([0x49, 0x89, 0xc2] : List UInt8)),
   (260,i260,([0x45, 0x31, 0xdb] : List UInt8)),
   (263,i263 pr,([72, 139, 183, 40, (match pr with | .phase0 => 1 | .altair => 1 | .bellatrix => 1 | .electra => 1 | .smallAltair => 17 | .smallBellatrix => 17 | .smallElectra => 17), (match pr with | .phase0 => 8 | .altair => 8 | .bellatrix => 8 | .electra => 8 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0), 0] : List UInt8)),
   (270,i270,([0x48, 0x1, 0xfe] : List UInt8)),
   (273,i273 pr,([76, 139, 135, 48, (match pr with | .phase0 => 1 | .altair => 1 | .bellatrix => 1 | .electra => 1 | .smallAltair => 17 | .smallBellatrix => 17 | .smallElectra => 17), (match pr with | .phase0 => 8 | .altair => 8 | .bellatrix => 8 | .electra => 8 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0), 0] : List UInt8)),
   (280,i280 pr,([76, 139, 143, 56, (match pr with | .phase0 => 1 | .altair => 1 | .bellatrix => 1 | .electra => 1 | .smallAltair => 17 | .smallBellatrix => 17 | .smallElectra => 17), (match pr with | .phase0 => 8 | .altair => 8 | .bellatrix => 8 | .electra => 8 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0), 0] : List UInt8)),
   (287,i287,([0x49, 0x1, 0xf9] : List UInt8)),
   (290,i290,([0x48, 0x8b, 0x7f, 0x30] : List UInt8)),
   (294,i294 pr,([72, 193, 239, (match pr with | .phase0 => 5 | .altair => 5 | .bellatrix => 5 | .electra => 5 | .smallAltair => 3 | .smallBellatrix => 3 | .smallElectra => 3)] : List UInt8)),
   (298,i298 pr,([184, (match pr with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 0 | .smallAltair => 32 | .smallBellatrix => 32 | .smallElectra => 32), (match pr with | .phase0 => 16 | .altair => 16 | .bellatrix => 16 | .electra => 16 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0), 0, 0] : List UInt8)),
   (303,i303,([0x48, 0x1, 0xc7] : List UInt8)),
   (306,i306,([0x4d, 0x85, 0xc0] : List UInt8)),
   (309,i309,([0x74, 0x73] : List UInt8)),
   (311,i311,([0x48, 0x8b, 0x46, 0x58] : List UInt8)),
   (315,i315,([0x48, 0x25, 0xff, 0x0, 0x0, 0x0] : List UInt8)),
   (321,i321,([0x48, 0x85, 0xc0] : List UInt8)),
   (324,i324,([0x74, 0x53] : List UInt8)),
   (326,i326,([0x48, 0x8b, 0x46, 0x78] : List UInt8)),
   (330,i330,([0x48, 0x39, 0xf8] : List UInt8)),
   (333,i333,([0x75, 0x4a] : List UInt8)),
   (335,i335,([0x48, 0x8b, 0x46, 0x50] : List UInt8)),
   (339,i339,([0x48, 0xc1, 0xe8, 0x9] : List UInt8)),
   (343,i343,([0x48, 0xba, 0x53, 0x5a, 0x9b, 0xa0, 0x2f, 0xb8, 0x44, 0x0] : List UInt8)),
   (353,i353,([0x48, 0xf7, 0xe2] : List UInt8)),
   (356,i356,([0x48, 0xc1, 0xea, 0xb] : List UInt8)),
   (360,i360,([0x48, 0x89, 0xd0] : List UInt8)),
   (363,i363,([0x49, 0xf7, 0xe2] : List UInt8)),
   (366,i366,([0x48, 0x85, 0xd2] : List UInt8)),
   (369,i369,([0x75, 0x3d] : List UInt8)),
   (371,i371,([0x4d, 0x85, 0xdb] : List UInt8)),
   (374,i374,([0x74, 0x10] : List UInt8)),
   (376,i376,([0x49, 0xf7, 0xf3] : List UInt8)),
   (379,i379,([0xba, 0x0, 0xca, 0x9a, 0x3b] : List UInt8)),
   (384,i384,([0x48, 0xf7, 0xe2] : List UInt8)),
   (387,i387,([0x48, 0x85, 0xd2] : List UInt8)),
   (390,i390,([0x75, 0x28] : List UInt8)),
   (392,i392,([0x49, 0x8b, 0x11] : List UInt8)),
   (395,i395,([0x48, 0x39, 0xc2] : List UInt8)),
   (398,i398,([0x73, 0x3] : List UInt8)),
   (400,i400,([0x48, 0x89, 0xd0] : List UInt8)),
   (403,i403,([0x48, 0x29, 0xc2] : List UInt8)),
   (406,i406,([0x49, 0x89, 0x11] : List UInt8)),
   (409,i409,([0x48, 0x81, 0xc6, 0x80, 0x0, 0x0, 0x0] : List UInt8)),
   (416,i416,([0x49, 0x83, 0xc1, 0x8] : List UInt8)),
   (420,i420,([0x49, 0x83, 0xe8, 0x1] : List UInt8)),
   (424,i424,([0xeb, 0x88] : List UInt8)),
   (426,i426,([0x31, 0xc0] : List UInt8)),
   (428,i428,([0x48, 0x89, 0x1] : List UInt8)),
   (431,i431,([0xc3] : List UInt8)),
   (432,i432,([0xb8, 0x4, 0x0, 0x0, 0x0] : List UInt8)),
   (437,i437,([0x48, 0x89, 0x1] : List UInt8)),
   (440,i440,([0x31, 0xc0] : List UInt8)),
   (442,i442,([0xc3] : List UInt8)),
   (443,i443,([0xb8, 0x1, 0x0, 0x0, 0x0] : List UInt8)),
   (448,i448,([0xc3] : List UInt8))]

theorem encodingMatches (pr : Mode) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Mode) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Mode) : (imageBytes pr).size = 449 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.ProcessSlashings
