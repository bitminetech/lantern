import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.MatchingHeadArithmetic
import LanternModels.X86_64.lantern_get_matching_head_attestationsImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_get_matching_head_attestations

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetMatchingHeadAttestations Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

def imageBytes (p : Shape) := match p with
  | .mainnet => lantern_get_matching_head_attestations.bytes0
  | .minimal => lantern_get_matching_head_attestations.bytes1

def lengthOf (_ : Shape) := 376
abbrev stepBound (_ : Memory) (a : Args) : Nat := 56+45*a.count

def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev contract := spec

def i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := addr 48}), 4⟩
def i4 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
def i8 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
def i11 (p : Shape) : Instr := ⟨.lea .q .r8 {base := some .rdi, disp := addr (curRef p)}, 7⟩
def i18 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
def i21 : Instr := ⟨.jcc .e 23, 2⟩
def i23 : Instr := ⟨.jcc .a 335, 6⟩
def i29 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
def i33 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
def i36 : Instr := ⟨.jcc .ne 322, 6⟩
def i42 : Instr := ⟨.bin .sub .q (.reg .r8) (.imm 16), 4⟩
def i46 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .r8, disp := addr 8}), 4⟩
def i50 : Instr := ⟨.lea .q .r11 {index := some .rsi, scale := .s8, disp := addr 24}, 8⟩
def i58 : Instr := ⟨.bin .cmp .q (.mem {base := some .rdx}) (.reg .r11), 3⟩
def i61 : Instr := ⟨.jcc .b 303, 6⟩
def i67 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
def i70 : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
def i73 : Instr := ⟨.jcc .e 258, 6⟩
def i79 (p : Shape) : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
def i83 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := addr 48}), 4⟩
def i87 : Instr := ⟨.jcc .ae 259, 6⟩
def i93 (p : Shape) : Instr := ⟨.mov .q (.reg .r11) (.imm (addr (2^64-slotsPerHistoricalRoot p))), 7⟩
def i100 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩
def i103 : Instr := ⟨.jcc .ae 249, 6⟩
def i109 (p : Shape) : Instr := ⟨.mov .d (.reg .r11) (.imm (addr (slotsPerHistoricalRoot p-1))), 6⟩
def i115 : Instr := ⟨.bin .and .q (.reg .rax) (.reg .r11), 3⟩
def i118 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩
def i122 : Instr := ⟨.lea .q .rcx {base := some .rdi, index := some .rax, disp := addr 184}, 8⟩
def i130 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .r8}), 3⟩
def i133 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
def i136 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rsi), 3⟩
def i139 : Instr := ⟨.jcc .ae 192, 6⟩
def i145 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 120}), 5⟩
def i150 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx}), 3⟩
def i153 : Instr := ⟨.jcc .ne 165, 6⟩
def i159 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 128}), 8⟩
def i167 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := addr 8}), 4⟩
def i171 : Instr := ⟨.jcc .ne 147, 6⟩
def i177 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 136}), 8⟩
def i185 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := addr 16}), 4⟩
def i189 : Instr := ⟨.jcc .ne 129, 6⟩
def i195 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 144}), 8⟩
def i203 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := addr 24}), 4⟩
def i207 : Instr := ⟨.jcc .ne 115, 2⟩
def i209 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 24}), 5⟩
def i214 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := addr 48}), 4⟩
def i218 : Instr := ⟨.jcc .ae 128, 6⟩
def i224 (p : Shape) : Instr := ⟨.mov .q (.reg .r11) (.imm (addr (2^64-slotsPerHistoricalRoot p))), 7⟩
def i231 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩
def i234 : Instr := ⟨.jcc .ae 122, 2⟩
def i236 (p : Shape) : Instr := ⟨.mov .d (.reg .r11) (.imm (addr (slotsPerHistoricalRoot p))), 6⟩
def i242 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rax), 3⟩
def i245 : Instr := ⟨.bin .cmp .q (.reg .r11) (.mem {base := some .rdi, disp := addr 48}), 4⟩
def i249 : Instr := ⟨.jcc .b 101, 2⟩
def i251 (p : Shape) : Instr := ⟨.mov .d (.reg .r11) (.imm (addr (slotsPerHistoricalRoot p-1))), 6⟩
def i257 : Instr := ⟨.bin .and .q (.reg .r11) (.reg .rax), 3⟩
def i260 : Instr := ⟨.shift .shl .q (.reg .r11) (.imm8 5), 4⟩
def i264 : Instr := ⟨.lea .q .r11 {base := some .rdi, index := some .r11, disp := addr 184}, 8⟩
def i272 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 40}), 5⟩
def i277 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r11}), 3⟩
def i280 : Instr := ⟨.jcc .ne 42, 2⟩
def i282 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 48}), 5⟩
def i287 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r11, disp := addr 8}), 4⟩
def i291 : Instr := ⟨.jcc .ne 31, 2⟩
def i293 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 56}), 5⟩
def i298 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r11, disp := addr 16}), 4⟩
def i302 : Instr := ⟨.jcc .ne 20, 2⟩
def i304 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 64}), 5⟩
def i309 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r11, disp := addr 24}), 4⟩
def i313 : Instr := ⟨.jcc .ne 9, 2⟩
def i315 : Instr := ⟨.mov .q (.mem {base := some .rdx, index := some .r10, scale := .s8, disp := addr 24}) (.reg .r8), 5⟩
def i320 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 1), 4⟩
def i324 : Instr := ⟨.bin .add .q (.reg .r8) (.mem {base := some .rdi, index := some .r8}), 4⟩
def i328 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩
def i332 : Instr := ⟨.jmp (.rel (-201)), 5⟩
def i337 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := addr 8}) (.imm 24), 8⟩
def i345 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := addr 16}) (.reg .r10), 4⟩
def i352 : Instr := ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
def i358 : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
def i364 : Instr := ⟨.mov .d (.reg .rax) (.imm 3), 5⟩
def i370 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
def program (p : Shape) : List (Nat × Instr × List UInt8) := match p with
  | .mainnet =>
    [(0, i0, [0x48, 0x8b, 0x4f, 0x30]),
     (4, (i4 p), [0x48, 0xc1, 0xe9, 0x05]),
     (8, i8, [0x48, 0x8b, 0x06]),
     (11, (i11 p), [0x4c, 0x8d, 0x87, 0x58, 0x01, 0x29, 0x00]),
     (18, i18, [0x48, 0x39, 0xc8]),
     (21, i21, [0x74, 0x17]),
     (23, i23, [0x0f, 0x87, 0x4f, 0x01, 0x00, 0x00]),
     (29, i29, [0x48, 0x83, 0xe9, 0x01]),
     (33, i33, [0x48, 0x39, 0xc8]),
     (36, i36, [0x0f, 0x85, 0x42, 0x01, 0x00, 0x00]),
     (42, i42, [0x49, 0x83, 0xe8, 0x10]),
     (46, i46, [0x49, 0x8b, 0x70, 0x08]),
     (50, i50, [0x4c, 0x8d, 0x1c, 0xf5, 0x18, 0x00, 0x00, 0x00]),
     (58, i58, [0x4c, 0x39, 0x1a]),
     (61, i61, [0x0f, 0x82, 0x2f, 0x01, 0x00, 0x00]),
     (67, i67, [0x45, 0x31, 0xd2]),
     (70, i70, [0x48, 0x85, 0xf6]),
     (73, i73, [0x0f, 0x84, 0x02, 0x01, 0x00, 0x00]),
     (79, (i79 p), [0x48, 0xc1, 0xe0, 0x05]),
     (83, i83, [0x48, 0x3b, 0x47, 0x30]),
     (87, i87, [0x0f, 0x83, 0x03, 0x01, 0x00, 0x00]),
     (93, (i93 p), [0x49, 0xc7, 0xc3, 0x00, 0xe0, 0xff, 0xff]),
     (100, i100, [0x4c, 0x39, 0xd8]),
     (103, i103, [0x0f, 0x83, 0xf9, 0x00, 0x00, 0x00]),
     (109, (i109 p), [0x41, 0xbb, 0xff, 0x1f, 0x00, 0x00]),
     (115, i115, [0x4c, 0x21, 0xd8]),
     (118, i118, [0x48, 0xc1, 0xe0, 0x05]),
     (122, i122, [0x48, 0x8d, 0x8c, 0x07, 0xb8, 0x00, 0x00, 0x00]),
     (130, i130, [0x4d, 0x8b, 0x00]),
     (133, i133, [0x45, 0x31, 0xc9]),
     (136, i136, [0x49, 0x39, 0xf1]),
     (139, i139, [0x0f, 0x83, 0xc0, 0x00, 0x00, 0x00]),
     (145, i145, [0x4a, 0x8b, 0x44, 0x07, 0x78]),
     (150, i150, [0x48, 0x3b, 0x01]),
     (153, i153, [0x0f, 0x85, 0xa5, 0x00, 0x00, 0x00]),
     (159, i159, [0x4a, 0x8b, 0x84, 0x07, 0x80, 0x00, 0x00, 0x00]),
     (167, i167, [0x48, 0x3b, 0x41, 0x08]),
     (171, i171, [0x0f, 0x85, 0x93, 0x00, 0x00, 0x00]),
     (177, i177, [0x4a, 0x8b, 0x84, 0x07, 0x88, 0x00, 0x00, 0x00]),
     (185, i185, [0x48, 0x3b, 0x41, 0x10]),
     (189, i189, [0x0f, 0x85, 0x81, 0x00, 0x00, 0x00]),
     (195, i195, [0x4a, 0x8b, 0x84, 0x07, 0x90, 0x00, 0x00, 0x00]),
     (203, i203, [0x48, 0x3b, 0x41, 0x18]),
     (207, i207, [0x75, 0x73]),
     (209, i209, [0x4a, 0x8b, 0x44, 0x07, 0x18]),
     (214, i214, [0x48, 0x3b, 0x47, 0x30]),
     (218, i218, [0x0f, 0x83, 0x80, 0x00, 0x00, 0x00]),
     (224, (i224 p), [0x49, 0xc7, 0xc3, 0x00, 0xe0, 0xff, 0xff]),
     (231, i231, [0x4c, 0x39, 0xd8]),
     (234, i234, [0x73, 0x7a]),
     (236, (i236 p), [0x41, 0xbb, 0x00, 0x20, 0x00, 0x00]),
     (242, i242, [0x49, 0x01, 0xc3]),
     (245, i245, [0x4c, 0x3b, 0x5f, 0x30]),
     (249, i249, [0x72, 0x65]),
     (251, (i251 p), [0x41, 0xbb, 0xff, 0x1f, 0x00, 0x00]),
     (257, i257, [0x49, 0x21, 0xc3]),
     (260, i260, [0x49, 0xc1, 0xe3, 0x05]),
     (264, i264, [0x4e, 0x8d, 0x9c, 0x1f, 0xb8, 0x00, 0x00, 0x00]),
     (272, i272, [0x4a, 0x8b, 0x44, 0x07, 0x28]),
     (277, i277, [0x49, 0x3b, 0x03]),
     (280, i280, [0x75, 0x2a]),
     (282, i282, [0x4a, 0x8b, 0x44, 0x07, 0x30]),
     (287, i287, [0x49, 0x3b, 0x43, 0x08]),
     (291, i291, [0x75, 0x1f]),
     (293, i293, [0x4a, 0x8b, 0x44, 0x07, 0x38]),
     (298, i298, [0x49, 0x3b, 0x43, 0x10]),
     (302, i302, [0x75, 0x14]),
     (304, i304, [0x4a, 0x8b, 0x44, 0x07, 0x40]),
     (309, i309, [0x49, 0x3b, 0x43, 0x18]),
     (313, i313, [0x75, 0x09]),
     (315, i315, [0x4e, 0x89, 0x44, 0xd2, 0x18]),
     (320, i320, [0x49, 0x83, 0xc2, 0x01]),
     (324, i324, [0x4e, 0x03, 0x04, 0x07]),
     (328, i328, [0x49, 0x83, 0xc1, 0x01]),
     (332, i332, [0xe9, 0x37, 0xff, 0xff, 0xff]),
     (337, i337, [0x48, 0xc7, 0x42, 0x08, 0x18, 0x00, 0x00, 0x00]),
     (345, i345, [0x4c, 0x89, 0x52, 0x10]),
     (349, zeroStatus, [0x31, 0xc0]),
     (351, returnInstr, [0xc3]),
     (352, i352, [0xb8, 0x02, 0x00, 0x00, 0x00]),
     (357, returnInstr, [0xc3]),
     (358, i358, [0xb8, 0x04, 0x00, 0x00, 0x00]),
     (363, returnInstr, [0xc3]),
     (364, i364, [0xb8, 0x03, 0x00, 0x00, 0x00]),
     (369, returnInstr, [0xc3]),
     (370, i370, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (375, returnInstr, [0xc3])]
  | .minimal =>
    [(0, i0, [0x48, 0x8b, 0x4f, 0x30]),
     (4, (i4 p), [0x48, 0xc1, 0xe9, 0x03]),
     (8, i8, [0x48, 0x8b, 0x06]),
     (11, (i11 p), [0x4c, 0x8d, 0x87, 0x58, 0x1b, 0x00, 0x00]),
     (18, i18, [0x48, 0x39, 0xc8]),
     (21, i21, [0x74, 0x17]),
     (23, i23, [0x0f, 0x87, 0x4f, 0x01, 0x00, 0x00]),
     (29, i29, [0x48, 0x83, 0xe9, 0x01]),
     (33, i33, [0x48, 0x39, 0xc8]),
     (36, i36, [0x0f, 0x85, 0x42, 0x01, 0x00, 0x00]),
     (42, i42, [0x49, 0x83, 0xe8, 0x10]),
     (46, i46, [0x49, 0x8b, 0x70, 0x08]),
     (50, i50, [0x4c, 0x8d, 0x1c, 0xf5, 0x18, 0x00, 0x00, 0x00]),
     (58, i58, [0x4c, 0x39, 0x1a]),
     (61, i61, [0x0f, 0x82, 0x2f, 0x01, 0x00, 0x00]),
     (67, i67, [0x45, 0x31, 0xd2]),
     (70, i70, [0x48, 0x85, 0xf6]),
     (73, i73, [0x0f, 0x84, 0x02, 0x01, 0x00, 0x00]),
     (79, (i79 p), [0x48, 0xc1, 0xe0, 0x03]),
     (83, i83, [0x48, 0x3b, 0x47, 0x30]),
     (87, i87, [0x0f, 0x83, 0x03, 0x01, 0x00, 0x00]),
     (93, (i93 p), [0x49, 0xc7, 0xc3, 0xc0, 0xff, 0xff, 0xff]),
     (100, i100, [0x4c, 0x39, 0xd8]),
     (103, i103, [0x0f, 0x83, 0xf9, 0x00, 0x00, 0x00]),
     (109, (i109 p), [0x41, 0xbb, 0x3f, 0x00, 0x00, 0x00]),
     (115, i115, [0x4c, 0x21, 0xd8]),
     (118, i118, [0x48, 0xc1, 0xe0, 0x05]),
     (122, i122, [0x48, 0x8d, 0x8c, 0x07, 0xb8, 0x00, 0x00, 0x00]),
     (130, i130, [0x4d, 0x8b, 0x00]),
     (133, i133, [0x45, 0x31, 0xc9]),
     (136, i136, [0x49, 0x39, 0xf1]),
     (139, i139, [0x0f, 0x83, 0xc0, 0x00, 0x00, 0x00]),
     (145, i145, [0x4a, 0x8b, 0x44, 0x07, 0x78]),
     (150, i150, [0x48, 0x3b, 0x01]),
     (153, i153, [0x0f, 0x85, 0xa5, 0x00, 0x00, 0x00]),
     (159, i159, [0x4a, 0x8b, 0x84, 0x07, 0x80, 0x00, 0x00, 0x00]),
     (167, i167, [0x48, 0x3b, 0x41, 0x08]),
     (171, i171, [0x0f, 0x85, 0x93, 0x00, 0x00, 0x00]),
     (177, i177, [0x4a, 0x8b, 0x84, 0x07, 0x88, 0x00, 0x00, 0x00]),
     (185, i185, [0x48, 0x3b, 0x41, 0x10]),
     (189, i189, [0x0f, 0x85, 0x81, 0x00, 0x00, 0x00]),
     (195, i195, [0x4a, 0x8b, 0x84, 0x07, 0x90, 0x00, 0x00, 0x00]),
     (203, i203, [0x48, 0x3b, 0x41, 0x18]),
     (207, i207, [0x75, 0x73]),
     (209, i209, [0x4a, 0x8b, 0x44, 0x07, 0x18]),
     (214, i214, [0x48, 0x3b, 0x47, 0x30]),
     (218, i218, [0x0f, 0x83, 0x80, 0x00, 0x00, 0x00]),
     (224, (i224 p), [0x49, 0xc7, 0xc3, 0xc0, 0xff, 0xff, 0xff]),
     (231, i231, [0x4c, 0x39, 0xd8]),
     (234, i234, [0x73, 0x7a]),
     (236, (i236 p), [0x41, 0xbb, 0x40, 0x00, 0x00, 0x00]),
     (242, i242, [0x49, 0x01, 0xc3]),
     (245, i245, [0x4c, 0x3b, 0x5f, 0x30]),
     (249, i249, [0x72, 0x65]),
     (251, (i251 p), [0x41, 0xbb, 0x3f, 0x00, 0x00, 0x00]),
     (257, i257, [0x49, 0x21, 0xc3]),
     (260, i260, [0x49, 0xc1, 0xe3, 0x05]),
     (264, i264, [0x4e, 0x8d, 0x9c, 0x1f, 0xb8, 0x00, 0x00, 0x00]),
     (272, i272, [0x4a, 0x8b, 0x44, 0x07, 0x28]),
     (277, i277, [0x49, 0x3b, 0x03]),
     (280, i280, [0x75, 0x2a]),
     (282, i282, [0x4a, 0x8b, 0x44, 0x07, 0x30]),
     (287, i287, [0x49, 0x3b, 0x43, 0x08]),
     (291, i291, [0x75, 0x1f]),
     (293, i293, [0x4a, 0x8b, 0x44, 0x07, 0x38]),
     (298, i298, [0x49, 0x3b, 0x43, 0x10]),
     (302, i302, [0x75, 0x14]),
     (304, i304, [0x4a, 0x8b, 0x44, 0x07, 0x40]),
     (309, i309, [0x49, 0x3b, 0x43, 0x18]),
     (313, i313, [0x75, 0x09]),
     (315, i315, [0x4e, 0x89, 0x44, 0xd2, 0x18]),
     (320, i320, [0x49, 0x83, 0xc2, 0x01]),
     (324, i324, [0x4e, 0x03, 0x04, 0x07]),
     (328, i328, [0x49, 0x83, 0xc1, 0x01]),
     (332, i332, [0xe9, 0x37, 0xff, 0xff, 0xff]),
     (337, i337, [0x48, 0xc7, 0x42, 0x08, 0x18, 0x00, 0x00, 0x00]),
     (345, i345, [0x4c, 0x89, 0x52, 0x10]),
     (349, zeroStatus, [0x31, 0xc0]),
     (351, returnInstr, [0xc3]),
     (352, i352, [0xb8, 0x02, 0x00, 0x00, 0x00]),
     (357, returnInstr, [0xc3]),
     (358, i358, [0xb8, 0x04, 0x00, 0x00, 0x00]),
     (363, returnInstr, [0xc3]),
     (364, i364, [0xb8, 0x03, 0x00, 0x00, 0x00]),
     (369, returnInstr, [0xc3]),
     (370, i370, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (375, returnInstr, [0xc3])]
theorem encodingMatches (p : Shape) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Shape) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (p : Shape) : (imageBytes p).size = lengthOf p := by cases p <;> decide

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

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj hk h11 => (regs g hg hc hd he8 h10 hs hj hk h11).trans (h.regs g hg hc hd he8 h10 hs hj hk h11),
    direction.trans h.direction, fp.trans h.fp⟩

theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    {p : Shape} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p;unfold lengthOf at *;omega)

theorem codeRetAddr (e : Env) {p : Shape} (h : Image e p) (j : Nat) (hj : j < 8) :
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

theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes (shape a)) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes (shape a)) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes (shape a)) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes (shape a)).size := j.isLt; have := bodySize (shape a);unfold lengthOf at *;omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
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

theorem done {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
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
theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega
theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
theorem neFlag (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = !decide (x = y) := by rw [← cc_eq];rfl
def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Readable a q) ∧ x = ⟨false,addr p,n⟩) ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Writable a q) ∧ x = ⟨true,addr p,n⟩)

def Allowed (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x
theorem Allowed.add {e : Env} {a : Args} {xs : List DataAccess} {z : DataAccess}
    (h : Allowed e a xs) (ok : okAccess e a z) : Allowed e a (z :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ok
  · exact h y hy






theorem i209Step {s : Cpu} (h : s.ms = none) :
    X86.step i209 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 24))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i209,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i209Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i209 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 24)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i209Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i224Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i224 p) s = (s.setReg .q .r11 (addr (2^64-slotsPerHistoricalRoot p))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i224,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i224Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i224 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r11 = (addr (2^64-slotsPerHistoricalRoot p)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i224Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i236Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i236 p) s = (s.setReg .d .r11 (addr (slotsPerHistoricalRoot p))).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i236,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> cases p <;> rfl
theorem i236Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i236 p) s) :
    At e b (i+6) mem ∧ b.regs.get .r11 = (addr (slotsPerHistoricalRoot p)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i236Step p h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · cases p <;> rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i251Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i251 p) s = (s.setReg .d .r11 (addr (slotsPerHistoricalRoot p-1))).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i251,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> cases p <;> rfl
theorem i251Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i251 p) s) :
    At e b (i+6) mem ∧ b.regs.get .r11 = (addr (slotsPerHistoricalRoot p-1)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i251Step p h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · cases p <;> rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i264Step {s : Cpu} (h : s.ms = none) :
    X86.step i264 s = (s.setReg .q .r11 (s.regs.get .rdi + s.regs.get .r11 + addr 184)).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i264,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i264Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i264 s) :
    At e b (i+8) mem ∧ b.regs.get .r11 = (s.regs.get .rdi + s.regs.get .r11 + addr 184) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i264Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + addr 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rdi + addr 48)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i8Step {s : Cpu} (h : s.ms = none) :
    X86.step i8 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i8Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i8 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i8Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i11Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i11 p) s = (s.setReg .q .r8 (s.regs.get .rdi + addr (curRef p))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i11Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i11 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.regs.get .rdi + addr (curRef p)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i11Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i46Step {s : Cpu} (h : s.ms = none) :
    X86.step i46 s = (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .r8 + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i46Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i46 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = (s.mem.readSize .q (s.regs.get .r8 + addr 8)) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i46Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i50Step {s : Cpu} (h : s.ms = none) :
    X86.step i50 s = (s.setReg .q .r11 (s.regs.get .rsi * 8 + addr 24)).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i50Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i50 s) :
    At e b (i+8) mem ∧ b.regs.get .r11 = (s.regs.get .rsi * 8 + addr 24) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i50Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i93Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i93 p) s = (s.setReg .q .r11 (addr (2^64-slotsPerHistoricalRoot p))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i93Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i93 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r11 = (addr (2^64-slotsPerHistoricalRoot p)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i93Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i109Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i109 p) s = (s.setReg .d .r11 (addr (slotsPerHistoricalRoot p-1))).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i109,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> cases p <;> rfl
theorem i109Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i109 p) s) :
    At e b (i+6) mem ∧ b.regs.get .r11 = (addr (slotsPerHistoricalRoot p-1)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i109Step p h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · cases p <;> rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i122Step {s : Cpu} (h : s.ms = none) :
    X86.step i122 s = (s.setReg .q .rcx (s.regs.get .rdi + s.regs.get .rax + addr 184)).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i122,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i122Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i122 s) :
    At e b (i+8) mem ∧ b.regs.get .rcx = (s.regs.get .rdi + s.regs.get .rax + addr 184) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i122Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i130Step {s : Cpu} (h : s.ms = none) :
    X86.step i130 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .r8))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i130,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i130Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i130 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .r8)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i130Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i352Step {s : Cpu} (h : s.ms = none) :
    X86.step i352 s = (s.setReg .q .rax (2)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i352,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i352Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i352 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (2) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i352Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i358Step {s : Cpu} (h : s.ms = none) :
    X86.step i358 s = (s.setReg .q .rax (4)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i358,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i358Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i358 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (4) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i358Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i364Step {s : Cpu} (h : s.ms = none) :
    X86.step i364 s = (s.setReg .q .rax (3)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i364,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i364Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i364 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (3) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i364Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i370Step {s : Cpu} (h : s.ms = none) :
    X86.step i370 s = (s.setReg .q .rax (1)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i370,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i370Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i370 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i370Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i145Step {s : Cpu} (h : s.ms = none) :
    X86.step i145 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 120))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i145,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i145Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i145 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 120)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i145Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i159Step {s : Cpu} (h : s.ms = none) :
    X86.step i159 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 128))).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i159,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i159Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i159 s) :
    At e b (i+8) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 128)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i159Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i177Step {s : Cpu} (h : s.ms = none) :
    X86.step i177 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 136))).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i177,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i177Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i177 s) :
    At e b (i+8) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 136)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i177Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i195Step {s : Cpu} (h : s.ms = none) :
    X86.step i195 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 144))).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i195,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i195Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i195 s) :
    At e b (i+8) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 144)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i195Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i272Step {s : Cpu} (h : s.ms = none) :
    X86.step i272 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 40))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i272,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i272Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i272 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 40)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i272Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i282Step {s : Cpu} (h : s.ms = none) :
    X86.step i282 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 48))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i282,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i282Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i282 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 48)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i282Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i293Step {s : Cpu} (h : s.ms = none) :
    X86.step i293 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 56))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i293,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i293Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i293 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 56)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i293Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i304Step {s : Cpu} (h : s.ms = none) :
    X86.step i304 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 64))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i304,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i304Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i304 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 64)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i304Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i115Step {s : Cpu} (h : s.ms = none) :
    X86.step i115 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .r11) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.get .rax &&& s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i115,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i115Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i115 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax &&& s.regs.get .r11) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i115Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i257Step {s : Cpu} (h : s.ms = none) :
    X86.step i257 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r11 &&& s.regs.get .rax) s.undefBit.1 s.flags)).setReg .q .r11 (s.regs.get .r11 &&& s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i257,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i257Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i257 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.regs.get .r11 &&& s.regs.get .rax) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i257Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i242Step {s : Cpu} (h : s.ms = none) :
    X86.step i242 s = ((s.setFlags (Flags.add .q (s.regs.get .r11) (s.regs.get .rax) s.flags)).setReg .q .r11 (s.regs.get .r11 + (s.regs.get .rax))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i242,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i242Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i242 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.regs.get .r11 + (s.regs.get .rax)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i242Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i29Step {s : Cpu} (h : s.ms = none) :
    X86.step i29 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i29Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - (1)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i29Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i42Step {s : Cpu} (h : s.ms = none) :
    X86.step i42 s = ((s.setFlags (Flags.sub .q (s.regs.get .r8) (16) s.flags)).setReg .q .r8 (s.regs.get .r8 - (16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i42Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i42 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 - (16)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i42Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i324Step {s : Cpu} (h : s.ms = none) :
    X86.step i324 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8)) s.flags)).setReg .q .r8 (s.regs.get .r8 + (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i324,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i324Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i324 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i324Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i328Step {s : Cpu} (h : s.ms = none) :
    X86.step i328 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (1) s.flags)).setReg .q .r9 (s.regs.get .r9 + (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i328,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i328Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i328 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (1)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i328Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i320Step {s : Cpu} (h : s.ms = none) :
    X86.step i320 s = ((s.setFlags (Flags.add .q (s.regs.get .r10) (1) s.flags)).setReg .q .r10 (s.regs.get .r10 + (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i320,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i320Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i320 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + (1)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i320Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i315Step {s : Cpu} (h : s.ms = none) :
    X86.step i315 s = (s.writeMem .q (s.regs.get .rdx + s.regs.get .r10 * 8 + addr 24) (s.regs.get .r8)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i315,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i337Step {s : Cpu} (h : s.ms = none) :
    X86.step i337 s = (s.writeMem .q (s.regs.get .rdx + addr 8) 24).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i337,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i345Step {s : Cpu} (h : s.ms = none) :
    X86.step i345 s = (s.writeMem .q (s.regs.get .rdx + addr 16) (s.regs.get .r10)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i345,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i18Step {s : Cpu} (h : s.ms = none) :
    X86.step i18 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i18Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i18 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).flags := by
  rw [hb,i18Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i33Step {s : Cpu} (h : s.ms = none) :
    X86.step i33 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i33Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i33 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).flags := by
  rw [hb,i33Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i58Step {s : Cpu} (h : s.ms = none) :
    X86.step i58 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdx)) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i58Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i58 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdx)) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i58Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i70Step {s : Cpu} (h : s.ms = none) :
    X86.step i70 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi &&& s.regs.get .rsi) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i70Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i70 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi &&& s.regs.get .rsi) s.undefBit.1 s.flags)).flags := by
  rw [hb,i70Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i83Step {s : Cpu} (h : s.ms = none) :
    X86.step i83 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + addr 48)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i83,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i83Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i83 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + addr 48)) s.flags)).flags := by
  rw [hb,i83Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i100Step {s : Cpu} (h : s.ms = none) :
    X86.step i100 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i100,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i100Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i100 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i100Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i136Step {s : Cpu} (h : s.ms = none) :
    X86.step i136 s = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rsi) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i136,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i136Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i136 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rsi) s.flags)).flags := by
  rw [hb,i136Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i150Step {s : Cpu} (h : s.ms = none) :
    X86.step i150 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx)) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i150,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i150Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i150 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx)) s.flags)).flags := by
  rw [hb,i150Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i167Step {s : Cpu} (h : s.ms = none) :
    X86.step i167 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 8)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i167,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i167Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i167 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 8)) s.flags)).flags := by
  rw [hb,i167Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i185Step {s : Cpu} (h : s.ms = none) :
    X86.step i185 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 16)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i185,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i185Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i185 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 16)) s.flags)).flags := by
  rw [hb,i185Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i203Step {s : Cpu} (h : s.ms = none) :
    X86.step i203 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 24)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i203,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i203Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i203 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 24)) s.flags)).flags := by
  rw [hb,i203Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i277Step {s : Cpu} (h : s.ms = none) :
    X86.step i277 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11)) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i277,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i277Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i277 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11)) s.flags)).flags := by
  rw [hb,i277Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i287Step {s : Cpu} (h : s.ms = none) :
    X86.step i287 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11 + addr 8)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i287,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i287Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i287 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11 + addr 8)) s.flags)).flags := by
  rw [hb,i287Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i298Step {s : Cpu} (h : s.ms = none) :
    X86.step i298 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11 + addr 16)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i298,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i298Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i298 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11 + addr 16)) s.flags)).flags := by
  rw [hb,i298Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i309Step {s : Cpu} (h : s.ms = none) :
    X86.step i309 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11 + addr 24)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i309,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i309Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i309 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11 + addr 24)) s.flags)).flags := by
  rw [hb,i309Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i214Step {s : Cpu} (h : s.ms = none) :
    X86.step i214 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + addr 48)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i214,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i214Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i214 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + addr 48)) s.flags)).flags := by
  rw [hb,i214Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i231Step {s : Cpu} (h : s.ms = none) :
    X86.step i231 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i231,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i231Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i231 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i231Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i245Step {s : Cpu} (h : s.ms = none) :
    X86.step i245 s = (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.mem.readSize .q (s.regs.get .rdi + addr 48)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i245,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i245Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i245 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.mem.readSize .q (s.regs.get .rdi + addr 48)) s.flags)).flags := by
  rw [hb,i245Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem jump21 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 21 mem) (ht : t = step i21 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 46 else 23) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 23 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (23) = e.base + addr 46 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (23)) = true := by
    rw [jump]
    exact (img.2 ⟨46,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 46 else e.base+addr 23} := by
    rw [ht,i21,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump23 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 23 mem) (ht : t = step i23 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .a s.flags = decide P) :
    At e t (if P then 364 else 29) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 29 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (335) = e.base + addr 364 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (335)) = true := by
    rw [jump]
    exact (img.2 ⟨364,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 364 else e.base+addr 29} := by
    rw [ht,i23,step_jcc .a _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump36 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 36 mem) (ht : t = step i36 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 364 else 42) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 42 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (322) = e.base + addr 364 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (322)) = true := by
    rw [jump]
    exact (img.2 ⟨364,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 364 else e.base+addr 42} := by
    rw [ht,i36,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump61 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 61 mem) (ht : t = step i61 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 370 else 67) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 67 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (303) = e.base + addr 370 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (303)) = true := by
    rw [jump]
    exact (img.2 ⟨370,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 370 else e.base+addr 67} := by
    rw [ht,i61,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump73 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 73 mem) (ht : t = step i73 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 337 else 79) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 79 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (258) = e.base + addr 337 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (258)) = true := by
    rw [jump]
    exact (img.2 ⟨337,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 337 else e.base+addr 79} := by
    rw [ht,i73,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump87 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 87 mem) (ht : t = step i87 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 352 else 93) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 93 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (259) = e.base + addr 352 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (259)) = true := by
    rw [jump]
    exact (img.2 ⟨352,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 352 else e.base+addr 93} := by
    rw [ht,i87,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump103 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 103 mem) (ht : t = step i103 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 358 else 109) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 109 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (249) = e.base + addr 358 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (249)) = true := by
    rw [jump]
    exact (img.2 ⟨358,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 358 else e.base+addr 109} := by
    rw [ht,i103,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump139 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 139 mem) (ht : t = step i139 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 337 else 145) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 145 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (192) = e.base + addr 337 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (192)) = true := by
    rw [jump]
    exact (img.2 ⟨337,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 337 else e.base+addr 145} := by
    rw [ht,i139,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump153 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 153 mem) (ht : t = step i153 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 324 else 159) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 159 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (165) = e.base + addr 324 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (165)) = true := by
    rw [jump]
    exact (img.2 ⟨324,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 324 else e.base+addr 159} := by
    rw [ht,i153,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump171 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 171 mem) (ht : t = step i171 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 324 else 177) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 177 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (147) = e.base + addr 324 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (147)) = true := by
    rw [jump]
    exact (img.2 ⟨324,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 324 else e.base+addr 177} := by
    rw [ht,i171,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump189 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 189 mem) (ht : t = step i189 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 324 else 195) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 195 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (129) = e.base + addr 324 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (129)) = true := by
    rw [jump]
    exact (img.2 ⟨324,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 324 else e.base+addr 195} := by
    rw [ht,i189,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump207 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 207 mem) (ht : t = step i207 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 324 else 209) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 209 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (115) = e.base + addr 324 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (115)) = true := by
    rw [jump]
    exact (img.2 ⟨324,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 324 else e.base+addr 209} := by
    rw [ht,i207,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump218 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 218 mem) (ht : t = step i218 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 352 else 224) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 224 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (128) = e.base + addr 352 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (128)) = true := by
    rw [jump]
    exact (img.2 ⟨352,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 352 else e.base+addr 224} := by
    rw [ht,i218,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump234 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 234 mem) (ht : t = step i234 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 358 else 236) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 236 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (122) = e.base + addr 358 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (122)) = true := by
    rw [jump]
    exact (img.2 ⟨358,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 358 else e.base+addr 236} := by
    rw [ht,i234,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump249 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 249 mem) (ht : t = step i249 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 352 else 251) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 251 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (101) = e.base + addr 352 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (101)) = true := by
    rw [jump]
    exact (img.2 ⟨352,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 352 else e.base+addr 251} := by
    rw [ht,i249,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump280 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 280 mem) (ht : t = step i280 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 324 else 282) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 282 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (42) = e.base + addr 324 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (42)) = true := by
    rw [jump]
    exact (img.2 ⟨324,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 324 else e.base+addr 282} := by
    rw [ht,i280,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump291 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 291 mem) (ht : t = step i291 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 324 else 293) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 293 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (31) = e.base + addr 324 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (31)) = true := by
    rw [jump]
    exact (img.2 ⟨324,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 324 else e.base+addr 293} := by
    rw [ht,i291,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump302 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 302 mem) (ht : t = step i302 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 324 else 304) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 304 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (20) = e.base + addr 324 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (20)) = true := by
    rw [jump]
    exact (img.2 ⟨324,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 324 else e.base+addr 304} := by
    rw [ht,i302,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump313 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 313 mem) (ht : t = step i313 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 324 else 315) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 315 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (9) = e.base + addr 324 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (9)) = true := by
    rw [jump]
    exact (img.2 ⟨324,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 324 else e.base+addr 315} := by
    rw [ht,i313,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump332 {e : Env} {s t : Cpu} {a : Args} {mem : Mem}
    (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 332 mem)
    (ht : t = step i332 s) : At e t 136 mem ∧ t.regs = s.regs := by
  have loc : s.rip + addr 5 + (-201) = e.base + addr 136 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 5 + (-201)) = true := by
    rw [loc];exact (img.2 ⟨136,by rw [bodySize];unfold lengthOf;decide⟩).1
  rw [ht,i332,step_jmp_rel (-201) h.live canon,loc]
  exact ⟨⟨h.live,rfl,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩



theorem i67Step {s : Cpu} (h : s.ms = none) :
    X86.step i67 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r10 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i67,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

theorem i67Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i67 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (0) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i67Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem i133Step {s : Cpu} (h : s.ms = none) :
    X86.step i133 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r9 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i133,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

theorem i133Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i133 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (0) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i133Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem i349Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

theorem i349Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i349Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem i4Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let b := step (i4 p) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rcx = s.regs.get .rcx >>> log2SlotsPerEpoch p := by
  intro b
  unfold b i4
  rw [step_shift_reg_nonzero .shr .q .rcx _ (show Live s from h) (by cases p <;> decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · cases p <;> simp [log2SlotsPerEpoch,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 3#8 = 3 from rfl]


theorem i4Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i4 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = s.regs.get .rcx >>> log2SlotsPerEpoch p ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,pc,mem,keep,df,fp,set⟩ := i4Step p h.live
  exact ⟨h.same (len := 4) live pc mem (fun g _ _ _ _ _ _ hg _ _ => keep g hg) df fp,set,keep⟩




theorem i79Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let b := step (i79 p) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rax = s.regs.get .rax <<< log2SlotsPerEpoch p := by
  intro b
  unfold b i79
  rw [step_shift_reg_nonzero .shl .q .rax _ (show Live s from h) (by cases p <;> decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · cases p <;> simp [log2SlotsPerEpoch,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 3#8 = 3 from rfl]


theorem i79Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i79 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax <<< log2SlotsPerEpoch p ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,pc,mem,keep,df,fp,set⟩ := i79Step p h.live
  exact ⟨h.same (len := 4) live pc mem (fun g hg _ _ _ _ _ _ _ _ => keep g hg) df fp,set,keep⟩




theorem i118Step {s : Cpu}  (h : s.ms = none) :
    let b := step i118 s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rax = s.regs.get .rax <<< 5 := by
  intro b
  unfold b i118
  rw [step_shift_reg_nonzero .shl .q .rax _ (show Live s from h) (by decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · simp [log2SlotsPerEpoch,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 3#8 = 3 from rfl]


theorem i118Write  {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i118 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax <<< 5 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,pc,mem,keep,df,fp,set⟩ := i118Step h.live
  exact ⟨h.same (len := 4) live pc mem (fun g hg _ _ _ _ _ _ _ _ => keep g hg) df fp,set,keep⟩




theorem i260Step {s : Cpu}  (h : s.ms = none) :
    let b := step i260 s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .r11 = s.regs.get .r11 <<< 5 := by
  intro b
  unfold b i260
  rw [step_shift_reg_nonzero .shl .q .r11 _ (show Live s from h) (by decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · simp [log2SlotsPerEpoch,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 3#8 = 3 from rfl]


theorem i260Write  {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i260 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = s.regs.get .r11 <<< 5 ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,pc,mem,keep,df,fp,set⟩ := i260Step h.live
  exact ⟨h.same (len := 4) live pc mem (fun g _ _ _ _ _ _ _ _ hg => keep g hg) df fp,set,keep⟩

def doneLog (e : Env) : Log := (e.base+addr 337,i337) :: (e.base+addr 345,i345) :: (e.base+addr 349,zeroStatus) :: (e.base+addr 351,returnInstr) :: []
def doneData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (a.out+8),8⟩ :: ⟨true,addr (a.out+16),8⟩ :: returnData e
def badLog (e : Env) : Log := (e.base+addr 370,i370) :: (e.base+addr 375,returnInstr) :: []
def invalidLog (e : Env) : Log := (e.base+addr 364,i364) :: (e.base+addr 369,returnInstr) :: []
def lateLog (e : Env) : Log := (e.base+addr 352,i352) :: (e.base+addr 357,returnInstr) :: []
def overLog (e : Env) : Log := (e.base+addr 358,i358) :: (e.base+addr 363,returnInstr) :: []
def advanceLog (e : Env) (tail : Log) := (e.base+addr 324,i324) :: (e.base+addr 328,i328) :: (e.base+addr 332,i332) :: tail
def advanceData (a : Args) (i : Nat) (xs : List DataAccess) := ⟨false,addr (cursor a i),8⟩ :: xs
def putLog (e : Env) (tail : Log) := (e.base+addr 315,i315) :: (e.base+addr 320,i320) :: advanceLog e tail
def putData (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨true,addr (cell a (used m a i)),8⟩ :: advanceData a i xs
def head3Log (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 304,i304) :: (e.base+addr 309,i309) :: (e.base+addr 313,i313) :: (if beacon m a i 24 = blockWord m a i 24 then putLog e tail else advanceLog e tail)
def head3Data (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+64),8⟩ :: ⟨false,addr (blockAt m a i+24),8⟩ ::
    (if beacon m a i 24 = blockWord m a i 24 then putData m a i xs else advanceData a i xs)
def head2Log (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 293,i293) :: (e.base+addr 298,i298) :: (e.base+addr 302,i302) :: (if beacon m a i 16 = blockWord m a i 16 then head3Log e m a i tail else advanceLog e tail)
def head2Data (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+56),8⟩ :: ⟨false,addr (blockAt m a i+16),8⟩ ::
    (if beacon m a i 16 = blockWord m a i 16 then head3Data m a i xs else advanceData a i xs)
def head1Log (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 282,i282) :: (e.base+addr 287,i287) :: (e.base+addr 291,i291) :: (if beacon m a i 8 = blockWord m a i 8 then head2Log e m a i tail else advanceLog e tail)
def head1Data (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+48),8⟩ :: ⟨false,addr (blockAt m a i+8),8⟩ ::
    (if beacon m a i 8 = blockWord m a i 8 then head2Data m a i xs else advanceData a i xs)
def head0Log (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 272,i272) :: (e.base+addr 277,i277) :: (e.base+addr 280,i280) :: (if beacon m a i 0 = blockWord m a i 0 then head1Log e m a i tail else advanceLog e tail)
def head0Data (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+40),8⟩ :: ⟨false,addr (blockAt m a i+0),8⟩ ::
    (if beacon m a i 0 = blockWord m a i 0 then head1Data m a i xs else advanceData a i xs)
def slotLog (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 209,i209) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (if slot m a i < a.slot.toNat then (e.base+addr 224,(i224 (shape a))) :: (e.base+addr 231,i231) :: (e.base+addr 234,i234) :: (if slot m a i+hist a < 2^64 then (e.base+addr 236,(i236 (shape a))) :: (e.base+addr 242,i242) :: (e.base+addr 245,i245) :: (e.base+addr 249,i249) :: (if slot m a i+hist a < a.slot.toNat then lateLog e else (e.base+addr 251,(i251 (shape a))) :: (e.base+addr 257,i257) :: (e.base+addr 260,i260) :: (e.base+addr 264,i264) :: head0Log e m a i tail) else overLog e) else lateLog e)
def slotData (e : Env) (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+24),8⟩ :: ⟨false,addr (a.state+48),8⟩ ::
    (if slot m a i < a.slot.toNat then (if slot m a i+hist a < 2^64 then ⟨false,addr (a.state+48),8⟩ :: (if slot m a i+hist a < a.slot.toNat then returnData e else head0Data m a i xs) else returnData e) else returnData e)
def test3Log (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 195,i195) :: (e.base+addr 203,i203) :: (e.base+addr 207,i207) :: (if left m a i 24 = right m a 24 then slotLog e m a i tail else advanceLog e tail)
def test3Data (e : Env) (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+144),8⟩ :: ⟨false,addr (rootAt a+24),8⟩ ::
    (if left m a i 24 = right m a 24 then slotData e m a i xs else advanceData a i xs)
def test2Log (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 177,i177) :: (e.base+addr 185,i185) :: (e.base+addr 189,i189) :: (if left m a i 16 = right m a 16 then test3Log e m a i tail else advanceLog e tail)
def test2Data (e : Env) (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+136),8⟩ :: ⟨false,addr (rootAt a+16),8⟩ ::
    (if left m a i 16 = right m a 16 then test3Data e m a i xs else advanceData a i xs)
def test1Log (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 159,i159) :: (e.base+addr 167,i167) :: (e.base+addr 171,i171) :: (if left m a i 8 = right m a 8 then test2Log e m a i tail else advanceLog e tail)
def test1Data (e : Env) (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+128),8⟩ :: ⟨false,addr (rootAt a+8),8⟩ ::
    (if left m a i 8 = right m a 8 then test2Data e m a i xs else advanceData a i xs)
def test0Log (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 145,i145) :: (e.base+addr 150,i150) :: (e.base+addr 153,i153) :: (if left m a i 0 = right m a 0 then test1Log e m a i tail else advanceLog e tail)
def test0Data (e : Env) (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+120),8⟩ :: ⟨false,addr (rootAt a+0),8⟩ ::
    (if left m a i 0 = right m a 0 then test1Data e m a i xs else advanceData a i xs)

def loopLog (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → Log
  | 0 => (e.base+addr 136,i136) :: (e.base+addr 139,i139) :: doneLog e
  | n+1 => (e.base+addr 136,i136) :: (e.base+addr 139,i139) :: test0Log e m a i (loopLog e m a (i+1) n)
def loopData (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => doneData e a
  | n+1 => test0Data e m a i (loopData e m a (i+1) n)
def rootLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 79,(i79 (shape a))) :: (e.base+addr 83,i83) :: (e.base+addr 87,i87) :: (if first a < a.slot.toNat then
    (e.base+addr 93,(i93 (shape a))) :: (e.base+addr 100,i100) :: (e.base+addr 103,i103) :: (if first a+hist a < 2^64 then (e.base+addr 109,(i109 (shape a))) :: (e.base+addr 115,i115) :: (e.base+addr 118,i118) :: (e.base+addr 122,i122) :: (e.base+addr 130,i130) :: (e.base+addr 133,i133) :: loopLog e m a 0 a.count
      else overLog e) else lateLog e)
def rootData (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.state+48),8⟩ :: (if first a < a.slot.toNat then
    (if first a+hist a < 2^64 then ⟨false,addr (headAt a),8⟩ :: loopData e m a 0 a.count
      else returnData e) else returnData e)
def roomLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 67,i67) :: (e.base+addr 70,i70) :: (e.base+addr 73,i73) :: (if a.count = 0 then doneLog e else rootLog e m a)
def roomData (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  if a.count = 0 then doneData e a else rootData e m a
def selectedLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 46,i46) :: (e.base+addr 50,i50) :: (e.base+addr 58,i58) :: (e.base+addr 61,i61) :: (if a.room < need a then badLog e else roomLog e m a)
def selectedData (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (headAt a+8),8⟩ :: ⟨false,addr a.out,8⟩ ::
    (if a.room < need a then returnData e else roomData e m a)
def olderLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 23,i23) :: (if current a < a.query.toNat then invalidLog e else
    (e.base+addr 29,i29) :: (e.base+addr 33,i33) :: (e.base+addr 36,i36) :: (if a.query.toNat = prev a then (e.base+addr 42,i42) :: selectedLog e m a else invalidLog e))
def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 4,(i4 (shape a))) :: (e.base+addr 8,i8) :: (e.base+addr 11,(i11 (shape a))) :: (e.base+addr 18,i18) :: (e.base+addr 21,i21) :: (if a.query.toNat = current a then selectedLog e m a else olderLog e m a)
def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.state+48),8⟩ :: ⟨false,addr a.epoch,8⟩ ::
    (if a.query.toNat = prev a ∨ a.query.toNat = current a then selectedData e m a else returnData e)

structure Loop (m : Memory) (a : Args) (i : Nat) (s : Cpu) : Prop where
  src : s.regs.get .rdi = addr a.state
  dst : s.regs.get .rdx = addr a.out
  count : s.regs.get .rsi = addr a.count
  cur : s.regs.get .r8 = addr (pos a i)
  idx : s.regs.get .r9 = addr i
  root : s.regs.get .rcx = addr (rootAt a)
  num : s.regs.get .r10 = addr (used m a i)

theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a)
    {mem : Mem} (img337 : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a a.count mem.read)
    (s337 : Cpu) (H337 : At e s337 337 mem) (dest : s337.regs.get .rdx = addr a.out)
    (num : s337.regs.get .r10 = addr (used m a a.count)) :
    Runs e m a s337 (doneLog e) (doneData e a) := by
  have hb := he.bounds
  have room : 24+8*a.count ≤ a.room := cap
  have hu := usedBound m a a.count
  rw [← H337.memory] at img337 h
  obtain ⟨s345,eq337⟩ : ∃ t, t = step i337 s337 := ⟨_,rfl⟩
  have loc337 : s337.regs.get .rdx + addr (8) = addr (a.out+8) := by rw [dest,← BitVec.ofNat_add]
  have obs337 : accessOf i337 s337 = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i337,Ea.addr,Ea.offset] <;> simpa [addr] using loc337
  have regs337 : s345.regs = s337.regs := by rw [eq337,i337Step H337.live];rfl
  have H345 : At e s345 345 s345.mem := by
    rw [eq337,i337Step H337.live]
    exact ⟨H337.live,by rw [Cpu.setRip_rip,H337.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H337.regs,H337.direction,H337.fp⟩
  have mem337 : s345.mem = s337.mem.writeSize .q (addr (a.out+8)) (addr (24)) := by
    rw [eq337,i337Step H337.live,loc337] <;> rfl
  obtain ⟨img345,w337⟩ := write ha img337 (a.out+8) (24) (by unfold Fits;omega)
    (by decide) (by intro q hq;refine ⟨⟨ok,cap,good⟩,?_⟩;unfold Within at *;omega)
  rw [← mem337] at img345 w337
  obtain ⟨s349,eq345⟩ : ∃ t, t = step i345 s345 := ⟨_,rfl⟩
  have loc345 : s345.regs.get .rdx + addr (16) = addr (a.out+16) := by rw [regs337,dest,← BitVec.ofNat_add]
  have obs345 : accessOf i345 s345 = [⟨true,addr (a.out+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i345,Ea.addr,Ea.offset] <;> simpa [addr] using loc345
  have val345 : s345.regs.get .r10 = addr (used m a a.count) := by rw [regs337,num]
  have regs345 : s349.regs = s345.regs := by rw [eq345,i345Step H345.live];rfl
  have H349 : At e s349 349 s349.mem := by
    rw [eq345,i345Step H345.live]
    exact ⟨H345.live,by rw [Cpu.setRip_rip,H345.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H345.regs,H345.direction,H345.fp⟩
  have mem345 : s349.mem = s345.mem.writeSize .q (addr (a.out+16)) (addr (used m a a.count)) := by
    rw [eq345,i345Step H345.live,loc345,val345] <;> rfl
  obtain ⟨img349,w345⟩ := write ha img345 (a.out+16) (used m a a.count) (by unfold Fits;omega)
    (by omega) (by intro q hq;refine ⟨⟨ok,cap,good⟩,?_⟩;unfold Within at *;omega)
  rw [← mem345] at img349 w345
  obtain ⟨s351,eq349⟩ : ∃ t, t = step zeroStatus s349 := ⟨_,rfl⟩
  obtain ⟨H351,set349,keep349⟩ := i349Write H349 eq349
  have rest := done he ha 351 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H351 img349 (by rw [set349];exact h.finish he ok cap good w337 w345)
  have run349 := prepend ha H349 img349 (op := zeroStatus) (by cases shape a <;> decide) (by cases shape a <;> decide) eq349 rfl rfl rfl (items := []) rfl rest
  have run345 := prepend ha H345 img345 (op := i345) (by cases shape a <;> decide) (by cases shape a <;> decide) eq345 rfl rfl rfl obs345 run349
  have run337 := prepend ha H337 img337 (op := i337) (by cases shape a <;> decide) (by cases shape a <;> decide) eq337 rfl rfl rfl obs337 run345
  exact run337

theorem advance {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (_ok : Recent a) (cap : need a ≤ a.room) (_good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 136 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a (i+1) mem.read)
    (s324 : Cpu) (H324 : At e s324 324 mem)
    (src : s324.regs.get .rdi = addr a.state) (dst : s324.regs.get .rdx = addr a.out)
    (count : s324.regs.get .rsi = addr a.count) (cur : s324.regs.get .r8 = addr (pos a i))
    (idx : s324.regs.get .r9 = addr i) (root : s324.regs.get .rcx = addr (rootAt a))
    (num : s324.regs.get .r10 = addr (used m a (i+1))) :
    Runs e m a s324 (advanceLog e tail) (advanceData a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  obtain ⟨s328,eq324⟩ : ∃ t, t = step i324 s324 := ⟨_,rfl⟩
  obtain ⟨H328,set324,keep324⟩ := i324Write H324 eq324
  obtain ⟨s332,eq328⟩ : ∃ t, t = step i328 s328 := ⟨_,rfl⟩
  obtain ⟨H332,set328,keep328⟩ := i328Write H328 eq328
  obtain ⟨s337,eq332⟩ : ∃ t, t = step i332 s332 := ⟨_,rfl⟩
  obtain ⟨H337,regs332⟩ := jump332 img H332 eq332
  have loc324 : s324.regs.get .rdi + s324.regs.get .r8 = addr (cursor a i) := by
    rw [src,cur,← BitVec.ofNat_add];rfl
  have obs324 : accessOf i324 s324 = [⟨false,addr (cursor a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i324,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc324
  have next : s337.regs.get .r8 = addr (pos a (i+1)) := by
    rw [regs332,keep328 _ (by decide),set324,loc324,H324.memory,
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      h.next he cap hi,cur,← BitVec.ofNat_add,hc.2.2]
  have inc : s337.regs.get .r9 = addr (i+1) := by
    rw [regs332,set328,keep324 _ (by decide),idx];unfold addr;rw [BitVec.ofNat_add];rfl
  have rest := cont _ img h _ H337 ⟨by rw [regs332,keep328 .rdi (by decide),keep324 .rdi (by decide),src],by rw [regs332,keep328 .rdx (by decide),keep324 .rdx (by decide),dst],by rw [regs332,keep328 .rsi (by decide),keep324 .rsi (by decide),count],next,inc,by rw [regs332,keep328 .rcx (by decide),keep324 .rcx (by decide),root],by rw [regs332,keep328 .r10 (by decide),keep324 .r10 (by decide),num]⟩
  have run332 := prepend ha H332 (by rw [H332.memory];exact img) (op := i332) (by cases shape a <;> decide) (by cases shape a <;> decide) eq332 rfl rfl rfl (items := []) rfl rest
  have run328 := prepend ha H328 (by rw [H328.memory];exact img) (op := i328) (by cases shape a <;> decide) (by cases shape a <;> decide) eq328 rfl rfl rfl (items := []) rfl run332
  have run324 := prepend ha H324 (by rw [H324.memory];exact img) (op := i324) (by cases shape a <;> decide) (by cases shape a <;> decide) eq324 rfl rfl rfl obs324 run328
  exact run324

theorem emit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 136 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s315 : Cpu) (H315 : At e s315 315 mem) (l : Loop m a i s315)
    (yes : selected m a i = true) (valid : available m a i) :
    Runs e m a s315 (putLog e tail) (putData m a i xs) := by
  have hb := he.bounds
  have hn := usedBound m a i
  have hc := he.range hi
  have ps : pos a i < 2^64 := by unfold cursor at hc;omega
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨s320,eq315⟩ : ∃ t, t = step i315 s315 := ⟨_,rfl⟩
  have loc315 : s315.regs.get .rdx + s315.regs.get .r10 * 8 + addr 24 = addr (cell a (used m a i)) := by
    rw [l.dst,l.num,show cell a (used m a i) = a.out+used m a i*8+24 by unfold cell;omega]
    unfold addr;rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul];rfl
  have obs315 : accessOf i315 s315 = [⟨true,addr (cell a (used m a i)),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i315,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    <;> simpa [addr] using loc315
  have regs315 : s320.regs = s315.regs := by rw [eq315,i315Step H315.live];rfl
  have H320 : At e s320 320 s320.mem := by
    rw [eq315,i315Step H315.live]
    exact ⟨H315.live,by rw [Cpu.setRip_rip,H315.pc,BitVec.add_assoc];rfl,rfl,H315.regs,H315.direction,H315.fp⟩
  have mem315 : s320.mem = mem.writeSize .q (addr (cell a (used m a i))) (addr (pos a i)) := by
    rw [eq315,i315Step H315.live,loc315,l.cur,← H315.memory] <;> rfl
  obtain ⟨img320,w315⟩ := write ha img (cell a (used m a i)) (pos a i) (by unfold Fits cell;omega)
    ps (fun _ hq => writableCell (m := m) ok good cap hi hq)
  rw [← mem315] at img320 w315
  obtain ⟨s324,eq320⟩ : ∃ t, t = step i320 s320 := ⟨_,rfl⟩
  obtain ⟨H324,set320,keep320⟩ := i320Write H320 eq320
  have num : s324.regs.get .r10 = addr (used m a (i+1)) := by
    rw [set320,regs315,l.num,usedNext yes];unfold addr;rw [BitVec.ofNat_add];rfl
  have rest := advance he ha ok cap good hi cont img320 (h.push he cap hi yes valid w315) _ H324
    (by rw [keep320 .rdi (by decide),regs315,l.src])
    (by rw [keep320 .rdx (by decide),regs315,l.dst])
    (by rw [keep320 .rsi (by decide),regs315,l.count])
    (by rw [keep320 .r8 (by decide),regs315,l.cur])
    (by rw [keep320 .r9 (by decide),regs315,l.idx])
    (by rw [keep320 .rcx (by decide),regs315,l.root]) num
  have run320 := prepend ha H320 img320 (op := i320) (by cases shape a <;> decide) (by cases shape a <;> decide) eq320 rfl rfl rfl (items := []) rfl rest
  have run315 := prepend ha H315 (by rw [H315.memory];exact img) (op := i315) (by cases shape a <;> decide) (by cases shape a <;> decide) eq315 rfl rfl rfl obs315 run320
  exact run315

theorem word3 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 136 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s304 : Cpu) (H304 : At e s304 304 mem) (l : Loop m a i s304)
    (block : s304.regs.get .r11 = addr (blockAt m a i)) (yes : targetMatch m a i = true)
    (valid : available m a i) (w0 : beacon m a i 0 = blockWord m a i 0) (w1 : beacon m a i 8 = blockWord m a i 8) (w2 : beacon m a i 16 = blockWord m a i 16) :
    Runs e m a s304 (head3Log e m a i tail) (head3Data m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := blockRange he i
  have pair := h.headFields he cap hi 24 (by decide)
  obtain ⟨s309,eq304⟩ : ∃ t, t = step i304 s304 := ⟨_,rfl⟩
  obtain ⟨H309,set304,keep304⟩ := i304Write H304 eq304
  obtain ⟨s313,eq309⟩ : ∃ t, t = step i309 s309 := ⟨_,rfl⟩
  obtain ⟨H313,regs309,flags309⟩ := i309Write H309 eq309
  obtain ⟨s315,eq313⟩ : ∃ t, t = step i313 s313 := ⟨_,rfl⟩
  have loc304 : s304.regs.get .rdi + s304.regs.get .r8 + addr 64 = addr (cursor a i+64) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have loc309 : s309.regs.get .r11 + addr 24 = addr (blockAt m a i+24) := by
    rw [keep304 _ (by decide),block,← BitVec.ofNat_add]
  have obs304 : accessOf i304 s304 = [⟨false,addr (cursor a i+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i304,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc304
  have obs309 : accessOf i309 s309 = [⟨false,addr (blockAt m a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i309,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc309
  have cmp : Cc.eval .ne s313.flags = decide (¬(beacon m a i 24 = blockWord m a i 24)) := by
    rw [flags309];simp only [Cpu.setFlags,neFlag,set304,loc304,loc309,H304.memory,H309.memory]
    rw [readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show u64At mem.read (cursor a i+64) = beacon m a i 24 from pair.1,pair.2]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show beacon m a i 24 < 2^64 from GetCurrentEpoch.u64At_lt ..),
      Nat.mod_eq_of_lt (show blockWord m a i 24 < 2^64 from GetCurrentEpoch.u64At_lt ..),decide_not]
  obtain ⟨H315,regs313⟩ := jump313 ha img H313 eq313 _ cmp
  simp only [ite_not] at H315
  have keep : Loop m a i s315 := ⟨by rw [regs313,regs309,keep304 .rdi (by decide),l.src],by rw [regs313,regs309,keep304 .rdx (by decide),l.dst],by rw [regs313,regs309,keep304 .rsi (by decide),l.count],by rw [regs313,regs309,keep304 .r8 (by decide),l.cur],by rw [regs313,regs309,keep304 .r9 (by decide),l.idx],by rw [regs313,regs309,keep304 .rcx (by decide),l.root],by rw [regs313,regs309,keep304 .r10 (by decide),l.num]⟩
  have rest : Runs e m a s315 (if beacon m a i 24 = blockWord m a i 24 then putLog e tail else advanceLog e tail)
      (if beacon m a i 24 = blockWord m a i 24 then putData m a i xs else advanceData a i xs) := by
    by_cases eq : beacon m a i 24 = blockWord m a i 24
    · simp only [ite_eq_left eq] at H315 ⊢
      exact emit he ha ok cap good hi cont img h _ H315 keep (by simp [selected,yes,headMatch,w0,w1,w2,eq]) valid
    · simp only [ite_eq_right eq] at H315 ⊢
      have miss : headMatch m a i = false := by simp [headMatch,eq]
      have no : selected m a i = false := by simp [selected,miss]
      exact advance he ha ok cap good hi cont img (h.skip no (fun _ => valid)) _ H315
        keep.src keep.dst keep.count keep.cur keep.idx keep.root (by rw [usedSame no,keep.num])
  have run313 := prepend ha H313 (by rw [H313.memory];exact img) (op := i313) (by cases shape a <;> decide) (by cases shape a <;> decide) eq313 rfl rfl rfl (items := []) rfl rest
  have run309 := prepend ha H309 (by rw [H309.memory];exact img) (op := i309) (by cases shape a <;> decide) (by cases shape a <;> decide) eq309 rfl rfl rfl obs309 run313
  have run304 := prepend ha H304 (by rw [H304.memory];exact img) (op := i304) (by cases shape a <;> decide) (by cases shape a <;> decide) eq304 rfl rfl rfl obs304 run309
  exact run304

theorem word2 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 136 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s293 : Cpu) (H293 : At e s293 293 mem) (l : Loop m a i s293)
    (block : s293.regs.get .r11 = addr (blockAt m a i)) (yes : targetMatch m a i = true)
    (valid : available m a i) (w0 : beacon m a i 0 = blockWord m a i 0) (w1 : beacon m a i 8 = blockWord m a i 8) :
    Runs e m a s293 (head2Log e m a i tail) (head2Data m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := blockRange he i
  have pair := h.headFields he cap hi 16 (by decide)
  obtain ⟨s298,eq293⟩ : ∃ t, t = step i293 s293 := ⟨_,rfl⟩
  obtain ⟨H298,set293,keep293⟩ := i293Write H293 eq293
  obtain ⟨s302,eq298⟩ : ∃ t, t = step i298 s298 := ⟨_,rfl⟩
  obtain ⟨H302,regs298,flags298⟩ := i298Write H298 eq298
  obtain ⟨s304,eq302⟩ : ∃ t, t = step i302 s302 := ⟨_,rfl⟩
  have loc293 : s293.regs.get .rdi + s293.regs.get .r8 + addr 56 = addr (cursor a i+56) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have loc298 : s298.regs.get .r11 + addr 16 = addr (blockAt m a i+16) := by
    rw [keep293 _ (by decide),block,← BitVec.ofNat_add]
  have obs293 : accessOf i293 s293 = [⟨false,addr (cursor a i+56),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i293,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc293
  have obs298 : accessOf i298 s298 = [⟨false,addr (blockAt m a i+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i298,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc298
  have cmp : Cc.eval .ne s302.flags = decide (¬(beacon m a i 16 = blockWord m a i 16)) := by
    rw [flags298];simp only [Cpu.setFlags,neFlag,set293,loc293,loc298,H293.memory,H298.memory]
    rw [readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show u64At mem.read (cursor a i+56) = beacon m a i 16 from pair.1,pair.2]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show beacon m a i 16 < 2^64 from GetCurrentEpoch.u64At_lt ..),
      Nat.mod_eq_of_lt (show blockWord m a i 16 < 2^64 from GetCurrentEpoch.u64At_lt ..),decide_not]
  obtain ⟨H304,regs302⟩ := jump302 ha img H302 eq302 _ cmp
  simp only [ite_not] at H304
  have keep : Loop m a i s304 := ⟨by rw [regs302,regs298,keep293 .rdi (by decide),l.src],by rw [regs302,regs298,keep293 .rdx (by decide),l.dst],by rw [regs302,regs298,keep293 .rsi (by decide),l.count],by rw [regs302,regs298,keep293 .r8 (by decide),l.cur],by rw [regs302,regs298,keep293 .r9 (by decide),l.idx],by rw [regs302,regs298,keep293 .rcx (by decide),l.root],by rw [regs302,regs298,keep293 .r10 (by decide),l.num]⟩
  have rest : Runs e m a s304 (if beacon m a i 16 = blockWord m a i 16 then head3Log e m a i tail else advanceLog e tail)
      (if beacon m a i 16 = blockWord m a i 16 then head3Data m a i xs else advanceData a i xs) := by
    by_cases eq : beacon m a i 16 = blockWord m a i 16
    · simp only [ite_eq_left eq] at H304 ⊢
      exact word3 he ha ok cap good hi cont img h _ H304 keep (by rw [regs302,regs298,keep293 _ (by decide),block]) yes valid w0 w1 eq
    · simp only [ite_eq_right eq] at H304 ⊢
      have miss : headMatch m a i = false := by simp [headMatch,eq]
      have no : selected m a i = false := by simp [selected,miss]
      exact advance he ha ok cap good hi cont img (h.skip no (fun _ => valid)) _ H304
        keep.src keep.dst keep.count keep.cur keep.idx keep.root (by rw [usedSame no,keep.num])
  have run302 := prepend ha H302 (by rw [H302.memory];exact img) (op := i302) (by cases shape a <;> decide) (by cases shape a <;> decide) eq302 rfl rfl rfl (items := []) rfl rest
  have run298 := prepend ha H298 (by rw [H298.memory];exact img) (op := i298) (by cases shape a <;> decide) (by cases shape a <;> decide) eq298 rfl rfl rfl obs298 run302
  have run293 := prepend ha H293 (by rw [H293.memory];exact img) (op := i293) (by cases shape a <;> decide) (by cases shape a <;> decide) eq293 rfl rfl rfl obs293 run298
  exact run293

theorem word1 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 136 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s282 : Cpu) (H282 : At e s282 282 mem) (l : Loop m a i s282)
    (block : s282.regs.get .r11 = addr (blockAt m a i)) (yes : targetMatch m a i = true)
    (valid : available m a i) (w0 : beacon m a i 0 = blockWord m a i 0) :
    Runs e m a s282 (head1Log e m a i tail) (head1Data m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := blockRange he i
  have pair := h.headFields he cap hi 8 (by decide)
  obtain ⟨s287,eq282⟩ : ∃ t, t = step i282 s282 := ⟨_,rfl⟩
  obtain ⟨H287,set282,keep282⟩ := i282Write H282 eq282
  obtain ⟨s291,eq287⟩ : ∃ t, t = step i287 s287 := ⟨_,rfl⟩
  obtain ⟨H291,regs287,flags287⟩ := i287Write H287 eq287
  obtain ⟨s293,eq291⟩ : ∃ t, t = step i291 s291 := ⟨_,rfl⟩
  have loc282 : s282.regs.get .rdi + s282.regs.get .r8 + addr 48 = addr (cursor a i+48) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have loc287 : s287.regs.get .r11 + addr 8 = addr (blockAt m a i+8) := by
    rw [keep282 _ (by decide),block,← BitVec.ofNat_add]
  have obs282 : accessOf i282 s282 = [⟨false,addr (cursor a i+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i282,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc282
  have obs287 : accessOf i287 s287 = [⟨false,addr (blockAt m a i+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i287,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc287
  have cmp : Cc.eval .ne s291.flags = decide (¬(beacon m a i 8 = blockWord m a i 8)) := by
    rw [flags287];simp only [Cpu.setFlags,neFlag,set282,loc282,loc287,H282.memory,H287.memory]
    rw [readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show u64At mem.read (cursor a i+48) = beacon m a i 8 from pair.1,pair.2]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show beacon m a i 8 < 2^64 from GetCurrentEpoch.u64At_lt ..),
      Nat.mod_eq_of_lt (show blockWord m a i 8 < 2^64 from GetCurrentEpoch.u64At_lt ..),decide_not]
  obtain ⟨H293,regs291⟩ := jump291 ha img H291 eq291 _ cmp
  simp only [ite_not] at H293
  have keep : Loop m a i s293 := ⟨by rw [regs291,regs287,keep282 .rdi (by decide),l.src],by rw [regs291,regs287,keep282 .rdx (by decide),l.dst],by rw [regs291,regs287,keep282 .rsi (by decide),l.count],by rw [regs291,regs287,keep282 .r8 (by decide),l.cur],by rw [regs291,regs287,keep282 .r9 (by decide),l.idx],by rw [regs291,regs287,keep282 .rcx (by decide),l.root],by rw [regs291,regs287,keep282 .r10 (by decide),l.num]⟩
  have rest : Runs e m a s293 (if beacon m a i 8 = blockWord m a i 8 then head2Log e m a i tail else advanceLog e tail)
      (if beacon m a i 8 = blockWord m a i 8 then head2Data m a i xs else advanceData a i xs) := by
    by_cases eq : beacon m a i 8 = blockWord m a i 8
    · simp only [ite_eq_left eq] at H293 ⊢
      exact word2 he ha ok cap good hi cont img h _ H293 keep (by rw [regs291,regs287,keep282 _ (by decide),block]) yes valid w0 eq
    · simp only [ite_eq_right eq] at H293 ⊢
      have miss : headMatch m a i = false := by simp [headMatch,eq]
      have no : selected m a i = false := by simp [selected,miss]
      exact advance he ha ok cap good hi cont img (h.skip no (fun _ => valid)) _ H293
        keep.src keep.dst keep.count keep.cur keep.idx keep.root (by rw [usedSame no,keep.num])
  have run291 := prepend ha H291 (by rw [H291.memory];exact img) (op := i291) (by cases shape a <;> decide) (by cases shape a <;> decide) eq291 rfl rfl rfl (items := []) rfl rest
  have run287 := prepend ha H287 (by rw [H287.memory];exact img) (op := i287) (by cases shape a <;> decide) (by cases shape a <;> decide) eq287 rfl rfl rfl obs287 run291
  have run282 := prepend ha H282 (by rw [H282.memory];exact img) (op := i282) (by cases shape a <;> decide) (by cases shape a <;> decide) eq282 rfl rfl rfl obs282 run287
  exact run282

theorem word0 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 136 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s272 : Cpu) (H272 : At e s272 272 mem) (l : Loop m a i s272)
    (block : s272.regs.get .r11 = addr (blockAt m a i)) (yes : targetMatch m a i = true)
    (valid : available m a i)  :
    Runs e m a s272 (head0Log e m a i tail) (head0Data m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := blockRange he i
  have pair := h.headFields he cap hi 0 (by decide)
  obtain ⟨s277,eq272⟩ : ∃ t, t = step i272 s272 := ⟨_,rfl⟩
  obtain ⟨H277,set272,keep272⟩ := i272Write H272 eq272
  obtain ⟨s280,eq277⟩ : ∃ t, t = step i277 s277 := ⟨_,rfl⟩
  obtain ⟨H280,regs277,flags277⟩ := i277Write H277 eq277
  obtain ⟨s282,eq280⟩ : ∃ t, t = step i280 s280 := ⟨_,rfl⟩
  have loc272 : s272.regs.get .rdi + s272.regs.get .r8 + addr 40 = addr (cursor a i+40) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have loc277 : s277.regs.get .r11 = addr (blockAt m a i+0) := by
    rw [keep272 _ (by decide),block,Nat.add_zero]
  have obs272 : accessOf i272 s272 = [⟨false,addr (cursor a i+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i272,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc272
  have obs277 : accessOf i277 s277 = [⟨false,addr (blockAt m a i+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i277,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc277
  have cmp : Cc.eval .ne s280.flags = decide (¬(beacon m a i 0 = blockWord m a i 0)) := by
    rw [flags277];simp only [Cpu.setFlags,neFlag,set272,loc272,loc277,H272.memory,H277.memory]
    rw [readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show u64At mem.read (cursor a i+40) = beacon m a i 0 from pair.1,pair.2]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show beacon m a i 0 < 2^64 from GetCurrentEpoch.u64At_lt ..),
      Nat.mod_eq_of_lt (show blockWord m a i 0 < 2^64 from GetCurrentEpoch.u64At_lt ..),decide_not]
  obtain ⟨H282,regs280⟩ := jump280 ha img H280 eq280 _ cmp
  simp only [ite_not] at H282
  have keep : Loop m a i s282 := ⟨by rw [regs280,regs277,keep272 .rdi (by decide),l.src],by rw [regs280,regs277,keep272 .rdx (by decide),l.dst],by rw [regs280,regs277,keep272 .rsi (by decide),l.count],by rw [regs280,regs277,keep272 .r8 (by decide),l.cur],by rw [regs280,regs277,keep272 .r9 (by decide),l.idx],by rw [regs280,regs277,keep272 .rcx (by decide),l.root],by rw [regs280,regs277,keep272 .r10 (by decide),l.num]⟩
  have rest : Runs e m a s282 (if beacon m a i 0 = blockWord m a i 0 then head1Log e m a i tail else advanceLog e tail)
      (if beacon m a i 0 = blockWord m a i 0 then head1Data m a i xs else advanceData a i xs) := by
    by_cases eq : beacon m a i 0 = blockWord m a i 0
    · simp only [ite_eq_left eq] at H282 ⊢
      exact word1 he ha ok cap good hi cont img h _ H282 keep (by rw [regs280,regs277,keep272 _ (by decide),block]) yes valid  eq
    · simp only [ite_eq_right eq] at H282 ⊢
      have miss : headMatch m a i = false := by simp [headMatch,eq]
      have no : selected m a i = false := by simp [selected,miss]
      exact advance he ha ok cap good hi cont img (h.skip no (fun _ => valid)) _ H282
        keep.src keep.dst keep.count keep.cur keep.idx keep.root (by rw [usedSame no,keep.num])
  have run280 := prepend ha H280 (by rw [H280.memory];exact img) (op := i280) (by cases shape a <;> decide) (by cases shape a <;> decide) eq280 rfl rfl rfl (items := []) rfl rest
  have run277 := prepend ha H277 (by rw [H277.memory];exact img) (op := i277) (by cases shape a <;> decide) (by cases shape a <;> decide) eq277 rfl rfl rfl obs277 run280
  have run272 := prepend ha H272 (by rw [H272.memory];exact img) (op := i272) (by cases shape a <;> decide) (by cases shape a <;> decide) eq272 rfl rfl rfl obs272 run277
  exact run272

theorem atSlot {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 136 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s209 : Cpu) (H209 : At e s209 209 mem) (l : Loop m a i s209)
    (yes : targetMatch m a i = true) :
    Runs e m a s209 (slotLog e m a i tail) (slotData e m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hsize := sizes a
  have hs := a.slot.toNat_lt
  have ht := slotLt m a i
  obtain ⟨s214,eq209⟩ : ∃ t, t = step i209 s209 := ⟨_,rfl⟩
  obtain ⟨H214,set209,keep209⟩ := i209Write H209 eq209
  obtain ⟨s218,eq214⟩ : ∃ t, t = step i214 s214 := ⟨_,rfl⟩
  obtain ⟨H218,regs214,flags214⟩ := i214Write H214 eq214
  have loc209 : s209.regs.get .rdi + s209.regs.get .r8 + addr 24 = addr (cursor a i+24) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have at214 : s214.regs.get .rax = addr (slot m a i) := by
    rw [set209,loc209,H209.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      h.read he cap (by omega) (by omega) (by omega)];rfl
  have obs209 : accessOf i209 s209 = [⟨false,addr (cursor a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i209,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc209
  have loc214 : s214.regs.get .rdi + addr 48 = addr (a.state+48) := by
    rw [keep209 .rdi (by decide),l.src,← BitVec.ofNat_add]
  have state214 : s214.mem.readSize .q (s214.regs.get .rdi + addr 48) = addr a.slot.toNat := by
    rw [loc214,H214.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      h.read he cap (by omega) (by omega) (by omega),he.slotEq]
  have obs214 : accessOf i214 s214 = [⟨false,addr (a.state+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i214,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc214
  obtain ⟨s224,eq218⟩ : ∃ t, t = step i218 s218 := ⟨_,rfl⟩
  have test : Cc.eval .ae s218.flags = decide (¬(slot m a i < a.slot.toNat)) := by
    rw [flags214]
    apply Bool.eq_iff_iff.mpr
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,at214,state214,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ht),Nat.mod_eq_of_lt (hs),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  obtain ⟨H224,regs218⟩ := jump218 ha img H218 eq218 _ test
  simp only [ite_not] at H224
  have rest : Runs e m a s224 (if slot m a i < a.slot.toNat then (e.base+addr 224,(i224 (shape a))) :: (e.base+addr 231,i231) :: (e.base+addr 234,i234) :: (if slot m a i+hist a < 2^64 then (e.base+addr 236,(i236 (shape a))) :: (e.base+addr 242,i242) :: (e.base+addr 245,i245) :: (e.base+addr 249,i249) :: (if slot m a i+hist a < a.slot.toNat then lateLog e else (e.base+addr 251,(i251 (shape a))) :: (e.base+addr 257,i257) :: (e.base+addr 260,i260) :: (e.base+addr 264,i264) :: head0Log e m a i tail) else overLog e) else lateLog e)
      (if slot m a i < a.slot.toNat then (if slot m a i+hist a < 2^64 then ⟨false,addr (a.state+48),8⟩ :: (if slot m a i+hist a < a.slot.toNat then returnData e else head0Data m a i xs) else returnData e) else returnData e) := by
    by_cases early : slot m a i < a.slot.toNat
    case neg =>
      simp only [ite_eq_right early] at H224 ⊢
      let s352 := s224
      have H352 : At e s352 352 mem := H224
      obtain ⟨s357,eq352⟩ : ∃ t, t = step i352 s352 := ⟨_,rfl⟩
      obtain ⟨H357,set352,keep352⟩ := i352Write H352 eq352
      have rest := done he ha 357 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H357 img (by rw [set352];exact h.abort he ok cap good hi yes (.inl ⟨rfl,.inl (by omega)⟩))
      have run352 := prepend ha H352 (by rw [H352.memory];exact img) (op := i352) (by cases shape a <;> decide) (by cases shape a <;> decide) eq352 rfl rfl rfl (items := []) rfl rest
      exact run352
    simp only [ite_eq_left early] at H224 ⊢
    obtain ⟨s231,eq224⟩ : ∃ t, t = step (i224 (shape a)) s224 := ⟨_,rfl⟩
    obtain ⟨H231,set224,keep224⟩ := i224Write (shape a) H224 eq224
    obtain ⟨s234,eq231⟩ : ∃ t, t = step i231 s231 := ⟨_,rfl⟩
    obtain ⟨H234,regs231,flags231⟩ := i231Write H231 eq231
    have threshold : s231.regs.get .r11 = addr (2^64-hist a) := set224
    have at231 : s231.regs.get .rax = addr (slot m a i) := by rw [keep224 .rax (by decide),regs218,regs214,at214]
    obtain ⟨s236,eq234⟩ : ∃ t, t = step i234 s234 := ⟨_,rfl⟩
    have test : Cc.eval .ae s234.flags = decide (¬(slot m a i < 2^64-hist a)) := by
      rw [flags231]
      apply Bool.eq_iff_iff.mpr
      simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,at231,threshold,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (ht),Nat.mod_eq_of_lt (show 2^64-hist a < 2^64 by omega),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    obtain ⟨H236,regs234⟩ := jump234 ha img H234 eq234 _ test
    simp only [ite_not] at H236
    simp only [show (slot m a i < 2^64-hist a) ↔ (slot m a i+hist a < 2^64) by omega] at H236
    have rest : Runs e m a s236 (if slot m a i+hist a < 2^64 then (e.base+addr 236,(i236 (shape a))) :: (e.base+addr 242,i242) :: (e.base+addr 245,i245) :: (e.base+addr 249,i249) :: (if slot m a i+hist a < a.slot.toNat then lateLog e else (e.base+addr 251,(i251 (shape a))) :: (e.base+addr 257,i257) :: (e.base+addr 260,i260) :: (e.base+addr 264,i264) :: head0Log e m a i tail) else overLog e) (if slot m a i+hist a < 2^64 then ⟨false,addr (a.state+48),8⟩ :: (if slot m a i+hist a < a.slot.toNat then returnData e else head0Data m a i xs) else returnData e) := by
      by_cases safe : slot m a i+hist a < 2^64
      case neg =>
        simp only [ite_eq_right safe] at H236 ⊢
        let s358 := s236
        have H358 : At e s358 358 mem := H236
        obtain ⟨s363,eq358⟩ : ∃ t, t = step i358 s358 := ⟨_,rfl⟩
        obtain ⟨H363,set358,keep358⟩ := i358Write H358 eq358
        have rest := done he ha 363 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H363 img (by rw [set358];exact h.abort he ok cap good hi yes (.inr ⟨rfl,early,by omega⟩))
        have run358 := prepend ha H358 (by rw [H358.memory];exact img) (op := i358) (by cases shape a <;> decide) (by cases shape a <;> decide) eq358 rfl rfl rfl (items := []) rfl rest
        exact run358
      simp only [ite_eq_left safe] at H236 ⊢
      obtain ⟨s242,eq236⟩ : ∃ t, t = step (i236 (shape a)) s236 := ⟨_,rfl⟩
      obtain ⟨H242,set236,keep236⟩ := i236Write (shape a) H236 eq236
      obtain ⟨s245,eq242⟩ : ∃ t, t = step i242 s242 := ⟨_,rfl⟩
      obtain ⟨H245,set242,keep242⟩ := i242Write H242 eq242
      obtain ⟨s249,eq245⟩ : ∃ t, t = step i245 s245 := ⟨_,rfl⟩
      obtain ⟨H249,regs245,flags245⟩ := i245Write H245 eq245
      have loc245 : s245.regs.get .rdi + addr 48 = addr (a.state+48) := by
        rw [keep242 .rdi (by decide),keep236 .rdi (by decide),regs234,regs231,keep224 .rdi (by decide),regs218,regs214,keep209 .rdi (by decide),l.src,← BitVec.ofNat_add]
      have state245 : s245.mem.readSize .q (s245.regs.get .rdi + addr 48) = addr a.slot.toNat := by
        rw [loc245,H245.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
          h.read he cap (by omega) (by omega) (by omega),he.slotEq]
      have obs245 : accessOf i245 s245 = [⟨false,addr (a.state+48),8⟩] := by
        simp [accessOf,dataAccesses,operandAccess,i245,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc245
      have at242 : s242.regs.get .rax = addr (slot m a i) := by rw [keep236 .rax (by decide),regs234,regs231,at231]
      have sum : s245.regs.get .r11 = addr (slot m a i+hist a) := by
        rw [set242,set236,at242,BitVec.add_comm,← BitVec.ofNat_add];rfl
      obtain ⟨s251,eq249⟩ : ∃ t, t = step i249 s249 := ⟨_,rfl⟩
      have test : Cc.eval .b s249.flags = decide ((slot m a i+hist a < a.slot.toNat)) := by
        rw [flags245]
        apply Bool.eq_iff_iff.mpr
        simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,sum,state245,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (safe),Nat.mod_eq_of_lt (hs),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      obtain ⟨H251,regs249⟩ := jump249 ha img H249 eq249 _ test
      have rest : Runs e m a s251 (if slot m a i+hist a < a.slot.toNat then lateLog e else (e.base+addr 251,(i251 (shape a))) :: (e.base+addr 257,i257) :: (e.base+addr 260,i260) :: (e.base+addr 264,i264) :: head0Log e m a i tail) (if slot m a i+hist a < a.slot.toNat then returnData e else head0Data m a i xs) := by
        by_cases old : slot m a i+hist a < a.slot.toNat
        · simp only [ite_eq_left old] at H251 ⊢
          let s352 := s251
          have H352 : At e s352 352 mem := H251
          obtain ⟨s357,eq352⟩ : ∃ t, t = step i352 s352 := ⟨_,rfl⟩
          obtain ⟨H357,set352,keep352⟩ := i352Write H352 eq352
          have rest := done he ha 357 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H357 img (by rw [set352];exact h.abort he ok cap good hi yes (.inl ⟨rfl,.inr ⟨safe,old⟩⟩))
          have run352 := prepend ha H352 (by rw [H352.memory];exact img) (op := i352) (by cases shape a <;> decide) (by cases shape a <;> decide) eq352 rfl rfl rfl (items := []) rfl rest
          exact run352
        simp only [ite_eq_right old] at H251 ⊢
        obtain ⟨s257,eq251⟩ : ∃ t, t = step (i251 (shape a)) s251 := ⟨_,rfl⟩
        obtain ⟨H257,set251,keep251⟩ := i251Write (shape a) H251 eq251
        obtain ⟨s260,eq257⟩ : ∃ t, t = step i257 s257 := ⟨_,rfl⟩
        obtain ⟨H260,set257,keep257⟩ := i257Write H257 eq257
        obtain ⟨s264,eq260⟩ : ∃ t, t = step i260 s260 := ⟨_,rfl⟩
        obtain ⟨H264,set260,keep260⟩ := i260Write H260 eq260
        obtain ⟨s272,eq264⟩ : ∃ t, t = step i264 s264 := ⟨_,rfl⟩
        obtain ⟨H272,set264,keep264⟩ := i264Write H264 eq264
        have mask : s257.regs.get .r11 = addr (hist a-1) := set251
        have at257 : s257.regs.get .rax = addr (slot m a i) := by rw [keep251 .rax (by decide),regs249,regs245,keep242 .rax (by decide),at242]
        have off : s264.regs.get .r11 = addr (32*(slot m a i % hist a)) := by
          rw [set260,set257,mask,at257,BitVec.and_comm,maskedSlot,blockShift]
        have base : s264.regs.get .rdi = addr a.state := by rw [keep260 .rdi (by decide),keep257 .rdi (by decide),keep251 .rdi (by decide),regs249,regs245,keep242 .rdi (by decide),keep236 .rdi (by decide),regs234,regs231,keep224 .rdi (by decide),regs218,regs214,keep209 .rdi (by decide),l.src]
        have root : s272.regs.get .r11 = addr (blockAt m a i) := by
          rw [set264,base,off,← BitVec.ofNat_add,← BitVec.ofNat_add]
          unfold blockAt;congr 1;omega
        have keep : Loop m a i s272 := ⟨by rw [keep264 .rdi (by decide),keep260 .rdi (by decide),keep257 .rdi (by decide),keep251 .rdi (by decide),regs249,regs245,keep242 .rdi (by decide),keep236 .rdi (by decide),regs234,regs231,keep224 .rdi (by decide),regs218,regs214,keep209 .rdi (by decide),l.src],by rw [keep264 .rdx (by decide),keep260 .rdx (by decide),keep257 .rdx (by decide),keep251 .rdx (by decide),regs249,regs245,keep242 .rdx (by decide),keep236 .rdx (by decide),regs234,regs231,keep224 .rdx (by decide),regs218,regs214,keep209 .rdx (by decide),l.dst],by rw [keep264 .rsi (by decide),keep260 .rsi (by decide),keep257 .rsi (by decide),keep251 .rsi (by decide),regs249,regs245,keep242 .rsi (by decide),keep236 .rsi (by decide),regs234,regs231,keep224 .rsi (by decide),regs218,regs214,keep209 .rsi (by decide),l.count],by rw [keep264 .r8 (by decide),keep260 .r8 (by decide),keep257 .r8 (by decide),keep251 .r8 (by decide),regs249,regs245,keep242 .r8 (by decide),keep236 .r8 (by decide),regs234,regs231,keep224 .r8 (by decide),regs218,regs214,keep209 .r8 (by decide),l.cur],by rw [keep264 .r9 (by decide),keep260 .r9 (by decide),keep257 .r9 (by decide),keep251 .r9 (by decide),regs249,regs245,keep242 .r9 (by decide),keep236 .r9 (by decide),regs234,regs231,keep224 .r9 (by decide),regs218,regs214,keep209 .r9 (by decide),l.idx],by rw [keep264 .rcx (by decide),keep260 .rcx (by decide),keep257 .rcx (by decide),keep251 .rcx (by decide),regs249,regs245,keep242 .rcx (by decide),keep236 .rcx (by decide),regs234,regs231,keep224 .rcx (by decide),regs218,regs214,keep209 .rcx (by decide),l.root],by rw [keep264 .r10 (by decide),keep260 .r10 (by decide),keep257 .r10 (by decide),keep251 .r10 (by decide),regs249,regs245,keep242 .r10 (by decide),keep236 .r10 (by decide),regs234,regs231,keep224 .r10 (by decide),regs218,regs214,keep209 .r10 (by decide),l.num]⟩
        have rest := word0 he ha ok cap good hi cont img h _ H272 keep root yes ⟨early,safe,by omega⟩
        have run264 := prepend ha H264 (by rw [H264.memory];exact img) (op := i264) (by cases shape a <;> decide) (by cases shape a <;> decide) eq264 rfl rfl rfl (items := []) rfl rest
        have run260 := prepend ha H260 (by rw [H260.memory];exact img) (op := i260) (by cases shape a <;> decide) (by cases shape a <;> decide) eq260 rfl rfl rfl (items := []) rfl run264
        have run257 := prepend ha H257 (by rw [H257.memory];exact img) (op := i257) (by cases shape a <;> decide) (by cases shape a <;> decide) eq257 rfl rfl rfl (items := []) rfl run260
        have run251 := prepend ha H251 (by rw [H251.memory];exact img) (op := (i251 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq251 rfl rfl rfl (items := []) rfl run257
        exact run251
      have run249 := prepend ha H249 (by rw [H249.memory];exact img) (op := i249) (by cases shape a <;> decide) (by cases shape a <;> decide) eq249 rfl rfl rfl (items := []) rfl rest
      have run245 := prepend ha H245 (by rw [H245.memory];exact img) (op := i245) (by cases shape a <;> decide) (by cases shape a <;> decide) eq245 rfl rfl rfl obs245 run249
      have run242 := prepend ha H242 (by rw [H242.memory];exact img) (op := i242) (by cases shape a <;> decide) (by cases shape a <;> decide) eq242 rfl rfl rfl (items := []) rfl run245
      have run236 := prepend ha H236 (by rw [H236.memory];exact img) (op := (i236 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq236 rfl rfl rfl (items := []) rfl run242
      exact run236
    have run234 := prepend ha H234 (by rw [H234.memory];exact img) (op := i234) (by cases shape a <;> decide) (by cases shape a <;> decide) eq234 rfl rfl rfl (items := []) rfl rest
    have run231 := prepend ha H231 (by rw [H231.memory];exact img) (op := i231) (by cases shape a <;> decide) (by cases shape a <;> decide) eq231 rfl rfl rfl (items := []) rfl run234
    have run224 := prepend ha H224 (by rw [H224.memory];exact img) (op := (i224 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq224 rfl rfl rfl (items := []) rfl run231
    exact run224
  have run218 := prepend ha H218 (by rw [H218.memory];exact img) (op := i218) (by cases shape a <;> decide) (by cases shape a <;> decide) eq218 rfl rfl rfl (items := []) rfl rest
  have run214 := prepend ha H214 (by rw [H214.memory];exact img) (op := i214) (by cases shape a <;> decide) (by cases shape a <;> decide) eq214 rfl rfl rfl obs214 run218
  have run209 := prepend ha H209 (by rw [H209.memory];exact img) (op := i209) (by cases shape a <;> decide) (by cases shape a <;> decide) eq209 rfl rfl rfl obs209 run214
  exact run209

theorem field3 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 136 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s195 : Cpu) (H195 : At e s195 195 mem) (l : Loop m a i s195) (w0 : left m a i 0 = right m a 0) (w1 : left m a i 8 = right m a 8) (w2 : left m a i 16 = right m a 16) :
    Runs e m a s195 (test3Log e m a i tail) (test3Data e m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have pair := h.fields he cap hi 24 (by decide)
  obtain ⟨s203,eq195⟩ : ∃ t, t = step i195 s195 := ⟨_,rfl⟩
  obtain ⟨H203,set195,keep195⟩ := i195Write H195 eq195
  obtain ⟨s207,eq203⟩ : ∃ t, t = step i203 s203 := ⟨_,rfl⟩
  obtain ⟨H207,regs203,flags203⟩ := i203Write H203 eq203
  obtain ⟨s209,eq207⟩ : ∃ t, t = step i207 s207 := ⟨_,rfl⟩
  have loc195 : s195.regs.get .rdi + s195.regs.get .r8 + addr 144 = addr (cursor a i+144) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have loc203 : s203.regs.get .rcx + addr 24 = addr (rootAt a+24) := by
    rw [keep195 _ (by decide),l.root,← BitVec.ofNat_add]
  have obs195 : accessOf i195 s195 = [⟨false,addr (cursor a i+144),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i195,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc195
  have obs203 : accessOf i203 s203 = [⟨false,addr (rootAt a+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i203,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc203
  have cmp : Cc.eval .ne s207.flags = decide (¬(left m a i 24 = right m a 24)) := by
    rw [flags203];simp only [Cpu.setFlags,neFlag,set195,loc195,loc203,H195.memory,H203.memory]
    rw [readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show u64At mem.read (cursor a i+144) = left m a i 24 from pair.1,pair.2]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show left m a i 24 < 2^64 from GetCurrentEpoch.u64At_lt ..),
      Nat.mod_eq_of_lt (show right m a 24 < 2^64 from GetCurrentEpoch.u64At_lt ..),decide_not]
  obtain ⟨H209,regs207⟩ := jump207 ha img H207 eq207 _ cmp
  simp only [ite_not] at H209
  have keep : Loop m a i s209 := ⟨by rw [regs207,regs203,keep195 .rdi (by decide),l.src],by rw [regs207,regs203,keep195 .rdx (by decide),l.dst],by rw [regs207,regs203,keep195 .rsi (by decide),l.count],by rw [regs207,regs203,keep195 .r8 (by decide),l.cur],by rw [regs207,regs203,keep195 .r9 (by decide),l.idx],by rw [regs207,regs203,keep195 .rcx (by decide),l.root],by rw [regs207,regs203,keep195 .r10 (by decide),l.num]⟩
  have rest : Runs e m a s209 (if left m a i 24 = right m a 24 then slotLog e m a i tail else advanceLog e tail)
      (if left m a i 24 = right m a 24 then slotData e m a i xs else advanceData a i xs) := by
    by_cases eq : left m a i 24 = right m a 24
    · simp only [ite_eq_left eq] at H209 ⊢
      exact atSlot he ha ok cap good hi cont img h _ H209 keep (by simp [targetMatch,GetMatchingTargetAttestations.selected,w0,w1,w2,eq])
    · simp only [ite_eq_right eq] at H209 ⊢
      have miss : targetMatch m a i = false := by simp [targetMatch,GetMatchingTargetAttestations.selected,eq]
      have no : selected m a i = false := by simp [selected,miss]
      exact advance he ha ok cap good hi cont img (h.skip no (by simp [miss])) _ H209
        keep.src keep.dst keep.count keep.cur keep.idx keep.root (by rw [usedSame no,keep.num])
  have run207 := prepend ha H207 (by rw [H207.memory];exact img) (op := i207) (by cases shape a <;> decide) (by cases shape a <;> decide) eq207 rfl rfl rfl (items := []) rfl rest
  have run203 := prepend ha H203 (by rw [H203.memory];exact img) (op := i203) (by cases shape a <;> decide) (by cases shape a <;> decide) eq203 rfl rfl rfl obs203 run207
  have run195 := prepend ha H195 (by rw [H195.memory];exact img) (op := i195) (by cases shape a <;> decide) (by cases shape a <;> decide) eq195 rfl rfl rfl obs195 run203
  exact run195

theorem field2 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 136 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s177 : Cpu) (H177 : At e s177 177 mem) (l : Loop m a i s177) (w0 : left m a i 0 = right m a 0) (w1 : left m a i 8 = right m a 8) :
    Runs e m a s177 (test2Log e m a i tail) (test2Data e m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have pair := h.fields he cap hi 16 (by decide)
  obtain ⟨s185,eq177⟩ : ∃ t, t = step i177 s177 := ⟨_,rfl⟩
  obtain ⟨H185,set177,keep177⟩ := i177Write H177 eq177
  obtain ⟨s189,eq185⟩ : ∃ t, t = step i185 s185 := ⟨_,rfl⟩
  obtain ⟨H189,regs185,flags185⟩ := i185Write H185 eq185
  obtain ⟨s195,eq189⟩ : ∃ t, t = step i189 s189 := ⟨_,rfl⟩
  have loc177 : s177.regs.get .rdi + s177.regs.get .r8 + addr 136 = addr (cursor a i+136) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have loc185 : s185.regs.get .rcx + addr 16 = addr (rootAt a+16) := by
    rw [keep177 _ (by decide),l.root,← BitVec.ofNat_add]
  have obs177 : accessOf i177 s177 = [⟨false,addr (cursor a i+136),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i177,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc177
  have obs185 : accessOf i185 s185 = [⟨false,addr (rootAt a+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i185,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc185
  have cmp : Cc.eval .ne s189.flags = decide (¬(left m a i 16 = right m a 16)) := by
    rw [flags185];simp only [Cpu.setFlags,neFlag,set177,loc177,loc185,H177.memory,H185.memory]
    rw [readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show u64At mem.read (cursor a i+136) = left m a i 16 from pair.1,pair.2]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show left m a i 16 < 2^64 from GetCurrentEpoch.u64At_lt ..),
      Nat.mod_eq_of_lt (show right m a 16 < 2^64 from GetCurrentEpoch.u64At_lt ..),decide_not]
  obtain ⟨H195,regs189⟩ := jump189 ha img H189 eq189 _ cmp
  simp only [ite_not] at H195
  have keep : Loop m a i s195 := ⟨by rw [regs189,regs185,keep177 .rdi (by decide),l.src],by rw [regs189,regs185,keep177 .rdx (by decide),l.dst],by rw [regs189,regs185,keep177 .rsi (by decide),l.count],by rw [regs189,regs185,keep177 .r8 (by decide),l.cur],by rw [regs189,regs185,keep177 .r9 (by decide),l.idx],by rw [regs189,regs185,keep177 .rcx (by decide),l.root],by rw [regs189,regs185,keep177 .r10 (by decide),l.num]⟩
  have rest : Runs e m a s195 (if left m a i 16 = right m a 16 then test3Log e m a i tail else advanceLog e tail)
      (if left m a i 16 = right m a 16 then test3Data e m a i xs else advanceData a i xs) := by
    by_cases eq : left m a i 16 = right m a 16
    · simp only [ite_eq_left eq] at H195 ⊢
      exact field3 he ha ok cap good hi cont img h _ H195 keep w0 w1 eq
    · simp only [ite_eq_right eq] at H195 ⊢
      have miss : targetMatch m a i = false := by simp [targetMatch,GetMatchingTargetAttestations.selected,eq]
      have no : selected m a i = false := by simp [selected,miss]
      exact advance he ha ok cap good hi cont img (h.skip no (by simp [miss])) _ H195
        keep.src keep.dst keep.count keep.cur keep.idx keep.root (by rw [usedSame no,keep.num])
  have run189 := prepend ha H189 (by rw [H189.memory];exact img) (op := i189) (by cases shape a <;> decide) (by cases shape a <;> decide) eq189 rfl rfl rfl (items := []) rfl rest
  have run185 := prepend ha H185 (by rw [H185.memory];exact img) (op := i185) (by cases shape a <;> decide) (by cases shape a <;> decide) eq185 rfl rfl rfl obs185 run189
  have run177 := prepend ha H177 (by rw [H177.memory];exact img) (op := i177) (by cases shape a <;> decide) (by cases shape a <;> decide) eq177 rfl rfl rfl obs177 run185
  exact run177

theorem field1 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 136 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s159 : Cpu) (H159 : At e s159 159 mem) (l : Loop m a i s159) (w0 : left m a i 0 = right m a 0) :
    Runs e m a s159 (test1Log e m a i tail) (test1Data e m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have pair := h.fields he cap hi 8 (by decide)
  obtain ⟨s167,eq159⟩ : ∃ t, t = step i159 s159 := ⟨_,rfl⟩
  obtain ⟨H167,set159,keep159⟩ := i159Write H159 eq159
  obtain ⟨s171,eq167⟩ : ∃ t, t = step i167 s167 := ⟨_,rfl⟩
  obtain ⟨H171,regs167,flags167⟩ := i167Write H167 eq167
  obtain ⟨s177,eq171⟩ : ∃ t, t = step i171 s171 := ⟨_,rfl⟩
  have loc159 : s159.regs.get .rdi + s159.regs.get .r8 + addr 128 = addr (cursor a i+128) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have loc167 : s167.regs.get .rcx + addr 8 = addr (rootAt a+8) := by
    rw [keep159 _ (by decide),l.root,← BitVec.ofNat_add]
  have obs159 : accessOf i159 s159 = [⟨false,addr (cursor a i+128),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i159,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc159
  have obs167 : accessOf i167 s167 = [⟨false,addr (rootAt a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i167,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc167
  have cmp : Cc.eval .ne s171.flags = decide (¬(left m a i 8 = right m a 8)) := by
    rw [flags167];simp only [Cpu.setFlags,neFlag,set159,loc159,loc167,H159.memory,H167.memory]
    rw [readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show u64At mem.read (cursor a i+128) = left m a i 8 from pair.1,pair.2]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show left m a i 8 < 2^64 from GetCurrentEpoch.u64At_lt ..),
      Nat.mod_eq_of_lt (show right m a 8 < 2^64 from GetCurrentEpoch.u64At_lt ..),decide_not]
  obtain ⟨H177,regs171⟩ := jump171 ha img H171 eq171 _ cmp
  simp only [ite_not] at H177
  have keep : Loop m a i s177 := ⟨by rw [regs171,regs167,keep159 .rdi (by decide),l.src],by rw [regs171,regs167,keep159 .rdx (by decide),l.dst],by rw [regs171,regs167,keep159 .rsi (by decide),l.count],by rw [regs171,regs167,keep159 .r8 (by decide),l.cur],by rw [regs171,regs167,keep159 .r9 (by decide),l.idx],by rw [regs171,regs167,keep159 .rcx (by decide),l.root],by rw [regs171,regs167,keep159 .r10 (by decide),l.num]⟩
  have rest : Runs e m a s177 (if left m a i 8 = right m a 8 then test2Log e m a i tail else advanceLog e tail)
      (if left m a i 8 = right m a 8 then test2Data e m a i xs else advanceData a i xs) := by
    by_cases eq : left m a i 8 = right m a 8
    · simp only [ite_eq_left eq] at H177 ⊢
      exact field2 he ha ok cap good hi cont img h _ H177 keep w0 eq
    · simp only [ite_eq_right eq] at H177 ⊢
      have miss : targetMatch m a i = false := by simp [targetMatch,GetMatchingTargetAttestations.selected,eq]
      have no : selected m a i = false := by simp [selected,miss]
      exact advance he ha ok cap good hi cont img (h.skip no (by simp [miss])) _ H177
        keep.src keep.dst keep.count keep.cur keep.idx keep.root (by rw [usedSame no,keep.num])
  have run171 := prepend ha H171 (by rw [H171.memory];exact img) (op := i171) (by cases shape a <;> decide) (by cases shape a <;> decide) eq171 rfl rfl rfl (items := []) rfl rest
  have run167 := prepend ha H167 (by rw [H167.memory];exact img) (op := i167) (by cases shape a <;> decide) (by cases shape a <;> decide) eq167 rfl rfl rfl obs167 run171
  have run159 := prepend ha H159 (by rw [H159.memory];exact img) (op := i159) (by cases shape a <;> decide) (by cases shape a <;> decide) eq159 rfl rfl rfl obs159 run167
  exact run159

theorem field0 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 136 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s145 : Cpu) (H145 : At e s145 145 mem) (l : Loop m a i s145)  :
    Runs e m a s145 (test0Log e m a i tail) (test0Data e m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have pair := h.fields he cap hi 0 (by decide)
  obtain ⟨s150,eq145⟩ : ∃ t, t = step i145 s145 := ⟨_,rfl⟩
  obtain ⟨H150,set145,keep145⟩ := i145Write H145 eq145
  obtain ⟨s153,eq150⟩ : ∃ t, t = step i150 s150 := ⟨_,rfl⟩
  obtain ⟨H153,regs150,flags150⟩ := i150Write H150 eq150
  obtain ⟨s159,eq153⟩ : ∃ t, t = step i153 s153 := ⟨_,rfl⟩
  have loc145 : s145.regs.get .rdi + s145.regs.get .r8 + addr 120 = addr (cursor a i+120) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have loc150 : s150.regs.get .rcx = addr (rootAt a+0) := by
    rw [keep145 _ (by decide),l.root,Nat.add_zero]
  have obs145 : accessOf i145 s145 = [⟨false,addr (cursor a i+120),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i145,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc145
  have obs150 : accessOf i150 s150 = [⟨false,addr (rootAt a+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i150,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc150
  have cmp : Cc.eval .ne s153.flags = decide (¬(left m a i 0 = right m a 0)) := by
    rw [flags150];simp only [Cpu.setFlags,neFlag,set145,loc145,loc150,H145.memory,H150.memory]
    rw [readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show u64At mem.read (cursor a i+120) = left m a i 0 from pair.1,pair.2]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show left m a i 0 < 2^64 from GetCurrentEpoch.u64At_lt ..),
      Nat.mod_eq_of_lt (show right m a 0 < 2^64 from GetCurrentEpoch.u64At_lt ..),decide_not]
  obtain ⟨H159,regs153⟩ := jump153 ha img H153 eq153 _ cmp
  simp only [ite_not] at H159
  have keep : Loop m a i s159 := ⟨by rw [regs153,regs150,keep145 .rdi (by decide),l.src],by rw [regs153,regs150,keep145 .rdx (by decide),l.dst],by rw [regs153,regs150,keep145 .rsi (by decide),l.count],by rw [regs153,regs150,keep145 .r8 (by decide),l.cur],by rw [regs153,regs150,keep145 .r9 (by decide),l.idx],by rw [regs153,regs150,keep145 .rcx (by decide),l.root],by rw [regs153,regs150,keep145 .r10 (by decide),l.num]⟩
  have rest : Runs e m a s159 (if left m a i 0 = right m a 0 then test1Log e m a i tail else advanceLog e tail)
      (if left m a i 0 = right m a 0 then test1Data e m a i xs else advanceData a i xs) := by
    by_cases eq : left m a i 0 = right m a 0
    · simp only [ite_eq_left eq] at H159 ⊢
      exact field1 he ha ok cap good hi cont img h _ H159 keep  eq
    · simp only [ite_eq_right eq] at H159 ⊢
      have miss : targetMatch m a i = false := by simp [targetMatch,GetMatchingTargetAttestations.selected,eq]
      have no : selected m a i = false := by simp [selected,miss]
      exact advance he ha ok cap good hi cont img (h.skip no (by simp [miss])) _ H159
        keep.src keep.dst keep.count keep.cur keep.idx keep.root (by rw [usedSame no,keep.num])
  have run153 := prepend ha H153 (by rw [H153.memory];exact img) (op := i153) (by cases shape a <;> decide) (by cases shape a <;> decide) eq153 rfl rfl rfl (items := []) rfl rest
  have run150 := prepend ha H150 (by rw [H150.memory];exact img) (op := i150) (by cases shape a <;> decide) (by cases shape a <;> decide) eq150 rfl rfl rfl obs150 run153
  have run145 := prepend ha H145 (by rw [H145.memory];exact img) (op := i145) (by cases shape a <;> decide) (by cases shape a <;> decide) eq145 rfl rfl rfl obs145 run150
  exact run145

theorem scanLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) (n i : Nat) (count : i+n = a.count)
    (mem : Mem) (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read) (s136 : Cpu) (H136 : At e s136 136 mem) (l : Loop m a i s136) :
    Runs e m a s136 (loopLog e m a i n) (loopData e m a i n) := by
  induction n generalizing i mem s136 with
  | zero =>
    have hn := he.num
    obtain ⟨s139,eq136⟩ : ∃ t, t = step i136 s136 := ⟨_,rfl⟩
    obtain ⟨H139,regs136,flags136⟩ := i136Write H136 eq136
    obtain ⟨s145,eq139⟩ : ∃ t, t = step i139 s139 := ⟨_,rfl⟩
    have test : Cc.eval .ae s139.flags = decide (¬(i < a.count)) := by
      rw [flags136]
      apply Bool.eq_iff_iff.mpr
      simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,l.idx,l.count,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (show a.count < 2^64 by omega),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    obtain ⟨H145,regs139⟩ := jump139 ha img H139 eq139 _ test
    simp only [ite_not] at H145
    rw [ite_eq_right (by omega)] at H145
    have eq : i = a.count := by omega
    subst i
    have rest := finish he ha ok cap good img h _ H145 (by rw [regs139,regs136,l.dst]) (by rw [regs139,regs136,l.num])
    have run139 := prepend ha H139 (by rw [H139.memory];exact img) (op := i139) (by cases shape a <;> decide) (by cases shape a <;> decide) eq139 rfl rfl rfl (items := []) rfl rest
    have run136 := prepend ha H136 (by rw [H136.memory];exact img) (op := i136) (by cases shape a <;> decide) (by cases shape a <;> decide) eq136 rfl rfl rfl (items := []) rfl run139
    exact run136
  | succ n ih =>
    have hn := he.num
    obtain ⟨s139,eq136⟩ : ∃ t, t = step i136 s136 := ⟨_,rfl⟩
    obtain ⟨H139,regs136,flags136⟩ := i136Write H136 eq136
    obtain ⟨s145,eq139⟩ : ∃ t, t = step i139 s139 := ⟨_,rfl⟩
    have test : Cc.eval .ae s139.flags = decide (¬(i < a.count)) := by
      rw [flags136]
      apply Bool.eq_iff_iff.mpr
      simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,l.idx,l.count,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (show a.count < 2^64 by omega),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    obtain ⟨H145,regs139⟩ := jump139 ha img H139 eq139 _ test
    simp only [ite_not] at H145
    have hi : i < a.count := by omega
    rw [ite_eq_left hi] at H145
    have rest := field0 he ha ok cap good hi (ih (i+1) (by omega)) img h _ H145 ⟨by rw [regs139,regs136,l.src],by rw [regs139,regs136,l.dst],by rw [regs139,regs136,l.count],by rw [regs139,regs136,l.cur],by rw [regs139,regs136,l.idx],by rw [regs139,regs136,l.root],by rw [regs139,regs136,l.num]⟩
    have run139 := prepend ha H139 (by rw [H139.memory];exact img) (op := i139) (by cases shape a <;> decide) (by cases shape a <;> decide) eq139 rfl rfl rfl (items := []) rfl rest
    have run136 := prepend ha H136 (by rw [H136.memory];exact img) (op := i136) (by cases shape a <;> decide) (by cases shape a <;> decide) eq136 rfl rfl rfl (items := []) rfl run139
    exact run136

end Lantern.Proofs.X86_64.lantern_get_matching_head_attestations
