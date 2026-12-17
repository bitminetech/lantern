import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.ProcessEth1Data
import LanternModels.X86_64.lantern_process_eth1_dataImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_process_eth1_data

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProcessEth1Data Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_process_eth1_data.bytes0
  | .minimal => lantern_process_eth1_data.bytes1

def lengthOf (_ : Preset) := 435
abbrev stepBound (_ : Memory) (a : Args) : Nat := 90 + 32*a.count

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.bin .cmp .q (.mem {base := some .rcx}) (.imm 1048576), 7⟩
private def i7 : Instr := ⟨.jcc .b 48, 2⟩
private def i9 (p : Preset) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := addr (field p)}), 7⟩
private def i16 (p : Preset) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := addr (field p+8)}), 7⟩
private def i23 (p : Preset) : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := addr (field p+24)}), 7⟩
private def i30 (p : Preset) : Instr := ⟨.mov .d (.reg .r11) (.imm (addr (period p))), 6⟩
private def i36 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .r11), 3⟩
private def i39 : Instr := ⟨.jcc .ae 16, 2⟩
private def i41 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax), 3⟩
private def i44 : Instr := ⟨.imulr .q .r11 (.reg .r10) (some (addr 72)), 4⟩
private def i48 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .r11), 3⟩
private def i51 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.imm 72), 4⟩
private def i55 : Instr := ⟨.jcc .ae 6, 2⟩
private def i57 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private def i63 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
private def i66 : Instr := ⟨.mov .d (.reg .r9) (.imm 1), 6⟩
private def i72 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r10), 3⟩
private def i75 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i78 : Instr := ⟨.jcc .e 121, 2⟩
private def i80 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := addr 0}), 3⟩
private abbrev i83 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 104}), 4⟩
private def i87 : Instr := ⟨.jcc .ne 102, 2⟩
private def i89 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := addr 8}), 4⟩
private def i93 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 112}), 4⟩
private def i97 : Instr := ⟨.jcc .ne 92, 2⟩
private def i99 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := addr 16}), 4⟩
private def i103 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 120}), 4⟩
private def i107 : Instr := ⟨.jcc .ne 82, 2⟩
private def i109 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := addr 24}), 4⟩
private def i113 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 128}), 7⟩
private def i120 : Instr := ⟨.jcc .ne 69, 2⟩
private def i122 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := addr 32}), 4⟩
private def i126 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 136}), 7⟩
private def i133 : Instr := ⟨.jcc .ne 56, 2⟩
private def i135 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := addr 40}), 4⟩
private def i139 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 144}), 7⟩
private def i146 : Instr := ⟨.jcc .ne 43, 2⟩
private def i148 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := addr 48}), 4⟩
private def i152 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 152}), 7⟩
private def i159 : Instr := ⟨.jcc .ne 30, 2⟩
private def i161 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := addr 56}), 4⟩
private def i165 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 160}), 7⟩
private def i172 : Instr := ⟨.jcc .ne 17, 2⟩
private def i174 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := addr 64}), 4⟩
private def i178 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 168}), 7⟩
private def i185 : Instr := ⟨.jcc .ne 4, 2⟩
private def i187 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩
private def i191 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 72), 4⟩
private def i195 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
private def i199 : Instr := ⟨.jcc .ne (-121), 2⟩
private def i201 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 1), 4⟩
private def i205 (p : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (field p+8)}) (.reg .r10), 7⟩
private def i212 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 104}), 4⟩
private def i216 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := addr 0}) (.reg .rdx), 3⟩
private def i219 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 112}), 4⟩
private def i223 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := addr 8}) (.reg .rdx), 4⟩
private def i227 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 120}), 4⟩
private def i231 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := addr 16}) (.reg .rdx), 4⟩
private def i235 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 128}), 7⟩
private def i242 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := addr 24}) (.reg .rdx), 4⟩
private def i246 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 136}), 7⟩
private def i253 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := addr 32}) (.reg .rdx), 4⟩
private def i257 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 144}), 7⟩
private def i264 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := addr 40}) (.reg .rdx), 4⟩
private def i268 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 152}), 7⟩
private def i275 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := addr 48}) (.reg .rdx), 4⟩
private def i279 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 160}), 7⟩
private def i286 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := addr 56}) (.reg .rdx), 4⟩
private def i290 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 168}), 7⟩
private def i297 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := addr 64}) (.reg .rdx), 4⟩
private def i301 (p : Preset) : Instr := ⟨.mov .d (.reg .r11) (.imm (addr (period p/2))), 6⟩
private def i307 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r11), 3⟩
private def i310 : Instr := ⟨.jcc .be 117, 2⟩
private def i312 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 104}), 4⟩
private def i316 (p : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (field p-72)}) (.reg .rdx), 7⟩
private def i323 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 112}), 4⟩
private def i327 (p : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (field p-64)}) (.reg .rdx), 7⟩
private def i334 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 120}), 4⟩
private def i338 (p : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (field p-56)}) (.reg .rdx), 7⟩
private def i345 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 128}), 7⟩
private def i352 (p : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (field p-48)}) (.reg .rdx), 7⟩
private def i359 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 136}), 7⟩
private def i366 (p : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (field p-40)}) (.reg .rdx), 7⟩
private def i373 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 144}), 7⟩
private def i380 (p : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (field p-32)}) (.reg .rdx), 7⟩
private def i387 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 152}), 7⟩
private def i394 (p : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (field p-24)}) (.reg .rdx), 7⟩
private def i401 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 160}), 7⟩
private def i408 (p : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (field p-16)}) (.reg .rdx), 7⟩
private def i415 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 168}), 7⟩
private def i422 (p : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (field p-8)}) (.reg .rdx), 7⟩
private def i431 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := addr 0}) (.reg .rax), 3⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) := match p with
  | .mainnet =>
    [(0, i0, [0x48, 0x81, 0x39, 0x00, 0x00, 0x10, 0x00]),
     (7, i7, [0x72, 0x30]),
     (9, (i9 p), [0x48, 0x8b, 0x87, 0x10, 0x01, 0x08, 0x00]),
     (16, (i16 p), [0x4c, 0x8b, 0x97, 0x18, 0x01, 0x08, 0x00]),
     (23, (i23 p), [0x48, 0x8b, 0x97, 0x28, 0x01, 0x08, 0x00]),
     (30, (i30 p), [0x41, 0xbb, 0x00, 0x08, 0x00, 0x00]),
     (36, i36, [0x4d, 0x39, 0xda]),
     (39, i39, [0x73, 0x10]),
     (41, i41, [0x48, 0x29, 0xc2]),
     (44, i44, [0x4d, 0x6b, 0xda, 0x48]),
     (48, i48, [0x4c, 0x29, 0xda]),
     (51, i51, [0x48, 0x83, 0xfa, 0x48]),
     (55, i55, [0x73, 0x06]),
     (57, i57, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (62, returnInstr, [0xc3]),
     (63, i63, [0x48, 0x01, 0xf8]),
     (66, i66, [0x41, 0xb9, 0x01, 0x00, 0x00, 0x00]),
     (72, i72, [0x4c, 0x89, 0xd1]),
     (75, i75, [0x48, 0x85, 0xc9]),
     (78, i78, [0x74, 0x79]),
     (80, i80, [0x48, 0x8b, 0x10]),
     (83, i83, [0x48, 0x3b, 0x56, 0x68]),
     (87, i87, [0x75, 0x66]),
     (89, i89, [0x48, 0x8b, 0x50, 0x08]),
     (93, i93, [0x48, 0x3b, 0x56, 0x70]),
     (97, i97, [0x75, 0x5c]),
     (99, i99, [0x48, 0x8b, 0x50, 0x10]),
     (103, i103, [0x48, 0x3b, 0x56, 0x78]),
     (107, i107, [0x75, 0x52]),
     (109, i109, [0x48, 0x8b, 0x50, 0x18]),
     (113, i113, [0x48, 0x3b, 0x96, 0x80, 0x00, 0x00, 0x00]),
     (120, i120, [0x75, 0x45]),
     (122, i122, [0x48, 0x8b, 0x50, 0x20]),
     (126, i126, [0x48, 0x3b, 0x96, 0x88, 0x00, 0x00, 0x00]),
     (133, i133, [0x75, 0x38]),
     (135, i135, [0x48, 0x8b, 0x50, 0x28]),
     (139, i139, [0x48, 0x3b, 0x96, 0x90, 0x00, 0x00, 0x00]),
     (146, i146, [0x75, 0x2b]),
     (148, i148, [0x48, 0x8b, 0x50, 0x30]),
     (152, i152, [0x48, 0x3b, 0x96, 0x98, 0x00, 0x00, 0x00]),
     (159, i159, [0x75, 0x1e]),
     (161, i161, [0x48, 0x8b, 0x50, 0x38]),
     (165, i165, [0x48, 0x3b, 0x96, 0xa0, 0x00, 0x00, 0x00]),
     (172, i172, [0x75, 0x11]),
     (174, i174, [0x48, 0x8b, 0x50, 0x40]),
     (178, i178, [0x48, 0x3b, 0x96, 0xa8, 0x00, 0x00, 0x00]),
     (185, i185, [0x75, 0x04]),
     (187, i187, [0x49, 0x83, 0xc1, 0x01]),
     (191, i191, [0x48, 0x83, 0xc0, 0x48]),
     (195, i195, [0x48, 0x83, 0xe9, 0x01]),
     (199, i199, [0x75, 0x87]),
     (201, i201, [0x49, 0x83, 0xc2, 0x01]),
     (205, (i205 p), [0x4c, 0x89, 0x97, 0x18, 0x01, 0x08, 0x00]),
     (212, i212, [0x48, 0x8b, 0x56, 0x68]),
     (216, i216, [0x48, 0x89, 0x10]),
     (219, i219, [0x48, 0x8b, 0x56, 0x70]),
     (223, i223, [0x48, 0x89, 0x50, 0x08]),
     (227, i227, [0x48, 0x8b, 0x56, 0x78]),
     (231, i231, [0x48, 0x89, 0x50, 0x10]),
     (235, i235, [0x48, 0x8b, 0x96, 0x80, 0x00, 0x00, 0x00]),
     (242, i242, [0x48, 0x89, 0x50, 0x18]),
     (246, i246, [0x48, 0x8b, 0x96, 0x88, 0x00, 0x00, 0x00]),
     (253, i253, [0x48, 0x89, 0x50, 0x20]),
     (257, i257, [0x48, 0x8b, 0x96, 0x90, 0x00, 0x00, 0x00]),
     (264, i264, [0x48, 0x89, 0x50, 0x28]),
     (268, i268, [0x48, 0x8b, 0x96, 0x98, 0x00, 0x00, 0x00]),
     (275, i275, [0x48, 0x89, 0x50, 0x30]),
     (279, i279, [0x48, 0x8b, 0x96, 0xa0, 0x00, 0x00, 0x00]),
     (286, i286, [0x48, 0x89, 0x50, 0x38]),
     (290, i290, [0x48, 0x8b, 0x96, 0xa8, 0x00, 0x00, 0x00]),
     (297, i297, [0x48, 0x89, 0x50, 0x40]),
     (301, (i301 p), [0x41, 0xbb, 0x00, 0x04, 0x00, 0x00]),
     (307, i307, [0x4d, 0x39, 0xd9]),
     (310, i310, [0x76, 0x75]),
     (312, i312, [0x48, 0x8b, 0x56, 0x68]),
     (316, (i316 p), [0x48, 0x89, 0x97, 0xc8, 0x00, 0x08, 0x00]),
     (323, i323, [0x48, 0x8b, 0x56, 0x70]),
     (327, (i327 p), [0x48, 0x89, 0x97, 0xd0, 0x00, 0x08, 0x00]),
     (334, i334, [0x48, 0x8b, 0x56, 0x78]),
     (338, (i338 p), [0x48, 0x89, 0x97, 0xd8, 0x00, 0x08, 0x00]),
     (345, i345, [0x48, 0x8b, 0x96, 0x80, 0x00, 0x00, 0x00]),
     (352, (i352 p), [0x48, 0x89, 0x97, 0xe0, 0x00, 0x08, 0x00]),
     (359, i359, [0x48, 0x8b, 0x96, 0x88, 0x00, 0x00, 0x00]),
     (366, (i366 p), [0x48, 0x89, 0x97, 0xe8, 0x00, 0x08, 0x00]),
     (373, i373, [0x48, 0x8b, 0x96, 0x90, 0x00, 0x00, 0x00]),
     (380, (i380 p), [0x48, 0x89, 0x97, 0xf0, 0x00, 0x08, 0x00]),
     (387, i387, [0x48, 0x8b, 0x96, 0x98, 0x00, 0x00, 0x00]),
     (394, (i394 p), [0x48, 0x89, 0x97, 0xf8, 0x00, 0x08, 0x00]),
     (401, i401, [0x48, 0x8b, 0x96, 0xa0, 0x00, 0x00, 0x00]),
     (408, (i408 p), [0x48, 0x89, 0x97, 0x00, 0x01, 0x08, 0x00]),
     (415, i415, [0x48, 0x8b, 0x96, 0xa8, 0x00, 0x00, 0x00]),
     (422, (i422 p), [0x48, 0x89, 0x97, 0x08, 0x01, 0x08, 0x00]),
     (429, zeroStatus, [0x31, 0xc0]),
     (431, i431, [0x49, 0x89, 0x00]),
     (434, returnInstr, [0xc3])]
  | .minimal =>
    [(0, i0, [0x48, 0x81, 0x39, 0x00, 0x00, 0x10, 0x00]),
     (7, i7, [0x72, 0x30]),
     (9, (i9 p), [0x48, 0x8b, 0x87, 0x10, 0x11, 0x00, 0x00]),
     (16, (i16 p), [0x4c, 0x8b, 0x97, 0x18, 0x11, 0x00, 0x00]),
     (23, (i23 p), [0x48, 0x8b, 0x97, 0x28, 0x11, 0x00, 0x00]),
     (30, (i30 p), [0x41, 0xbb, 0x20, 0x00, 0x00, 0x00]),
     (36, i36, [0x4d, 0x39, 0xda]),
     (39, i39, [0x73, 0x10]),
     (41, i41, [0x48, 0x29, 0xc2]),
     (44, i44, [0x4d, 0x6b, 0xda, 0x48]),
     (48, i48, [0x4c, 0x29, 0xda]),
     (51, i51, [0x48, 0x83, 0xfa, 0x48]),
     (55, i55, [0x73, 0x06]),
     (57, i57, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (62, returnInstr, [0xc3]),
     (63, i63, [0x48, 0x01, 0xf8]),
     (66, i66, [0x41, 0xb9, 0x01, 0x00, 0x00, 0x00]),
     (72, i72, [0x4c, 0x89, 0xd1]),
     (75, i75, [0x48, 0x85, 0xc9]),
     (78, i78, [0x74, 0x79]),
     (80, i80, [0x48, 0x8b, 0x10]),
     (83, i83, [0x48, 0x3b, 0x56, 0x68]),
     (87, i87, [0x75, 0x66]),
     (89, i89, [0x48, 0x8b, 0x50, 0x08]),
     (93, i93, [0x48, 0x3b, 0x56, 0x70]),
     (97, i97, [0x75, 0x5c]),
     (99, i99, [0x48, 0x8b, 0x50, 0x10]),
     (103, i103, [0x48, 0x3b, 0x56, 0x78]),
     (107, i107, [0x75, 0x52]),
     (109, i109, [0x48, 0x8b, 0x50, 0x18]),
     (113, i113, [0x48, 0x3b, 0x96, 0x80, 0x00, 0x00, 0x00]),
     (120, i120, [0x75, 0x45]),
     (122, i122, [0x48, 0x8b, 0x50, 0x20]),
     (126, i126, [0x48, 0x3b, 0x96, 0x88, 0x00, 0x00, 0x00]),
     (133, i133, [0x75, 0x38]),
     (135, i135, [0x48, 0x8b, 0x50, 0x28]),
     (139, i139, [0x48, 0x3b, 0x96, 0x90, 0x00, 0x00, 0x00]),
     (146, i146, [0x75, 0x2b]),
     (148, i148, [0x48, 0x8b, 0x50, 0x30]),
     (152, i152, [0x48, 0x3b, 0x96, 0x98, 0x00, 0x00, 0x00]),
     (159, i159, [0x75, 0x1e]),
     (161, i161, [0x48, 0x8b, 0x50, 0x38]),
     (165, i165, [0x48, 0x3b, 0x96, 0xa0, 0x00, 0x00, 0x00]),
     (172, i172, [0x75, 0x11]),
     (174, i174, [0x48, 0x8b, 0x50, 0x40]),
     (178, i178, [0x48, 0x3b, 0x96, 0xa8, 0x00, 0x00, 0x00]),
     (185, i185, [0x75, 0x04]),
     (187, i187, [0x49, 0x83, 0xc1, 0x01]),
     (191, i191, [0x48, 0x83, 0xc0, 0x48]),
     (195, i195, [0x48, 0x83, 0xe9, 0x01]),
     (199, i199, [0x75, 0x87]),
     (201, i201, [0x49, 0x83, 0xc2, 0x01]),
     (205, (i205 p), [0x4c, 0x89, 0x97, 0x18, 0x11, 0x00, 0x00]),
     (212, i212, [0x48, 0x8b, 0x56, 0x68]),
     (216, i216, [0x48, 0x89, 0x10]),
     (219, i219, [0x48, 0x8b, 0x56, 0x70]),
     (223, i223, [0x48, 0x89, 0x50, 0x08]),
     (227, i227, [0x48, 0x8b, 0x56, 0x78]),
     (231, i231, [0x48, 0x89, 0x50, 0x10]),
     (235, i235, [0x48, 0x8b, 0x96, 0x80, 0x00, 0x00, 0x00]),
     (242, i242, [0x48, 0x89, 0x50, 0x18]),
     (246, i246, [0x48, 0x8b, 0x96, 0x88, 0x00, 0x00, 0x00]),
     (253, i253, [0x48, 0x89, 0x50, 0x20]),
     (257, i257, [0x48, 0x8b, 0x96, 0x90, 0x00, 0x00, 0x00]),
     (264, i264, [0x48, 0x89, 0x50, 0x28]),
     (268, i268, [0x48, 0x8b, 0x96, 0x98, 0x00, 0x00, 0x00]),
     (275, i275, [0x48, 0x89, 0x50, 0x30]),
     (279, i279, [0x48, 0x8b, 0x96, 0xa0, 0x00, 0x00, 0x00]),
     (286, i286, [0x48, 0x89, 0x50, 0x38]),
     (290, i290, [0x48, 0x8b, 0x96, 0xa8, 0x00, 0x00, 0x00]),
     (297, i297, [0x48, 0x89, 0x50, 0x40]),
     (301, (i301 p), [0x41, 0xbb, 0x10, 0x00, 0x00, 0x00]),
     (307, i307, [0x4d, 0x39, 0xd9]),
     (310, i310, [0x76, 0x75]),
     (312, i312, [0x48, 0x8b, 0x56, 0x68]),
     (316, (i316 p), [0x48, 0x89, 0x97, 0xc8, 0x10, 0x00, 0x00]),
     (323, i323, [0x48, 0x8b, 0x56, 0x70]),
     (327, (i327 p), [0x48, 0x89, 0x97, 0xd0, 0x10, 0x00, 0x00]),
     (334, i334, [0x48, 0x8b, 0x56, 0x78]),
     (338, (i338 p), [0x48, 0x89, 0x97, 0xd8, 0x10, 0x00, 0x00]),
     (345, i345, [0x48, 0x8b, 0x96, 0x80, 0x00, 0x00, 0x00]),
     (352, (i352 p), [0x48, 0x89, 0x97, 0xe0, 0x10, 0x00, 0x00]),
     (359, i359, [0x48, 0x8b, 0x96, 0x88, 0x00, 0x00, 0x00]),
     (366, (i366 p), [0x48, 0x89, 0x97, 0xe8, 0x10, 0x00, 0x00]),
     (373, i373, [0x48, 0x8b, 0x96, 0x90, 0x00, 0x00, 0x00]),
     (380, (i380 p), [0x48, 0x89, 0x97, 0xf0, 0x10, 0x00, 0x00]),
     (387, i387, [0x48, 0x8b, 0x96, 0x98, 0x00, 0x00, 0x00]),
     (394, (i394 p), [0x48, 0x89, 0x97, 0xf8, 0x10, 0x00, 0x00]),
     (401, i401, [0x48, 0x8b, 0x96, 0xa0, 0x00, 0x00, 0x00]),
     (408, (i408 p), [0x48, 0x89, 0x97, 0x00, 0x11, 0x00, 0x00]),
     (415, i415, [0x48, 0x8b, 0x96, 0xa8, 0x00, 0x00, 0x00]),
     (422, (i422 p), [0x48, 0x89, 0x97, 0x08, 0x11, 0x00, 0x00]),
     (429, zeroStatus, [0x31, 0xc0]),
     (431, i431, [0x49, 0x89, 0x00]),
     (434, returnInstr, [0xc3])]
theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = lengthOf p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.preset ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
    {p : Preset} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p;unfold lengthOf at *;omega)

private theorem codeRetAddr (e : Env) {p : Preset} (h : Image e p) (j : Nat) (hj : j < 8) :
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
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes a.preset) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes a.preset) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset;unfold lengthOf at *;omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ lengthOf a.preset) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ lengthOf a.preset)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base mem)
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

private theorem i9Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i9 p) s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + addr (field p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i9,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i9Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i9 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + addr (field p))) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i9Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i16Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i16 p) s = (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdi + addr (field p+8)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i16Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i16 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdi + addr (field p+8))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i16Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i23Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i23 p) s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdi + addr (field p+24)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i23Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i23 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rdi + addr (field p+24))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i23Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i80Step {s : Cpu} (h : s.ms = none) :
    X86.step i80 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rax + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i80Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i80 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rax + addr 0)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i80Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i212Step {s : Cpu} (h : s.ms = none) :
    X86.step i212 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 104))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i212,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i212Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i212 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 104)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i212Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i312Step {s : Cpu} (h : s.ms = none) :
    X86.step i312 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 104))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i312,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i312Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i312 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 104)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i312Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i89Step {s : Cpu} (h : s.ms = none) :
    X86.step i89 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rax + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i89,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i89Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i89 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rax + addr 8)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i89Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i219Step {s : Cpu} (h : s.ms = none) :
    X86.step i219 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 112))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i219,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i219Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i219 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 112)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i219Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i323Step {s : Cpu} (h : s.ms = none) :
    X86.step i323 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 112))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i323,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i323Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i323 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 112)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i323Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i99Step {s : Cpu} (h : s.ms = none) :
    X86.step i99 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rax + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i99,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i99Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i99 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rax + addr 16)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i99Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i227Step {s : Cpu} (h : s.ms = none) :
    X86.step i227 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 120))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i227,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i227Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i227 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 120)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i227Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i334Step {s : Cpu} (h : s.ms = none) :
    X86.step i334 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 120))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i334,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i334Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i334 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 120)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i334Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i109Step {s : Cpu} (h : s.ms = none) :
    X86.step i109 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rax + addr 24))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i109,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i109Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i109 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rax + addr 24)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i109Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i235Step {s : Cpu} (h : s.ms = none) :
    X86.step i235 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 128))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i235,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i235Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i235 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 128)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i235Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i345Step {s : Cpu} (h : s.ms = none) :
    X86.step i345 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 128))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i345,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i345Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i345 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 128)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i345Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i122Step {s : Cpu} (h : s.ms = none) :
    X86.step i122 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rax + addr 32))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i122,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i122Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i122 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rax + addr 32)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i122Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i246Step {s : Cpu} (h : s.ms = none) :
    X86.step i246 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 136))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i246,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i246Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i246 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 136)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i246Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i359Step {s : Cpu} (h : s.ms = none) :
    X86.step i359 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 136))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i359,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i359Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i359 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 136)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i359Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i135Step {s : Cpu} (h : s.ms = none) :
    X86.step i135 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rax + addr 40))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i135,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i135Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i135 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rax + addr 40)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i135Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i257Step {s : Cpu} (h : s.ms = none) :
    X86.step i257 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 144))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i257,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i257Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i257 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 144)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i257Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i373Step {s : Cpu} (h : s.ms = none) :
    X86.step i373 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 144))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i373,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i373Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i373 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 144)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i373Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i148Step {s : Cpu} (h : s.ms = none) :
    X86.step i148 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rax + addr 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i148,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i148Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i148 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rax + addr 48)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i148Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i268Step {s : Cpu} (h : s.ms = none) :
    X86.step i268 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 152))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i268,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i268Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i268 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 152)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i268Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i387Step {s : Cpu} (h : s.ms = none) :
    X86.step i387 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 152))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i387,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i387Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i387 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 152)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i387Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i161Step {s : Cpu} (h : s.ms = none) :
    X86.step i161 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rax + addr 56))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i161,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i161Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i161 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rax + addr 56)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i161Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i279Step {s : Cpu} (h : s.ms = none) :
    X86.step i279 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 160))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i279,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i279Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i279 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 160)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i279Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i401Step {s : Cpu} (h : s.ms = none) :
    X86.step i401 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 160))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i401,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i401Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i401 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 160)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i401Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i174Step {s : Cpu} (h : s.ms = none) :
    X86.step i174 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rax + addr 64))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i174,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i174Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i174 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rax + addr 64)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i174Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i290Step {s : Cpu} (h : s.ms = none) :
    X86.step i290 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 168))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i290,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i290Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i290 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 168)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i290Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i415Step {s : Cpu} (h : s.ms = none) :
    X86.step i415 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr 168))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i415,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i415Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i415 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr 168)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i415Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i205Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i205 p) s = (s.writeMem .q (s.regs.get .rdi + addr (field p+8)) (s.regs.get .r10)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i205,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i431Step {s : Cpu} (h : s.ms = none) :
    X86.step i431 s = (s.writeMem .q (s.regs.get .r8 + addr 0) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i431,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i216Step {s : Cpu} (h : s.ms = none) :
    X86.step i216 s = (s.writeMem .q (s.regs.get .rax + addr 0) (s.regs.get .rdx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i216,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i316Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i316 p) s = (s.writeMem .q (s.regs.get .rdi + addr (field p-72)) (s.regs.get .rdx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i316,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i223Step {s : Cpu} (h : s.ms = none) :
    X86.step i223 s = (s.writeMem .q (s.regs.get .rax + addr 8) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i223,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i327Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i327 p) s = (s.writeMem .q (s.regs.get .rdi + addr (field p-64)) (s.regs.get .rdx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i327,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i231Step {s : Cpu} (h : s.ms = none) :
    X86.step i231 s = (s.writeMem .q (s.regs.get .rax + addr 16) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i231,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i338Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i338 p) s = (s.writeMem .q (s.regs.get .rdi + addr (field p-56)) (s.regs.get .rdx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i338,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i242Step {s : Cpu} (h : s.ms = none) :
    X86.step i242 s = (s.writeMem .q (s.regs.get .rax + addr 24) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i242,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i352Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i352 p) s = (s.writeMem .q (s.regs.get .rdi + addr (field p-48)) (s.regs.get .rdx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i352,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i253Step {s : Cpu} (h : s.ms = none) :
    X86.step i253 s = (s.writeMem .q (s.regs.get .rax + addr 32) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i253,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i366Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i366 p) s = (s.writeMem .q (s.regs.get .rdi + addr (field p-40)) (s.regs.get .rdx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i366,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i264Step {s : Cpu} (h : s.ms = none) :
    X86.step i264 s = (s.writeMem .q (s.regs.get .rax + addr 40) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i264,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i380Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i380 p) s = (s.writeMem .q (s.regs.get .rdi + addr (field p-32)) (s.regs.get .rdx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i380,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i275Step {s : Cpu} (h : s.ms = none) :
    X86.step i275 s = (s.writeMem .q (s.regs.get .rax + addr 48) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i275,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i394Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i394 p) s = (s.writeMem .q (s.regs.get .rdi + addr (field p-24)) (s.regs.get .rdx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i394,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i286Step {s : Cpu} (h : s.ms = none) :
    X86.step i286 s = (s.writeMem .q (s.regs.get .rax + addr 56) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i286,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i408Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i408 p) s = (s.writeMem .q (s.regs.get .rdi + addr (field p-16)) (s.regs.get .rdx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i408,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i297Step {s : Cpu} (h : s.ms = none) :
    X86.step i297 s = (s.writeMem .q (s.regs.get .rax + addr 64) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i297,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i422Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i422 p) s = (s.writeMem .q (s.regs.get .rdi + addr (field p-8)) (s.regs.get .rdx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i422,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i41Step {s : Cpu} (h : s.ms = none) :
    X86.step i41 s = ((s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rax) s.flags)).setReg .q .rdx (s.regs.get .rdx - s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i41,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i41Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i41 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rdx - s.regs.get .rax) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i41Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i48Step {s : Cpu} (h : s.ms = none) :
    X86.step i48 s = ((s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r11) s.flags)).setReg .q .rdx (s.regs.get .rdx - s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i48,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i48Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i48 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rdx - s.regs.get .r11) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i48Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i63Step {s : Cpu} (h : s.ms = none) :
    X86.step i63 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .rdi) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i63,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i63Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i63 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .rdi) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i63Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i187Step {s : Cpu} (h : s.ms = none) :
    X86.step i187 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (1) s.flags)).setReg .q .r9 (s.regs.get .r9 + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i187,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i187Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i187 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + 1) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i187Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i191Step {s : Cpu} (h : s.ms = none) :
    X86.step i191 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (72) s.flags)).setReg .q .rax (s.regs.get .rax + 72)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i191,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i191Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i191 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .rax + 72) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i191Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i195Step {s : Cpu} (h : s.ms = none) :
    X86.step i195 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx - 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i195,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i195Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i195 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - 1) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i195Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i201Step {s : Cpu} (h : s.ms = none) :
    X86.step i201 s = ((s.setFlags (Flags.add .q (s.regs.get .r10) (1) s.flags)).setReg .q .r10 (s.regs.get .r10 + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i201,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i201Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i201 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + 1) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i201Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i72Step {s : Cpu} (h : s.ms = none) :
    X86.step i72 s = (s.setReg .q .rcx (s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i72,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i72Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i72 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = (s.regs.get .r10) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i72Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i30Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i30 p) s = (s.setReg .q .r11 (addr (period p))).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  cases p <;> simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i30Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i30 p) s) :
    At e b (i+6) mem ∧ b.regs.get .r11 = (addr (period p)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i30Step p h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i57Step {s : Cpu} (h : s.ms = none) :
    X86.step i57 s = (s.setReg .q .rax (1)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i57Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i57 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i57Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i66Step {s : Cpu} (h : s.ms = none) :
    X86.step i66 s = (s.setReg .q .r9 (1)).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i66,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i66Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i66 s) :
    At e b (i+6) mem ∧ b.regs.get .r9 = (1) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i66Step h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i301Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i301 p) s = (s.setReg .q .r11 (addr (period p/2))).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  cases p <;> simp [X86.step,i301,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i301Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i301 p) s) :
    At e b (i+6) mem ∧ b.regs.get .r11 = (addr (period p/2)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i301Step p h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem mulExact (x y : Val) : (Value.imulPair .q x y).1 = x*y := by
  let z := Value.sval .q x * Value.sval .q y
  change BitVec.ofNat 64 ((z % (2^128 : Int)).toNat % 2^64) = _
  have mod64 (x : Val) : Value.sval .q x % 2^64 = (x.toNat : Int) := by
    have h := x.isLt
    simp only [Value.sval,uval_q,Size.bits]
    split <;> omega
  have h : (z % (2^128 : Int)).toNat % 2^64 = (x.toNat * y.toNat) % 2^64 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_emod,
      Int.natCast_mul,Int.natCast_pow,show ((2 : Nat) : Int) = 2 from rfl,Int.emod_emod_of_dvd _ (by decide : (2:Int)^64 ∣ 2^128)]
    unfold z
    rw [Int.mul_emod (Value.sval .q x),mod64,mod64]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod]
private theorem i44Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i44 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = s.regs.get .r10 * addr 72 ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i44,step_imulr .q .r11 _ (some (addr 72)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rcx)) (1048576) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+7) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rcx)) (1048576) s.flags)).flags := by
  rw [hb,i0Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i36Step {s : Cpu} (h : s.ms = none) :
    X86.step i36 s = (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i36Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i36 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i36Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i51Step {s : Cpu} (h : s.ms = none) :
    X86.step i51 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (72) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i51,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i51Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i51 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (72) s.flags)).flags := by
  rw [hb,i51Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i75Step {s : Cpu} (h : s.ms = none) :
    X86.step i75 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx &&& s.regs.get .rcx) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i75,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i75Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i75 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx &&& s.regs.get .rcx) s.undefBit.1 s.flags)).flags := by
  rw [hb,i75Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i307Step {s : Cpu} (h : s.ms = none) :
    X86.step i307 s = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i307,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i307Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i307 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i307Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i83Step {s : Cpu} (h : s.ms = none) :
    X86.step i83 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 104)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i83,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i83Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i83 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 104)) s.flags)).flags := by
  rw [hb,i83Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i93Step {s : Cpu} (h : s.ms = none) :
    X86.step i93 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 112)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i93Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i93 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 112)) s.flags)).flags := by
  rw [hb,i93Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i103Step {s : Cpu} (h : s.ms = none) :
    X86.step i103 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 120)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i103,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i103Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i103 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 120)) s.flags)).flags := by
  rw [hb,i103Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i113Step {s : Cpu} (h : s.ms = none) :
    X86.step i113 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 128)) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i113,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i113Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i113 s) :
    At e b (i+7) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 128)) s.flags)).flags := by
  rw [hb,i113Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i126Step {s : Cpu} (h : s.ms = none) :
    X86.step i126 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 136)) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i126,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i126Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i126 s) :
    At e b (i+7) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 136)) s.flags)).flags := by
  rw [hb,i126Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i139Step {s : Cpu} (h : s.ms = none) :
    X86.step i139 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 144)) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i139,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i139Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i139 s) :
    At e b (i+7) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 144)) s.flags)).flags := by
  rw [hb,i139Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i152Step {s : Cpu} (h : s.ms = none) :
    X86.step i152 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 152)) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i152,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i152Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i152 s) :
    At e b (i+7) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 152)) s.flags)).flags := by
  rw [hb,i152Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i165Step {s : Cpu} (h : s.ms = none) :
    X86.step i165 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 160)) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i165,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i165Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i165 s) :
    At e b (i+7) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 160)) s.flags)).flags := by
  rw [hb,i165Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i178Step {s : Cpu} (h : s.ms = none) :
    X86.step i178 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 168)) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i178,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i178Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i178 s) :
    At e b (i+7) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 168)) s.flags)).flags := by
  rw [hb,i178Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump7 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 7 e.cpu.mem) (ht : t = step i7 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 57 else 9) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 9 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (48) = e.base + addr 57 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (48)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨57,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 57 else e.base+addr 9} := by
    rw [ht,i7,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump39 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 39 e.cpu.mem) (ht : t = step i39 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 57 else 41) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 41 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (16) = e.base + addr 57 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (16)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨57,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 57 else e.base+addr 41} := by
    rw [ht,i39,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump55 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 55 e.cpu.mem) (ht : t = step i55 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 63 else 57) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 57 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (6) = e.base + addr 63 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (6)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨63,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 63 else e.base+addr 57} := by
    rw [ht,i55,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump78 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 78 e.cpu.mem) (ht : t = step i78 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 201 else 80) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 80 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (121) = e.base + addr 201 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (121)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨201,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 201 else e.base+addr 80} := by
    rw [ht,i78,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump87 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 87 e.cpu.mem) (ht : t = step i87 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 191 else 89) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 89 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (102) = e.base + addr 191 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (102)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨191,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 191 else e.base+addr 89} := by
    rw [ht,i87,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump97 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 97 e.cpu.mem) (ht : t = step i97 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 191 else 99) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 99 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (92) = e.base + addr 191 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (92)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨191,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 191 else e.base+addr 99} := by
    rw [ht,i97,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump107 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 107 e.cpu.mem) (ht : t = step i107 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 191 else 109) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 109 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (82) = e.base + addr 191 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (82)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨191,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 191 else e.base+addr 109} := by
    rw [ht,i107,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump120 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 120 e.cpu.mem) (ht : t = step i120 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 191 else 122) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 122 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (69) = e.base + addr 191 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (69)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨191,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 191 else e.base+addr 122} := by
    rw [ht,i120,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump133 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 133 e.cpu.mem) (ht : t = step i133 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 191 else 135) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 135 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (56) = e.base + addr 191 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (56)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨191,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 191 else e.base+addr 135} := by
    rw [ht,i133,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump146 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 146 e.cpu.mem) (ht : t = step i146 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 191 else 148) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 148 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (43) = e.base + addr 191 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (43)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨191,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 191 else e.base+addr 148} := by
    rw [ht,i146,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump159 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 159 e.cpu.mem) (ht : t = step i159 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 191 else 161) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 161 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (30) = e.base + addr 191 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (30)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨191,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 191 else e.base+addr 161} := by
    rw [ht,i159,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump172 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 172 e.cpu.mem) (ht : t = step i172 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 191 else 174) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 174 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (17) = e.base + addr 191 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (17)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨191,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 191 else e.base+addr 174} := by
    rw [ht,i172,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump185 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 185 e.cpu.mem) (ht : t = step i185 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 191 else 187) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 187 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (4) = e.base + addr 191 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (4)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨191,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 191 else e.base+addr 187} := by
    rw [ht,i185,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump199 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 199 e.cpu.mem) (ht : t = step i199 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 80 else 201) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 201 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-121) = e.base + addr 80 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-121)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨80,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 80 else e.base+addr 201} := by
    rw [ht,i199,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump310 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes a.preset) e.base mem) (h : At e s 310 mem) (ht : t = step i310 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .be s.flags = decide P) :
    At e t (if P then 429 else 312) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 312 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (117) = e.base + addr 429 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (117)) = true := by
    rw [jump]
    exact (img.2 ⟨429,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 429 else e.base+addr 312} := by
    rw [ht,i310,step_jcc .be _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem i429Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i429Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i429Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
def outLog (e : Env) : Log := (e.base+addr 429,zeroStatus) :: (e.base+addr 431,i431) :: (e.base+addr 434,returnInstr) :: []
def outData (e : Env) (a : Args) : List DataAccess := ⟨true,addr a.out,8⟩ :: returnData e
def adoptLog (e : Env) (a : Args) : Log := (e.base+addr 312,i312) :: (e.base+addr 316,(i316 a.preset)) :: (e.base+addr 323,i323) :: (e.base+addr 327,(i327 a.preset)) :: (e.base+addr 334,i334) :: (e.base+addr 338,(i338 a.preset)) :: (e.base+addr 345,i345) :: (e.base+addr 352,(i352 a.preset)) :: (e.base+addr 359,i359) :: (e.base+addr 366,(i366 a.preset)) :: (e.base+addr 373,i373) :: (e.base+addr 380,(i380 a.preset)) :: (e.base+addr 387,i387) :: (e.base+addr 394,(i394 a.preset)) :: (e.base+addr 401,i401) :: (e.base+addr 408,(i408 a.preset)) :: (e.base+addr 415,i415) :: (e.base+addr 422,(i422 a.preset)) :: outLog e
def adoptData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (src a+8*0),8⟩ :: ⟨true,addr (selected a+8*0),8⟩ :: ⟨false,addr (src a+8*1),8⟩ :: ⟨true,addr (selected a+8*1),8⟩ :: ⟨false,addr (src a+8*2),8⟩ :: ⟨true,addr (selected a+8*2),8⟩ :: ⟨false,addr (src a+8*3),8⟩ :: ⟨true,addr (selected a+8*3),8⟩ :: ⟨false,addr (src a+8*4),8⟩ :: ⟨true,addr (selected a+8*4),8⟩ :: ⟨false,addr (src a+8*5),8⟩ :: ⟨true,addr (selected a+8*5),8⟩ :: ⟨false,addr (src a+8*6),8⟩ :: ⟨true,addr (selected a+8*6),8⟩ :: ⟨false,addr (src a+8*7),8⟩ :: ⟨true,addr (selected a+8*7),8⟩ :: ⟨false,addr (src a+8*8),8⟩ :: ⟨true,addr (selected a+8*8),8⟩ :: outData e a
def selectLog (e : Env) (a : Args) : Log := (e.base+addr 301,(i301 a.preset)) :: (e.base+addr 307,i307) :: (e.base+addr 310,i310) ::
  (if wins a then adoptLog e a else outLog e)
def selectData (e : Env) (a : Args) := if wins a then adoptData e a else outData e a
def appendLog (e : Env) (a : Args) : Log := (e.base+addr 212,i212) :: (e.base+addr 216,i216) :: (e.base+addr 219,i219) :: (e.base+addr 223,i223) :: (e.base+addr 227,i227) :: (e.base+addr 231,i231) :: (e.base+addr 235,i235) :: (e.base+addr 242,i242) :: (e.base+addr 246,i246) :: (e.base+addr 253,i253) :: (e.base+addr 257,i257) :: (e.base+addr 264,i264) :: (e.base+addr 268,i268) :: (e.base+addr 275,i275) :: (e.base+addr 279,i279) :: (e.base+addr 286,i286) :: (e.base+addr 290,i290) :: (e.base+addr 297,i297) :: selectLog e a
def appendData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (src a+8*0),8⟩ :: ⟨true,addr (dst a+8*0),8⟩ :: ⟨false,addr (src a+8*1),8⟩ :: ⟨true,addr (dst a+8*1),8⟩ :: ⟨false,addr (src a+8*2),8⟩ :: ⟨true,addr (dst a+8*2),8⟩ :: ⟨false,addr (src a+8*3),8⟩ :: ⟨true,addr (dst a+8*3),8⟩ :: ⟨false,addr (src a+8*4),8⟩ :: ⟨true,addr (dst a+8*4),8⟩ :: ⟨false,addr (src a+8*5),8⟩ :: ⟨true,addr (dst a+8*5),8⟩ :: ⟨false,addr (src a+8*6),8⟩ :: ⟨true,addr (dst a+8*6),8⟩ :: ⟨false,addr (src a+8*7),8⟩ :: ⟨true,addr (dst a+8*7),8⟩ :: ⟨false,addr (src a+8*8),8⟩ :: ⟨true,addr (dst a+8*8),8⟩ :: selectData e a
def commitLog (e : Env) (a : Args) : Log := (e.base+addr 201,i201) :: (e.base+addr 205,(i205 a.preset)) :: appendLog e a
def commitData (e : Env) (a : Args) : List DataAccess := ⟨true,addr (base a+8),8⟩ :: appendData e a
def bumpLog (e : Env) (rest : Log) : Log := (e.base+addr 191,i191) :: (e.base+addr 195,i195) :: (e.base+addr 199,i199) :: rest
def cmp9 (e : Env) (_ : Args) (_ : Nat) (rest : Log) : Log := (e.base+addr 187,i187) :: bumpLog e rest
def data9 (_ : Args) (_ : Nat) (rest : List DataAccess) := rest
def cmp8 (e : Env) (a : Args) (i : Nat) (rest : Log) : Log :=
  (e.base+addr 174,i174) :: (e.base+addr 178,i178) :: (e.base+addr 185,i185) ::
  (if word (previous a i) 8 = word a.vote 8 then cmp9 e a i rest else bumpLog e rest)
def data8 (a : Args) (i : Nat) (rest : List DataAccess) : List DataAccess :=
  ⟨false,addr (row a i+8*8),8⟩ :: ⟨false,addr (src a+8*8),8⟩ ::
  (if word (previous a i) 8 = word a.vote 8 then data9 a i rest else rest)
def cmp7 (e : Env) (a : Args) (i : Nat) (rest : Log) : Log :=
  (e.base+addr 161,i161) :: (e.base+addr 165,i165) :: (e.base+addr 172,i172) ::
  (if word (previous a i) 7 = word a.vote 7 then cmp8 e a i rest else bumpLog e rest)
def data7 (a : Args) (i : Nat) (rest : List DataAccess) : List DataAccess :=
  ⟨false,addr (row a i+8*7),8⟩ :: ⟨false,addr (src a+8*7),8⟩ ::
  (if word (previous a i) 7 = word a.vote 7 then data8 a i rest else rest)
def cmp6 (e : Env) (a : Args) (i : Nat) (rest : Log) : Log :=
  (e.base+addr 148,i148) :: (e.base+addr 152,i152) :: (e.base+addr 159,i159) ::
  (if word (previous a i) 6 = word a.vote 6 then cmp7 e a i rest else bumpLog e rest)
def data6 (a : Args) (i : Nat) (rest : List DataAccess) : List DataAccess :=
  ⟨false,addr (row a i+8*6),8⟩ :: ⟨false,addr (src a+8*6),8⟩ ::
  (if word (previous a i) 6 = word a.vote 6 then data7 a i rest else rest)
def cmp5 (e : Env) (a : Args) (i : Nat) (rest : Log) : Log :=
  (e.base+addr 135,i135) :: (e.base+addr 139,i139) :: (e.base+addr 146,i146) ::
  (if word (previous a i) 5 = word a.vote 5 then cmp6 e a i rest else bumpLog e rest)
def data5 (a : Args) (i : Nat) (rest : List DataAccess) : List DataAccess :=
  ⟨false,addr (row a i+8*5),8⟩ :: ⟨false,addr (src a+8*5),8⟩ ::
  (if word (previous a i) 5 = word a.vote 5 then data6 a i rest else rest)
def cmp4 (e : Env) (a : Args) (i : Nat) (rest : Log) : Log :=
  (e.base+addr 122,i122) :: (e.base+addr 126,i126) :: (e.base+addr 133,i133) ::
  (if word (previous a i) 4 = word a.vote 4 then cmp5 e a i rest else bumpLog e rest)
def data4 (a : Args) (i : Nat) (rest : List DataAccess) : List DataAccess :=
  ⟨false,addr (row a i+8*4),8⟩ :: ⟨false,addr (src a+8*4),8⟩ ::
  (if word (previous a i) 4 = word a.vote 4 then data5 a i rest else rest)
def cmp3 (e : Env) (a : Args) (i : Nat) (rest : Log) : Log :=
  (e.base+addr 109,i109) :: (e.base+addr 113,i113) :: (e.base+addr 120,i120) ::
  (if word (previous a i) 3 = word a.vote 3 then cmp4 e a i rest else bumpLog e rest)
def data3 (a : Args) (i : Nat) (rest : List DataAccess) : List DataAccess :=
  ⟨false,addr (row a i+8*3),8⟩ :: ⟨false,addr (src a+8*3),8⟩ ::
  (if word (previous a i) 3 = word a.vote 3 then data4 a i rest else rest)
def cmp2 (e : Env) (a : Args) (i : Nat) (rest : Log) : Log :=
  (e.base+addr 99,i99) :: (e.base+addr 103,i103) :: (e.base+addr 107,i107) ::
  (if word (previous a i) 2 = word a.vote 2 then cmp3 e a i rest else bumpLog e rest)
def data2 (a : Args) (i : Nat) (rest : List DataAccess) : List DataAccess :=
  ⟨false,addr (row a i+8*2),8⟩ :: ⟨false,addr (src a+8*2),8⟩ ::
  (if word (previous a i) 2 = word a.vote 2 then data3 a i rest else rest)
def cmp1 (e : Env) (a : Args) (i : Nat) (rest : Log) : Log :=
  (e.base+addr 89,i89) :: (e.base+addr 93,i93) :: (e.base+addr 97,i97) ::
  (if word (previous a i) 1 = word a.vote 1 then cmp2 e a i rest else bumpLog e rest)
def data1 (a : Args) (i : Nat) (rest : List DataAccess) : List DataAccess :=
  ⟨false,addr (row a i+8*1),8⟩ :: ⟨false,addr (src a+8*1),8⟩ ::
  (if word (previous a i) 1 = word a.vote 1 then data2 a i rest else rest)
def cmp0 (e : Env) (a : Args) (i : Nat) (rest : Log) : Log :=
  (e.base+addr 80,i80) :: (e.base+addr 83,i83) :: (e.base+addr 87,i87) ::
  (if word (previous a i) 0 = word a.vote 0 then cmp1 e a i rest else bumpLog e rest)
def data0 (a : Args) (i : Nat) (rest : List DataAccess) : List DataAccess :=
  ⟨false,addr (row a i+8*0),8⟩ :: ⟨false,addr (src a+8*0),8⟩ ::
  (if word (previous a i) 0 = word a.vote 0 then data1 a i rest else rest)
def scanLog (e : Env) (a : Args) (i : Nat) : Nat → Log
  | 0 => commitLog e a
  | n+1 => cmp0 e a i (scanLog e a (i+1) n)
def scanData (e : Env) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => commitData e a
  | n+1 => data0 a i (scanData e a (i+1) n)
def beginLog (e : Env) (a : Args) : Log := (e.base+addr 63,i63) :: (e.base+addr 66,i66) :: (e.base+addr 72,i72) :: (e.base+addr 75,i75) :: (e.base+addr 78,i78) :: scanLog e a 0 a.count
def failLog (e : Env) : Log := (e.base+addr 57,i57) :: (e.base+addr 62,returnInstr) :: []
def roomLog (e : Env) (a : Args) : Log := (e.base+addr 41,i41) :: (e.base+addr 44,i44) :: (e.base+addr 48,i48) :: (e.base+addr 51,i51) :: (e.base+addr 55,i55) ::
  (if 72 ≤ room a then beginLog e a else failLog e)
def roomData (e : Env) (a : Args) := if 72 ≤ room a then scanData e a 0 a.count else returnData e
def boundLog (e : Env) (a : Args) : Log := (e.base+addr 9,(i9 a.preset)) :: (e.base+addr 16,(i16 a.preset)) :: (e.base+addr 23,(i23 a.preset)) :: (e.base+addr 30,(i30 a.preset)) :: (e.base+addr 36,i36) :: (e.base+addr 39,i39) ::
  (if a.count < bound a then roomLog e a else failLog e)
def boundData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (base a),8⟩ :: ⟨false,addr (base a+8),8⟩ :: ⟨false,addr (base a+24),8⟩ ::
  (if a.count < bound a then roomData e a else returnData e)
def trace (e : Env) (_ : Memory) (a : Args) : Log := (e.base+addr 0,i0) :: (e.base+addr 7,i7) ::
  (if 1048576 ≤ a.work then boundLog e a else failLog e)
def accesses (e : Env) (_ : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.scratch,8⟩ :: (if 1048576 ≤ a.work then boundData e a else returnData e)

private theorem output {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s429 : Cpu) (H429 : At e s429 429 s429.mem)
    (out : s429.regs.get .r8 = addr (a.out))
    {k : Nat} (ok : sufficient a) (img429 : bytesLoaded (imageBytes a.preset) e.base s429.mem)
    (pref : Filled m a k s429.mem.read) (n : 9 ≤ k) (w : wins a → 18 ≤ k)
    : Runs e m a s429 (outLog e) (outData e a) := by
  obtain ⟨s431,eq429⟩ : ∃ t, t = step zeroStatus s429 := ⟨_,rfl⟩
  obtain ⟨H431,set429,keep429⟩ := i429Write H429 eq429
  have img431 : bytesLoaded (imageBytes a.preset) e.base s431.mem := by rw [H431.memory];exact img429
  obtain ⟨s434,eq431⟩ : ∃ t, t = step i431 s431 := ⟨_,rfl⟩
  have loc431 : s431.regs.get .r8 + addr (0) = addr (a.out) := by rw [keep429 _ (by decide),out,← BitVec.ofNat_add] <;> rfl
  have obs431 : accessOf i431 s431 = [⟨true,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i431,Ea.addr,Ea.offset] <;> simpa [addr] using loc431
  have val431 : s431.regs.get .rax = addr (0) := by exact set429
  have regs431 : s434.regs = s431.regs := by rw [eq431,i431Step H431.live];rfl
  have H434 : At e s434 434 s434.mem := by
    rw [eq431,i431Step H431.live]
    exact ⟨H431.live,by rw [Cpu.setRip_rip,H431.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H431.regs,H431.direction,H431.fp⟩
  have mem431 : s434.mem = s431.mem.writeSize .q (addr (a.out)) (addr (0)) := by
    rw [eq431,i431Step H431.live,loc431,val431] <;> rfl
  obtain ⟨img434,w431⟩ := write ha img431 (a.out) (0) (he.outFit)
    (by decide) (fun _ h => allowOut ok h)
  rw [← mem431] at img434 w431
  rw [H431.memory] at w431
  have post : Post m a (s434.regs.get .rax).toNat s434.mem.read := by
    rw [regs431,set429]
    exact (pref.output he ok w431).finish he ok n w w431.holds
  have rest := done he ha 434 (by cases a.preset <;> rfl) (by cases a.preset <;> decide) s434 H434 img434 post
  have run431 := prepend ha H431 img431 (op := i431) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq431 rfl rfl rfl obs431 rest
  have run429 := prepend ha H429 img429 (op := zeroStatus) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq429 rfl rfl rfl (items := []) rfl run431
  exact run429

private theorem adopt {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s312 : Cpu) (H312 : At e s312 312 s312.mem)
    (body : s312.regs.get .rsi = addr (a.body))
    (out : s312.regs.get .r8 = addr (a.out))
    (state : s312.regs.get .rdi = addr (a.state))
    (ok : sufficient a) (win : wins a) (img312 : bytesLoaded (imageBytes a.preset) e.base s312.mem)
    (p0 : Filled m a 9 s312.mem.read)
    : Runs e m a s312 (adoptLog e a) (adoptData e a) := by
  have hb := he.bounds
  have hd := he.space ok
  obtain ⟨s316,eq312⟩ : ∃ t, t = step i312 s312 := ⟨_,rfl⟩
  obtain ⟨H316,set312,keep312⟩ := i312Write H312 eq312
  have img316 : bytesLoaded (imageBytes a.preset) e.base s316.mem := by rw [H316.memory];exact img312
  have loc312 : s312.regs.get .rsi + addr 104 = addr (src a+8*0) := by
    rw [body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs312 : accessOf i312 s312 = [⟨false,addr (src a+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i312,Ea.addr,Ea.offset] <;> simpa [addr] using loc312
  have val312 := p0.source he (i := 0) (by decide)
  obtain ⟨s323,eq316⟩ : ∃ t, t = step (i316 a.preset) s316 := ⟨_,rfl⟩
  have loc316 : s316.regs.get .rdi + addr ((field a.preset-72)) = addr (selected a+8*0) := by rw [keep312 .rdi (by decide),state,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl
  have obs316 : accessOf (i316 a.preset) s316 = [⟨true,addr (selected a+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i316,Ea.addr,Ea.offset] <;> simpa [addr] using loc316
  have val316 : s316.regs.get .rdx = addr (word a.vote 0) := by rw [set312,loc312,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val312]
  have regs316 : s323.regs = s316.regs := by rw [eq316,i316Step _ H316.live];rfl
  have H323 : At e s323 323 s323.mem := by
    rw [eq316,i316Step _ H316.live]
    exact ⟨H316.live,by rw [Cpu.setRip_rip,H316.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H316.regs,H316.direction,H316.fp⟩
  have mem316 : s323.mem = s316.mem.writeSize .q (addr (selected a+8*0)) (addr (word a.vote 0)) := by
    rw [eq316,i316Step _ H316.live,loc316,val316] <;> rfl
  obtain ⟨img323,w316⟩ := write ha img316 (selected a+8*0) (word a.vote 0) (by unfold Fits;omega)
    (by rw [← val312];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 0) (by decide) h)
  rw [← mem316] at img323 w316
  rw [H316.memory] at w316
  have p1 := p0.adopt he ok win (i := 0) (by decide) w316
  obtain ⟨s327,eq323⟩ : ∃ t, t = step i323 s323 := ⟨_,rfl⟩
  obtain ⟨H327,set323,keep323⟩ := i323Write H323 eq323
  have img327 : bytesLoaded (imageBytes a.preset) e.base s327.mem := by rw [H327.memory];exact img323
  have loc323 : s323.regs.get .rsi + addr 112 = addr (src a+8*1) := by
    rw [regs316,keep312 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs323 : accessOf i323 s323 = [⟨false,addr (src a+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i323,Ea.addr,Ea.offset] <;> simpa [addr] using loc323
  have val323 := p1.source he (i := 1) (by decide)
  obtain ⟨s334,eq327⟩ : ∃ t, t = step (i327 a.preset) s327 := ⟨_,rfl⟩
  have loc327 : s327.regs.get .rdi + addr ((field a.preset-64)) = addr (selected a+8*1) := by rw [keep323 .rdi (by decide),regs316,keep312 .rdi (by decide),state,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl
  have obs327 : accessOf (i327 a.preset) s327 = [⟨true,addr (selected a+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i327,Ea.addr,Ea.offset] <;> simpa [addr] using loc327
  have val327 : s327.regs.get .rdx = addr (word a.vote 1) := by rw [set323,loc323,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val323]
  have regs327 : s334.regs = s327.regs := by rw [eq327,i327Step _ H327.live];rfl
  have H334 : At e s334 334 s334.mem := by
    rw [eq327,i327Step _ H327.live]
    exact ⟨H327.live,by rw [Cpu.setRip_rip,H327.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H327.regs,H327.direction,H327.fp⟩
  have mem327 : s334.mem = s327.mem.writeSize .q (addr (selected a+8*1)) (addr (word a.vote 1)) := by
    rw [eq327,i327Step _ H327.live,loc327,val327] <;> rfl
  obtain ⟨img334,w327⟩ := write ha img327 (selected a+8*1) (word a.vote 1) (by unfold Fits;omega)
    (by rw [← val323];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 1) (by decide) h)
  rw [← mem327] at img334 w327
  rw [H327.memory] at w327
  have p2 := p1.adopt he ok win (i := 1) (by decide) w327
  obtain ⟨s338,eq334⟩ : ∃ t, t = step i334 s334 := ⟨_,rfl⟩
  obtain ⟨H338,set334,keep334⟩ := i334Write H334 eq334
  have img338 : bytesLoaded (imageBytes a.preset) e.base s338.mem := by rw [H338.memory];exact img334
  have loc334 : s334.regs.get .rsi + addr 120 = addr (src a+8*2) := by
    rw [regs327,keep323 .rsi (by decide),regs316,keep312 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs334 : accessOf i334 s334 = [⟨false,addr (src a+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i334,Ea.addr,Ea.offset] <;> simpa [addr] using loc334
  have val334 := p2.source he (i := 2) (by decide)
  obtain ⟨s345,eq338⟩ : ∃ t, t = step (i338 a.preset) s338 := ⟨_,rfl⟩
  have loc338 : s338.regs.get .rdi + addr ((field a.preset-56)) = addr (selected a+8*2) := by rw [keep334 .rdi (by decide),regs327,keep323 .rdi (by decide),regs316,keep312 .rdi (by decide),state,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl
  have obs338 : accessOf (i338 a.preset) s338 = [⟨true,addr (selected a+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i338,Ea.addr,Ea.offset] <;> simpa [addr] using loc338
  have val338 : s338.regs.get .rdx = addr (word a.vote 2) := by rw [set334,loc334,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val334]
  have regs338 : s345.regs = s338.regs := by rw [eq338,i338Step _ H338.live];rfl
  have H345 : At e s345 345 s345.mem := by
    rw [eq338,i338Step _ H338.live]
    exact ⟨H338.live,by rw [Cpu.setRip_rip,H338.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H338.regs,H338.direction,H338.fp⟩
  have mem338 : s345.mem = s338.mem.writeSize .q (addr (selected a+8*2)) (addr (word a.vote 2)) := by
    rw [eq338,i338Step _ H338.live,loc338,val338] <;> rfl
  obtain ⟨img345,w338⟩ := write ha img338 (selected a+8*2) (word a.vote 2) (by unfold Fits;omega)
    (by rw [← val334];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 2) (by decide) h)
  rw [← mem338] at img345 w338
  rw [H338.memory] at w338
  have p3 := p2.adopt he ok win (i := 2) (by decide) w338
  obtain ⟨s352,eq345⟩ : ∃ t, t = step i345 s345 := ⟨_,rfl⟩
  obtain ⟨H352,set345,keep345⟩ := i345Write H345 eq345
  have img352 : bytesLoaded (imageBytes a.preset) e.base s352.mem := by rw [H352.memory];exact img345
  have loc345 : s345.regs.get .rsi + addr 128 = addr (src a+8*3) := by
    rw [regs338,keep334 .rsi (by decide),regs327,keep323 .rsi (by decide),regs316,keep312 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs345 : accessOf i345 s345 = [⟨false,addr (src a+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i345,Ea.addr,Ea.offset] <;> simpa [addr] using loc345
  have val345 := p3.source he (i := 3) (by decide)
  obtain ⟨s359,eq352⟩ : ∃ t, t = step (i352 a.preset) s352 := ⟨_,rfl⟩
  have loc352 : s352.regs.get .rdi + addr ((field a.preset-48)) = addr (selected a+8*3) := by rw [keep345 .rdi (by decide),regs338,keep334 .rdi (by decide),regs327,keep323 .rdi (by decide),regs316,keep312 .rdi (by decide),state,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl
  have obs352 : accessOf (i352 a.preset) s352 = [⟨true,addr (selected a+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i352,Ea.addr,Ea.offset] <;> simpa [addr] using loc352
  have val352 : s352.regs.get .rdx = addr (word a.vote 3) := by rw [set345,loc345,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val345]
  have regs352 : s359.regs = s352.regs := by rw [eq352,i352Step _ H352.live];rfl
  have H359 : At e s359 359 s359.mem := by
    rw [eq352,i352Step _ H352.live]
    exact ⟨H352.live,by rw [Cpu.setRip_rip,H352.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H352.regs,H352.direction,H352.fp⟩
  have mem352 : s359.mem = s352.mem.writeSize .q (addr (selected a+8*3)) (addr (word a.vote 3)) := by
    rw [eq352,i352Step _ H352.live,loc352,val352] <;> rfl
  obtain ⟨img359,w352⟩ := write ha img352 (selected a+8*3) (word a.vote 3) (by unfold Fits;omega)
    (by rw [← val345];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 3) (by decide) h)
  rw [← mem352] at img359 w352
  rw [H352.memory] at w352
  have p4 := p3.adopt he ok win (i := 3) (by decide) w352
  obtain ⟨s366,eq359⟩ : ∃ t, t = step i359 s359 := ⟨_,rfl⟩
  obtain ⟨H366,set359,keep359⟩ := i359Write H359 eq359
  have img366 : bytesLoaded (imageBytes a.preset) e.base s366.mem := by rw [H366.memory];exact img359
  have loc359 : s359.regs.get .rsi + addr 136 = addr (src a+8*4) := by
    rw [regs352,keep345 .rsi (by decide),regs338,keep334 .rsi (by decide),regs327,keep323 .rsi (by decide),regs316,keep312 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs359 : accessOf i359 s359 = [⟨false,addr (src a+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i359,Ea.addr,Ea.offset] <;> simpa [addr] using loc359
  have val359 := p4.source he (i := 4) (by decide)
  obtain ⟨s373,eq366⟩ : ∃ t, t = step (i366 a.preset) s366 := ⟨_,rfl⟩
  have loc366 : s366.regs.get .rdi + addr ((field a.preset-40)) = addr (selected a+8*4) := by rw [keep359 .rdi (by decide),regs352,keep345 .rdi (by decide),regs338,keep334 .rdi (by decide),regs327,keep323 .rdi (by decide),regs316,keep312 .rdi (by decide),state,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl
  have obs366 : accessOf (i366 a.preset) s366 = [⟨true,addr (selected a+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i366,Ea.addr,Ea.offset] <;> simpa [addr] using loc366
  have val366 : s366.regs.get .rdx = addr (word a.vote 4) := by rw [set359,loc359,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val359]
  have regs366 : s373.regs = s366.regs := by rw [eq366,i366Step _ H366.live];rfl
  have H373 : At e s373 373 s373.mem := by
    rw [eq366,i366Step _ H366.live]
    exact ⟨H366.live,by rw [Cpu.setRip_rip,H366.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H366.regs,H366.direction,H366.fp⟩
  have mem366 : s373.mem = s366.mem.writeSize .q (addr (selected a+8*4)) (addr (word a.vote 4)) := by
    rw [eq366,i366Step _ H366.live,loc366,val366] <;> rfl
  obtain ⟨img373,w366⟩ := write ha img366 (selected a+8*4) (word a.vote 4) (by unfold Fits;omega)
    (by rw [← val359];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 4) (by decide) h)
  rw [← mem366] at img373 w366
  rw [H366.memory] at w366
  have p5 := p4.adopt he ok win (i := 4) (by decide) w366
  obtain ⟨s380,eq373⟩ : ∃ t, t = step i373 s373 := ⟨_,rfl⟩
  obtain ⟨H380,set373,keep373⟩ := i373Write H373 eq373
  have img380 : bytesLoaded (imageBytes a.preset) e.base s380.mem := by rw [H380.memory];exact img373
  have loc373 : s373.regs.get .rsi + addr 144 = addr (src a+8*5) := by
    rw [regs366,keep359 .rsi (by decide),regs352,keep345 .rsi (by decide),regs338,keep334 .rsi (by decide),regs327,keep323 .rsi (by decide),regs316,keep312 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs373 : accessOf i373 s373 = [⟨false,addr (src a+8*5),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i373,Ea.addr,Ea.offset] <;> simpa [addr] using loc373
  have val373 := p5.source he (i := 5) (by decide)
  obtain ⟨s387,eq380⟩ : ∃ t, t = step (i380 a.preset) s380 := ⟨_,rfl⟩
  have loc380 : s380.regs.get .rdi + addr ((field a.preset-32)) = addr (selected a+8*5) := by rw [keep373 .rdi (by decide),regs366,keep359 .rdi (by decide),regs352,keep345 .rdi (by decide),regs338,keep334 .rdi (by decide),regs327,keep323 .rdi (by decide),regs316,keep312 .rdi (by decide),state,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl
  have obs380 : accessOf (i380 a.preset) s380 = [⟨true,addr (selected a+8*5),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i380,Ea.addr,Ea.offset] <;> simpa [addr] using loc380
  have val380 : s380.regs.get .rdx = addr (word a.vote 5) := by rw [set373,loc373,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val373]
  have regs380 : s387.regs = s380.regs := by rw [eq380,i380Step _ H380.live];rfl
  have H387 : At e s387 387 s387.mem := by
    rw [eq380,i380Step _ H380.live]
    exact ⟨H380.live,by rw [Cpu.setRip_rip,H380.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H380.regs,H380.direction,H380.fp⟩
  have mem380 : s387.mem = s380.mem.writeSize .q (addr (selected a+8*5)) (addr (word a.vote 5)) := by
    rw [eq380,i380Step _ H380.live,loc380,val380] <;> rfl
  obtain ⟨img387,w380⟩ := write ha img380 (selected a+8*5) (word a.vote 5) (by unfold Fits;omega)
    (by rw [← val373];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 5) (by decide) h)
  rw [← mem380] at img387 w380
  rw [H380.memory] at w380
  have p6 := p5.adopt he ok win (i := 5) (by decide) w380
  obtain ⟨s394,eq387⟩ : ∃ t, t = step i387 s387 := ⟨_,rfl⟩
  obtain ⟨H394,set387,keep387⟩ := i387Write H387 eq387
  have img394 : bytesLoaded (imageBytes a.preset) e.base s394.mem := by rw [H394.memory];exact img387
  have loc387 : s387.regs.get .rsi + addr 152 = addr (src a+8*6) := by
    rw [regs380,keep373 .rsi (by decide),regs366,keep359 .rsi (by decide),regs352,keep345 .rsi (by decide),regs338,keep334 .rsi (by decide),regs327,keep323 .rsi (by decide),regs316,keep312 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs387 : accessOf i387 s387 = [⟨false,addr (src a+8*6),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i387,Ea.addr,Ea.offset] <;> simpa [addr] using loc387
  have val387 := p6.source he (i := 6) (by decide)
  obtain ⟨s401,eq394⟩ : ∃ t, t = step (i394 a.preset) s394 := ⟨_,rfl⟩
  have loc394 : s394.regs.get .rdi + addr ((field a.preset-24)) = addr (selected a+8*6) := by rw [keep387 .rdi (by decide),regs380,keep373 .rdi (by decide),regs366,keep359 .rdi (by decide),regs352,keep345 .rdi (by decide),regs338,keep334 .rdi (by decide),regs327,keep323 .rdi (by decide),regs316,keep312 .rdi (by decide),state,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl
  have obs394 : accessOf (i394 a.preset) s394 = [⟨true,addr (selected a+8*6),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i394,Ea.addr,Ea.offset] <;> simpa [addr] using loc394
  have val394 : s394.regs.get .rdx = addr (word a.vote 6) := by rw [set387,loc387,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val387]
  have regs394 : s401.regs = s394.regs := by rw [eq394,i394Step _ H394.live];rfl
  have H401 : At e s401 401 s401.mem := by
    rw [eq394,i394Step _ H394.live]
    exact ⟨H394.live,by rw [Cpu.setRip_rip,H394.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H394.regs,H394.direction,H394.fp⟩
  have mem394 : s401.mem = s394.mem.writeSize .q (addr (selected a+8*6)) (addr (word a.vote 6)) := by
    rw [eq394,i394Step _ H394.live,loc394,val394] <;> rfl
  obtain ⟨img401,w394⟩ := write ha img394 (selected a+8*6) (word a.vote 6) (by unfold Fits;omega)
    (by rw [← val387];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 6) (by decide) h)
  rw [← mem394] at img401 w394
  rw [H394.memory] at w394
  have p7 := p6.adopt he ok win (i := 6) (by decide) w394
  obtain ⟨s408,eq401⟩ : ∃ t, t = step i401 s401 := ⟨_,rfl⟩
  obtain ⟨H408,set401,keep401⟩ := i401Write H401 eq401
  have img408 : bytesLoaded (imageBytes a.preset) e.base s408.mem := by rw [H408.memory];exact img401
  have loc401 : s401.regs.get .rsi + addr 160 = addr (src a+8*7) := by
    rw [regs394,keep387 .rsi (by decide),regs380,keep373 .rsi (by decide),regs366,keep359 .rsi (by decide),regs352,keep345 .rsi (by decide),regs338,keep334 .rsi (by decide),regs327,keep323 .rsi (by decide),regs316,keep312 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs401 : accessOf i401 s401 = [⟨false,addr (src a+8*7),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i401,Ea.addr,Ea.offset] <;> simpa [addr] using loc401
  have val401 := p7.source he (i := 7) (by decide)
  obtain ⟨s415,eq408⟩ : ∃ t, t = step (i408 a.preset) s408 := ⟨_,rfl⟩
  have loc408 : s408.regs.get .rdi + addr ((field a.preset-16)) = addr (selected a+8*7) := by rw [keep401 .rdi (by decide),regs394,keep387 .rdi (by decide),regs380,keep373 .rdi (by decide),regs366,keep359 .rdi (by decide),regs352,keep345 .rdi (by decide),regs338,keep334 .rdi (by decide),regs327,keep323 .rdi (by decide),regs316,keep312 .rdi (by decide),state,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl
  have obs408 : accessOf (i408 a.preset) s408 = [⟨true,addr (selected a+8*7),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i408,Ea.addr,Ea.offset] <;> simpa [addr] using loc408
  have val408 : s408.regs.get .rdx = addr (word a.vote 7) := by rw [set401,loc401,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val401]
  have regs408 : s415.regs = s408.regs := by rw [eq408,i408Step _ H408.live];rfl
  have H415 : At e s415 415 s415.mem := by
    rw [eq408,i408Step _ H408.live]
    exact ⟨H408.live,by rw [Cpu.setRip_rip,H408.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H408.regs,H408.direction,H408.fp⟩
  have mem408 : s415.mem = s408.mem.writeSize .q (addr (selected a+8*7)) (addr (word a.vote 7)) := by
    rw [eq408,i408Step _ H408.live,loc408,val408] <;> rfl
  obtain ⟨img415,w408⟩ := write ha img408 (selected a+8*7) (word a.vote 7) (by unfold Fits;omega)
    (by rw [← val401];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 7) (by decide) h)
  rw [← mem408] at img415 w408
  rw [H408.memory] at w408
  have p8 := p7.adopt he ok win (i := 7) (by decide) w408
  obtain ⟨s422,eq415⟩ : ∃ t, t = step i415 s415 := ⟨_,rfl⟩
  obtain ⟨H422,set415,keep415⟩ := i415Write H415 eq415
  have img422 : bytesLoaded (imageBytes a.preset) e.base s422.mem := by rw [H422.memory];exact img415
  have loc415 : s415.regs.get .rsi + addr 168 = addr (src a+8*8) := by
    rw [regs408,keep401 .rsi (by decide),regs394,keep387 .rsi (by decide),regs380,keep373 .rsi (by decide),regs366,keep359 .rsi (by decide),regs352,keep345 .rsi (by decide),regs338,keep334 .rsi (by decide),regs327,keep323 .rsi (by decide),regs316,keep312 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs415 : accessOf i415 s415 = [⟨false,addr (src a+8*8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i415,Ea.addr,Ea.offset] <;> simpa [addr] using loc415
  have val415 := p8.source he (i := 8) (by decide)
  obtain ⟨s429,eq422⟩ : ∃ t, t = step (i422 a.preset) s422 := ⟨_,rfl⟩
  have loc422 : s422.regs.get .rdi + addr ((field a.preset-8)) = addr (selected a+8*8) := by rw [keep415 .rdi (by decide),regs408,keep401 .rdi (by decide),regs394,keep387 .rdi (by decide),regs380,keep373 .rdi (by decide),regs366,keep359 .rdi (by decide),regs352,keep345 .rdi (by decide),regs338,keep334 .rdi (by decide),regs327,keep323 .rdi (by decide),regs316,keep312 .rdi (by decide),state,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl
  have obs422 : accessOf (i422 a.preset) s422 = [⟨true,addr (selected a+8*8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i422,Ea.addr,Ea.offset] <;> simpa [addr] using loc422
  have val422 : s422.regs.get .rdx = addr (word a.vote 8) := by rw [set415,loc415,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val415]
  have regs422 : s429.regs = s422.regs := by rw [eq422,i422Step _ H422.live];rfl
  have H429 : At e s429 429 s429.mem := by
    rw [eq422,i422Step _ H422.live]
    exact ⟨H422.live,by rw [Cpu.setRip_rip,H422.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H422.regs,H422.direction,H422.fp⟩
  have mem422 : s429.mem = s422.mem.writeSize .q (addr (selected a+8*8)) (addr (word a.vote 8)) := by
    rw [eq422,i422Step _ H422.live,loc422,val422] <;> rfl
  obtain ⟨img429,w422⟩ := write ha img422 (selected a+8*8) (word a.vote 8) (by unfold Fits;omega)
    (by rw [← val415];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 8) (by decide) h)
  rw [← mem422] at img429 w422
  rw [H422.memory] at w422
  have p9 := p8.adopt he ok win (i := 8) (by decide) w422
  have rest := output he ha _ H429 (by rw [regs422,keep415 .r8 (by decide),regs408,keep401 .r8 (by decide),regs394,keep387 .r8 (by decide),regs380,keep373 .r8 (by decide),regs366,keep359 .r8 (by decide),regs352,keep345 .r8 (by decide),regs338,keep334 .r8 (by decide),regs327,keep323 .r8 (by decide),regs316,keep312 .r8 (by decide),out]) ok img429 p9 (by decide) (fun _ => by decide)
  have run422 := prepend ha H422 img422 (op := (i422 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq422 rfl rfl rfl obs422 rest
  have run415 := prepend ha H415 img415 (op := i415) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq415 rfl rfl rfl obs415 run422
  have run408 := prepend ha H408 img408 (op := (i408 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq408 rfl rfl rfl obs408 run415
  have run401 := prepend ha H401 img401 (op := i401) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq401 rfl rfl rfl obs401 run408
  have run394 := prepend ha H394 img394 (op := (i394 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq394 rfl rfl rfl obs394 run401
  have run387 := prepend ha H387 img387 (op := i387) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq387 rfl rfl rfl obs387 run394
  have run380 := prepend ha H380 img380 (op := (i380 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq380 rfl rfl rfl obs380 run387
  have run373 := prepend ha H373 img373 (op := i373) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq373 rfl rfl rfl obs373 run380
  have run366 := prepend ha H366 img366 (op := (i366 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq366 rfl rfl rfl obs366 run373
  have run359 := prepend ha H359 img359 (op := i359) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq359 rfl rfl rfl obs359 run366
  have run352 := prepend ha H352 img352 (op := (i352 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq352 rfl rfl rfl obs352 run359
  have run345 := prepend ha H345 img345 (op := i345) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq345 rfl rfl rfl obs345 run352
  have run338 := prepend ha H338 img338 (op := (i338 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq338 rfl rfl rfl obs338 run345
  have run334 := prepend ha H334 img334 (op := i334) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq334 rfl rfl rfl obs334 run338
  have run327 := prepend ha H327 img327 (op := (i327 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq327 rfl rfl rfl obs327 run334
  have run323 := prepend ha H323 img323 (op := i323) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq323 rfl rfl rfl obs323 run327
  have run316 := prepend ha H316 img316 (op := (i316 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq316 rfl rfl rfl obs316 run323
  have run312 := prepend ha H312 img312 (op := i312) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq312 rfl rfl rfl obs312 run316
  exact run312
private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega
private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem selectVote {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s301 : Cpu) (H301 : At e s301 301 s301.mem)
    (body : s301.regs.get .rsi = addr (a.body))
    (out : s301.regs.get .r8 = addr (a.out))
    (state : s301.regs.get .rdi = addr (a.state))
    (votes : s301.regs.get .r9 = addr (tally a a.count))
    (ok : sufficient a) (img301 : bytesLoaded (imageBytes a.preset) e.base s301.mem)
    (pref : Filled m a 9 s301.mem.read)
    : Runs e m a s301 (selectLog e a) (selectData e a) := by
  have hb := he.bounds
  have ht := tallyBound a a.count
  obtain ⟨s307,eq301⟩ : ∃ t, t = step (i301 a.preset) s301 := ⟨_,rfl⟩
  obtain ⟨H307,set301,keep301⟩ := i301Write a.preset H301 eq301
  have img307 : bytesLoaded (imageBytes a.preset) e.base s307.mem := by rw [H307.memory];exact img301
  obtain ⟨s310,eq307⟩ : ∃ t, t = step i307 s307 := ⟨_,rfl⟩
  obtain ⟨H310,regs307,flags307⟩ := i307Write H307 eq307
  have img310 : bytesLoaded (imageBytes a.preset) e.base s310.mem := by rw [H310.memory];exact img301
  obtain ⟨s312,eq310⟩ : ∃ t, t = step i310 s310 := ⟨_,rfl⟩
  have test : Cc.eval .be s310.flags = decide (¬wins a) := by
    rw [flags307]
    have zf := cc_eq (s307.regs.get .r9) (s307.regs.get .r11) s307.flags
    change (Flags.sub .q _ _ _).zf = _ at zf
    have high : s307.regs.get .r11 = addr (bound a/2) := set301
    have val : s307.regs.get .r9 = addr (tally a a.count) := (keep301 _ (by decide)).trans votes
    have big : tally a a.count < 2^64 := by omega
    have small : bound a/2 < 2^64 := by omega
    simp only [Cpu.setFlags,Cc.eval,zf]
    simp only [Flags.sub,Flags.subCF,uval_q,val,high,BitVec.toNat_ofNat,Nat.mod_eq_of_lt big,Nat.mod_eq_of_lt small]
    apply Bool.eq_iff_iff.mpr
    simp [wins,natEq _ _ big small] <;> omega
  obtain ⟨H312,regs310⟩ := jump310 ha img301 H310 eq310 _ test
  have hm : s312.mem.read = s301.mem.read := congrArg Mem.read H312.memory
  have img312 : bytesLoaded (imageBytes a.preset) e.base s312.mem := by rw [H312.memory];exact img301
  have pref' : Filled m a 9 s312.mem.read := hm.symm ▸ pref
  have tail : Runs e m a s312 (if wins a then adoptLog e a else outLog e) (selectData e a) := by
    unfold selectData
    rw [ite_not] at H312
    by_cases win : wins a
    · rw [ite_eq_left win] at H312 ⊢
      rw [ite_eq_left win]
      exact adopt he ha _ ⟨H312.live,H312.pc,rfl,H312.regs,H312.direction,H312.fp⟩ (by rw [regs310,regs307,keep301 .rsi (by decide),body]) (by rw [regs310,regs307,keep301 .r8 (by decide),out]) (by rw [regs310,regs307,keep301 .rdi (by decide),state]) ok win img312 pref'
    · rw [ite_eq_right win] at H312 ⊢
      rw [ite_eq_right win]
      exact output he ha _ ⟨H312.live,H312.pc,rfl,H312.regs,H312.direction,H312.fp⟩ (by rw [regs310,regs307,keep301 .r8 (by decide),out]) ok img312 pref' (by decide) (fun w => (win w).elim)
  have rest := tail
  have run310 := prepend ha H310 img310 (op := i310) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq310 rfl rfl rfl (items := []) rfl rest
  have run307 := prepend ha H307 img307 (op := i307) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq307 rfl rfl rfl (items := []) rfl run310
  have run301 := prepend ha H301 img301 (op := (i301 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq301 rfl rfl rfl (items := []) rfl run307
  exact run301

private theorem append {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s212 : Cpu) (H212 : At e s212 212 s212.mem)
    (body : s212.regs.get .rsi = addr (a.body))
    (out : s212.regs.get .r8 = addr (a.out))
    (state : s212.regs.get .rdi = addr (a.state))
    (dest : s212.regs.get .rax = addr (dst a))
    (votes : s212.regs.get .r9 = addr (tally a a.count))
    (ok : sufficient a) (img212 : bytesLoaded (imageBytes a.preset) e.base s212.mem)
    (p0 : Filled m a 0 s212.mem.read)
    : Runs e m a s212 (appendLog e a) (appendData e a) := by
  have hb := he.bounds
  have hd := he.space ok
  obtain ⟨s216,eq212⟩ : ∃ t, t = step i212 s212 := ⟨_,rfl⟩
  obtain ⟨H216,set212,keep212⟩ := i212Write H212 eq212
  have img216 : bytesLoaded (imageBytes a.preset) e.base s216.mem := by rw [H216.memory];exact img212
  have loc212 : s212.regs.get .rsi + addr 104 = addr (src a+8*0) := by
    rw [body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs212 : accessOf i212 s212 = [⟨false,addr (src a+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i212,Ea.addr,Ea.offset] <;> simpa [addr] using loc212
  have val212 := p0.source he (i := 0) (by decide)
  obtain ⟨s219,eq216⟩ : ∃ t, t = step i216 s216 := ⟨_,rfl⟩
  have loc216 : s216.regs.get .rax + addr (0) = addr (dst a+8*0) := by rw [keep212 .rax (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs216 : accessOf i216 s216 = [⟨true,addr (dst a+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i216,Ea.addr,Ea.offset] <;> simpa [addr] using loc216
  have val216 : s216.regs.get .rdx = addr (word a.vote 0) := by rw [set212,loc212,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val212]
  have regs216 : s219.regs = s216.regs := by rw [eq216,i216Step H216.live];rfl
  have H219 : At e s219 219 s219.mem := by
    rw [eq216,i216Step H216.live]
    exact ⟨H216.live,by rw [Cpu.setRip_rip,H216.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H216.regs,H216.direction,H216.fp⟩
  have mem216 : s219.mem = s216.mem.writeSize .q (addr (dst a+8*0)) (addr (word a.vote 0)) := by
    rw [eq216,i216Step H216.live,loc216,val216] <;> rfl
  obtain ⟨img219,w216⟩ := write ha img216 (dst a+8*0) (word a.vote 0) (by unfold Fits;omega)
    (by rw [← val212];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 0) (by decide) h)
  rw [← mem216] at img219 w216
  rw [H216.memory] at w216
  have p1 := p0.append he ok (i := 0) (by decide) w216
  obtain ⟨s223,eq219⟩ : ∃ t, t = step i219 s219 := ⟨_,rfl⟩
  obtain ⟨H223,set219,keep219⟩ := i219Write H219 eq219
  have img223 : bytesLoaded (imageBytes a.preset) e.base s223.mem := by rw [H223.memory];exact img219
  have loc219 : s219.regs.get .rsi + addr 112 = addr (src a+8*1) := by
    rw [regs216,keep212 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs219 : accessOf i219 s219 = [⟨false,addr (src a+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i219,Ea.addr,Ea.offset] <;> simpa [addr] using loc219
  have val219 := p1.source he (i := 1) (by decide)
  obtain ⟨s227,eq223⟩ : ∃ t, t = step i223 s223 := ⟨_,rfl⟩
  have loc223 : s223.regs.get .rax + addr (8) = addr (dst a+8*1) := by rw [keep219 .rax (by decide),regs216,keep212 .rax (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs223 : accessOf i223 s223 = [⟨true,addr (dst a+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i223,Ea.addr,Ea.offset] <;> simpa [addr] using loc223
  have val223 : s223.regs.get .rdx = addr (word a.vote 1) := by rw [set219,loc219,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val219]
  have regs223 : s227.regs = s223.regs := by rw [eq223,i223Step H223.live];rfl
  have H227 : At e s227 227 s227.mem := by
    rw [eq223,i223Step H223.live]
    exact ⟨H223.live,by rw [Cpu.setRip_rip,H223.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H223.regs,H223.direction,H223.fp⟩
  have mem223 : s227.mem = s223.mem.writeSize .q (addr (dst a+8*1)) (addr (word a.vote 1)) := by
    rw [eq223,i223Step H223.live,loc223,val223] <;> rfl
  obtain ⟨img227,w223⟩ := write ha img223 (dst a+8*1) (word a.vote 1) (by unfold Fits;omega)
    (by rw [← val219];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 1) (by decide) h)
  rw [← mem223] at img227 w223
  rw [H223.memory] at w223
  have p2 := p1.append he ok (i := 1) (by decide) w223
  obtain ⟨s231,eq227⟩ : ∃ t, t = step i227 s227 := ⟨_,rfl⟩
  obtain ⟨H231,set227,keep227⟩ := i227Write H227 eq227
  have img231 : bytesLoaded (imageBytes a.preset) e.base s231.mem := by rw [H231.memory];exact img227
  have loc227 : s227.regs.get .rsi + addr 120 = addr (src a+8*2) := by
    rw [regs223,keep219 .rsi (by decide),regs216,keep212 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs227 : accessOf i227 s227 = [⟨false,addr (src a+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i227,Ea.addr,Ea.offset] <;> simpa [addr] using loc227
  have val227 := p2.source he (i := 2) (by decide)
  obtain ⟨s235,eq231⟩ : ∃ t, t = step i231 s231 := ⟨_,rfl⟩
  have loc231 : s231.regs.get .rax + addr (16) = addr (dst a+8*2) := by rw [keep227 .rax (by decide),regs223,keep219 .rax (by decide),regs216,keep212 .rax (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs231 : accessOf i231 s231 = [⟨true,addr (dst a+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i231,Ea.addr,Ea.offset] <;> simpa [addr] using loc231
  have val231 : s231.regs.get .rdx = addr (word a.vote 2) := by rw [set227,loc227,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val227]
  have regs231 : s235.regs = s231.regs := by rw [eq231,i231Step H231.live];rfl
  have H235 : At e s235 235 s235.mem := by
    rw [eq231,i231Step H231.live]
    exact ⟨H231.live,by rw [Cpu.setRip_rip,H231.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H231.regs,H231.direction,H231.fp⟩
  have mem231 : s235.mem = s231.mem.writeSize .q (addr (dst a+8*2)) (addr (word a.vote 2)) := by
    rw [eq231,i231Step H231.live,loc231,val231] <;> rfl
  obtain ⟨img235,w231⟩ := write ha img231 (dst a+8*2) (word a.vote 2) (by unfold Fits;omega)
    (by rw [← val227];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 2) (by decide) h)
  rw [← mem231] at img235 w231
  rw [H231.memory] at w231
  have p3 := p2.append he ok (i := 2) (by decide) w231
  obtain ⟨s242,eq235⟩ : ∃ t, t = step i235 s235 := ⟨_,rfl⟩
  obtain ⟨H242,set235,keep235⟩ := i235Write H235 eq235
  have img242 : bytesLoaded (imageBytes a.preset) e.base s242.mem := by rw [H242.memory];exact img235
  have loc235 : s235.regs.get .rsi + addr 128 = addr (src a+8*3) := by
    rw [regs231,keep227 .rsi (by decide),regs223,keep219 .rsi (by decide),regs216,keep212 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs235 : accessOf i235 s235 = [⟨false,addr (src a+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i235,Ea.addr,Ea.offset] <;> simpa [addr] using loc235
  have val235 := p3.source he (i := 3) (by decide)
  obtain ⟨s246,eq242⟩ : ∃ t, t = step i242 s242 := ⟨_,rfl⟩
  have loc242 : s242.regs.get .rax + addr (24) = addr (dst a+8*3) := by rw [keep235 .rax (by decide),regs231,keep227 .rax (by decide),regs223,keep219 .rax (by decide),regs216,keep212 .rax (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs242 : accessOf i242 s242 = [⟨true,addr (dst a+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i242,Ea.addr,Ea.offset] <;> simpa [addr] using loc242
  have val242 : s242.regs.get .rdx = addr (word a.vote 3) := by rw [set235,loc235,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val235]
  have regs242 : s246.regs = s242.regs := by rw [eq242,i242Step H242.live];rfl
  have H246 : At e s246 246 s246.mem := by
    rw [eq242,i242Step H242.live]
    exact ⟨H242.live,by rw [Cpu.setRip_rip,H242.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H242.regs,H242.direction,H242.fp⟩
  have mem242 : s246.mem = s242.mem.writeSize .q (addr (dst a+8*3)) (addr (word a.vote 3)) := by
    rw [eq242,i242Step H242.live,loc242,val242] <;> rfl
  obtain ⟨img246,w242⟩ := write ha img242 (dst a+8*3) (word a.vote 3) (by unfold Fits;omega)
    (by rw [← val235];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 3) (by decide) h)
  rw [← mem242] at img246 w242
  rw [H242.memory] at w242
  have p4 := p3.append he ok (i := 3) (by decide) w242
  obtain ⟨s253,eq246⟩ : ∃ t, t = step i246 s246 := ⟨_,rfl⟩
  obtain ⟨H253,set246,keep246⟩ := i246Write H246 eq246
  have img253 : bytesLoaded (imageBytes a.preset) e.base s253.mem := by rw [H253.memory];exact img246
  have loc246 : s246.regs.get .rsi + addr 136 = addr (src a+8*4) := by
    rw [regs242,keep235 .rsi (by decide),regs231,keep227 .rsi (by decide),regs223,keep219 .rsi (by decide),regs216,keep212 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs246 : accessOf i246 s246 = [⟨false,addr (src a+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i246,Ea.addr,Ea.offset] <;> simpa [addr] using loc246
  have val246 := p4.source he (i := 4) (by decide)
  obtain ⟨s257,eq253⟩ : ∃ t, t = step i253 s253 := ⟨_,rfl⟩
  have loc253 : s253.regs.get .rax + addr (32) = addr (dst a+8*4) := by rw [keep246 .rax (by decide),regs242,keep235 .rax (by decide),regs231,keep227 .rax (by decide),regs223,keep219 .rax (by decide),regs216,keep212 .rax (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs253 : accessOf i253 s253 = [⟨true,addr (dst a+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i253,Ea.addr,Ea.offset] <;> simpa [addr] using loc253
  have val253 : s253.regs.get .rdx = addr (word a.vote 4) := by rw [set246,loc246,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val246]
  have regs253 : s257.regs = s253.regs := by rw [eq253,i253Step H253.live];rfl
  have H257 : At e s257 257 s257.mem := by
    rw [eq253,i253Step H253.live]
    exact ⟨H253.live,by rw [Cpu.setRip_rip,H253.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H253.regs,H253.direction,H253.fp⟩
  have mem253 : s257.mem = s253.mem.writeSize .q (addr (dst a+8*4)) (addr (word a.vote 4)) := by
    rw [eq253,i253Step H253.live,loc253,val253] <;> rfl
  obtain ⟨img257,w253⟩ := write ha img253 (dst a+8*4) (word a.vote 4) (by unfold Fits;omega)
    (by rw [← val246];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 4) (by decide) h)
  rw [← mem253] at img257 w253
  rw [H253.memory] at w253
  have p5 := p4.append he ok (i := 4) (by decide) w253
  obtain ⟨s264,eq257⟩ : ∃ t, t = step i257 s257 := ⟨_,rfl⟩
  obtain ⟨H264,set257,keep257⟩ := i257Write H257 eq257
  have img264 : bytesLoaded (imageBytes a.preset) e.base s264.mem := by rw [H264.memory];exact img257
  have loc257 : s257.regs.get .rsi + addr 144 = addr (src a+8*5) := by
    rw [regs253,keep246 .rsi (by decide),regs242,keep235 .rsi (by decide),regs231,keep227 .rsi (by decide),regs223,keep219 .rsi (by decide),regs216,keep212 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs257 : accessOf i257 s257 = [⟨false,addr (src a+8*5),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i257,Ea.addr,Ea.offset] <;> simpa [addr] using loc257
  have val257 := p5.source he (i := 5) (by decide)
  obtain ⟨s268,eq264⟩ : ∃ t, t = step i264 s264 := ⟨_,rfl⟩
  have loc264 : s264.regs.get .rax + addr (40) = addr (dst a+8*5) := by rw [keep257 .rax (by decide),regs253,keep246 .rax (by decide),regs242,keep235 .rax (by decide),regs231,keep227 .rax (by decide),regs223,keep219 .rax (by decide),regs216,keep212 .rax (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs264 : accessOf i264 s264 = [⟨true,addr (dst a+8*5),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i264,Ea.addr,Ea.offset] <;> simpa [addr] using loc264
  have val264 : s264.regs.get .rdx = addr (word a.vote 5) := by rw [set257,loc257,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val257]
  have regs264 : s268.regs = s264.regs := by rw [eq264,i264Step H264.live];rfl
  have H268 : At e s268 268 s268.mem := by
    rw [eq264,i264Step H264.live]
    exact ⟨H264.live,by rw [Cpu.setRip_rip,H264.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H264.regs,H264.direction,H264.fp⟩
  have mem264 : s268.mem = s264.mem.writeSize .q (addr (dst a+8*5)) (addr (word a.vote 5)) := by
    rw [eq264,i264Step H264.live,loc264,val264] <;> rfl
  obtain ⟨img268,w264⟩ := write ha img264 (dst a+8*5) (word a.vote 5) (by unfold Fits;omega)
    (by rw [← val257];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 5) (by decide) h)
  rw [← mem264] at img268 w264
  rw [H264.memory] at w264
  have p6 := p5.append he ok (i := 5) (by decide) w264
  obtain ⟨s275,eq268⟩ : ∃ t, t = step i268 s268 := ⟨_,rfl⟩
  obtain ⟨H275,set268,keep268⟩ := i268Write H268 eq268
  have img275 : bytesLoaded (imageBytes a.preset) e.base s275.mem := by rw [H275.memory];exact img268
  have loc268 : s268.regs.get .rsi + addr 152 = addr (src a+8*6) := by
    rw [regs264,keep257 .rsi (by decide),regs253,keep246 .rsi (by decide),regs242,keep235 .rsi (by decide),regs231,keep227 .rsi (by decide),regs223,keep219 .rsi (by decide),regs216,keep212 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs268 : accessOf i268 s268 = [⟨false,addr (src a+8*6),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i268,Ea.addr,Ea.offset] <;> simpa [addr] using loc268
  have val268 := p6.source he (i := 6) (by decide)
  obtain ⟨s279,eq275⟩ : ∃ t, t = step i275 s275 := ⟨_,rfl⟩
  have loc275 : s275.regs.get .rax + addr (48) = addr (dst a+8*6) := by rw [keep268 .rax (by decide),regs264,keep257 .rax (by decide),regs253,keep246 .rax (by decide),regs242,keep235 .rax (by decide),regs231,keep227 .rax (by decide),regs223,keep219 .rax (by decide),regs216,keep212 .rax (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs275 : accessOf i275 s275 = [⟨true,addr (dst a+8*6),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i275,Ea.addr,Ea.offset] <;> simpa [addr] using loc275
  have val275 : s275.regs.get .rdx = addr (word a.vote 6) := by rw [set268,loc268,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val268]
  have regs275 : s279.regs = s275.regs := by rw [eq275,i275Step H275.live];rfl
  have H279 : At e s279 279 s279.mem := by
    rw [eq275,i275Step H275.live]
    exact ⟨H275.live,by rw [Cpu.setRip_rip,H275.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H275.regs,H275.direction,H275.fp⟩
  have mem275 : s279.mem = s275.mem.writeSize .q (addr (dst a+8*6)) (addr (word a.vote 6)) := by
    rw [eq275,i275Step H275.live,loc275,val275] <;> rfl
  obtain ⟨img279,w275⟩ := write ha img275 (dst a+8*6) (word a.vote 6) (by unfold Fits;omega)
    (by rw [← val268];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 6) (by decide) h)
  rw [← mem275] at img279 w275
  rw [H275.memory] at w275
  have p7 := p6.append he ok (i := 6) (by decide) w275
  obtain ⟨s286,eq279⟩ : ∃ t, t = step i279 s279 := ⟨_,rfl⟩
  obtain ⟨H286,set279,keep279⟩ := i279Write H279 eq279
  have img286 : bytesLoaded (imageBytes a.preset) e.base s286.mem := by rw [H286.memory];exact img279
  have loc279 : s279.regs.get .rsi + addr 160 = addr (src a+8*7) := by
    rw [regs275,keep268 .rsi (by decide),regs264,keep257 .rsi (by decide),regs253,keep246 .rsi (by decide),regs242,keep235 .rsi (by decide),regs231,keep227 .rsi (by decide),regs223,keep219 .rsi (by decide),regs216,keep212 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs279 : accessOf i279 s279 = [⟨false,addr (src a+8*7),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i279,Ea.addr,Ea.offset] <;> simpa [addr] using loc279
  have val279 := p7.source he (i := 7) (by decide)
  obtain ⟨s290,eq286⟩ : ∃ t, t = step i286 s286 := ⟨_,rfl⟩
  have loc286 : s286.regs.get .rax + addr (56) = addr (dst a+8*7) := by rw [keep279 .rax (by decide),regs275,keep268 .rax (by decide),regs264,keep257 .rax (by decide),regs253,keep246 .rax (by decide),regs242,keep235 .rax (by decide),regs231,keep227 .rax (by decide),regs223,keep219 .rax (by decide),regs216,keep212 .rax (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs286 : accessOf i286 s286 = [⟨true,addr (dst a+8*7),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i286,Ea.addr,Ea.offset] <;> simpa [addr] using loc286
  have val286 : s286.regs.get .rdx = addr (word a.vote 7) := by rw [set279,loc279,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val279]
  have regs286 : s290.regs = s286.regs := by rw [eq286,i286Step H286.live];rfl
  have H290 : At e s290 290 s290.mem := by
    rw [eq286,i286Step H286.live]
    exact ⟨H286.live,by rw [Cpu.setRip_rip,H286.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H286.regs,H286.direction,H286.fp⟩
  have mem286 : s290.mem = s286.mem.writeSize .q (addr (dst a+8*7)) (addr (word a.vote 7)) := by
    rw [eq286,i286Step H286.live,loc286,val286] <;> rfl
  obtain ⟨img290,w286⟩ := write ha img286 (dst a+8*7) (word a.vote 7) (by unfold Fits;omega)
    (by rw [← val279];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 7) (by decide) h)
  rw [← mem286] at img290 w286
  rw [H286.memory] at w286
  have p8 := p7.append he ok (i := 7) (by decide) w286
  obtain ⟨s297,eq290⟩ : ∃ t, t = step i290 s290 := ⟨_,rfl⟩
  obtain ⟨H297,set290,keep290⟩ := i290Write H290 eq290
  have img297 : bytesLoaded (imageBytes a.preset) e.base s297.mem := by rw [H297.memory];exact img290
  have loc290 : s290.regs.get .rsi + addr 168 = addr (src a+8*8) := by
    rw [regs286,keep279 .rsi (by decide),regs275,keep268 .rsi (by decide),regs264,keep257 .rsi (by decide),regs253,keep246 .rsi (by decide),regs242,keep235 .rsi (by decide),regs231,keep227 .rsi (by decide),regs223,keep219 .rsi (by decide),regs216,keep212 .rsi (by decide),body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs290 : accessOf i290 s290 = [⟨false,addr (src a+8*8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i290,Ea.addr,Ea.offset] <;> simpa [addr] using loc290
  have val290 := p8.source he (i := 8) (by decide)
  obtain ⟨s301,eq297⟩ : ∃ t, t = step i297 s297 := ⟨_,rfl⟩
  have loc297 : s297.regs.get .rax + addr (64) = addr (dst a+8*8) := by rw [keep290 .rax (by decide),regs286,keep279 .rax (by decide),regs275,keep268 .rax (by decide),regs264,keep257 .rax (by decide),regs253,keep246 .rax (by decide),regs242,keep235 .rax (by decide),regs231,keep227 .rax (by decide),regs223,keep219 .rax (by decide),regs216,keep212 .rax (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs297 : accessOf i297 s297 = [⟨true,addr (dst a+8*8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i297,Ea.addr,Ea.offset] <;> simpa [addr] using loc297
  have val297 : s297.regs.get .rdx = addr (word a.vote 8) := by rw [set290,loc290,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),val290]
  have regs297 : s301.regs = s297.regs := by rw [eq297,i297Step H297.live];rfl
  have H301 : At e s301 301 s301.mem := by
    rw [eq297,i297Step H297.live]
    exact ⟨H297.live,by rw [Cpu.setRip_rip,H297.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H297.regs,H297.direction,H297.fp⟩
  have mem297 : s301.mem = s297.mem.writeSize .q (addr (dst a+8*8)) (addr (word a.vote 8)) := by
    rw [eq297,i297Step H297.live,loc297,val297] <;> rfl
  obtain ⟨img301,w297⟩ := write ha img297 (dst a+8*8) (word a.vote 8) (by unfold Fits;omega)
    (by rw [← val290];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 8) (by decide) h)
  rw [← mem297] at img301 w297
  rw [H297.memory] at w297
  have p9 := p8.append he ok (i := 8) (by decide) w297
  have rest := selectVote he ha _ H301 (by rw [regs297,keep290 .rsi (by decide),regs286,keep279 .rsi (by decide),regs275,keep268 .rsi (by decide),regs264,keep257 .rsi (by decide),regs253,keep246 .rsi (by decide),regs242,keep235 .rsi (by decide),regs231,keep227 .rsi (by decide),regs223,keep219 .rsi (by decide),regs216,keep212 .rsi (by decide),body]) (by rw [regs297,keep290 .r8 (by decide),regs286,keep279 .r8 (by decide),regs275,keep268 .r8 (by decide),regs264,keep257 .r8 (by decide),regs253,keep246 .r8 (by decide),regs242,keep235 .r8 (by decide),regs231,keep227 .r8 (by decide),regs223,keep219 .r8 (by decide),regs216,keep212 .r8 (by decide),out]) (by rw [regs297,keep290 .rdi (by decide),regs286,keep279 .rdi (by decide),regs275,keep268 .rdi (by decide),regs264,keep257 .rdi (by decide),regs253,keep246 .rdi (by decide),regs242,keep235 .rdi (by decide),regs231,keep227 .rdi (by decide),regs223,keep219 .rdi (by decide),regs216,keep212 .rdi (by decide),state]) (by rw [regs297,keep290 .r9 (by decide),regs286,keep279 .r9 (by decide),regs275,keep268 .r9 (by decide),regs264,keep257 .r9 (by decide),regs253,keep246 .r9 (by decide),regs242,keep235 .r9 (by decide),regs231,keep227 .r9 (by decide),regs223,keep219 .r9 (by decide),regs216,keep212 .r9 (by decide),votes]) ok img301 p9
  have run297 := prepend ha H297 img297 (op := i297) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq297 rfl rfl rfl obs297 rest
  have run290 := prepend ha H290 img290 (op := i290) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq290 rfl rfl rfl obs290 run297
  have run286 := prepend ha H286 img286 (op := i286) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq286 rfl rfl rfl obs286 run290
  have run279 := prepend ha H279 img279 (op := i279) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq279 rfl rfl rfl obs279 run286
  have run275 := prepend ha H275 img275 (op := i275) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq275 rfl rfl rfl obs275 run279
  have run268 := prepend ha H268 img268 (op := i268) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq268 rfl rfl rfl obs268 run275
  have run264 := prepend ha H264 img264 (op := i264) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq264 rfl rfl rfl obs264 run268
  have run257 := prepend ha H257 img257 (op := i257) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq257 rfl rfl rfl obs257 run264
  have run253 := prepend ha H253 img253 (op := i253) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq253 rfl rfl rfl obs253 run257
  have run246 := prepend ha H246 img246 (op := i246) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq246 rfl rfl rfl obs246 run253
  have run242 := prepend ha H242 img242 (op := i242) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq242 rfl rfl rfl obs242 run246
  have run235 := prepend ha H235 img235 (op := i235) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq235 rfl rfl rfl obs235 run242
  have run231 := prepend ha H231 img231 (op := i231) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq231 rfl rfl rfl obs231 run235
  have run227 := prepend ha H227 img227 (op := i227) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq227 rfl rfl rfl obs227 run231
  have run223 := prepend ha H223 img223 (op := i223) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq223 rfl rfl rfl obs223 run227
  have run219 := prepend ha H219 img219 (op := i219) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq219 rfl rfl rfl obs219 run223
  have run216 := prepend ha H216 img216 (op := i216) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq216 rfl rfl rfl obs216 run219
  have run212 := prepend ha H212 img212 (op := i212) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq212 rfl rfl rfl obs212 run216
  exact run212

private theorem commit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s201 : Cpu) (H201 : At e s201 201 e.cpu.mem)
    (body : s201.regs.get .rsi = addr (a.body))
    (out : s201.regs.get .r8 = addr (a.out))
    (state : s201.regs.get .rdi = addr (a.state))
    (dest : s201.regs.get .rax = addr (dst a))
    (votes : s201.regs.get .r9 = addr (tally a a.count))
    (cnt : s201.regs.get .r10 = addr (a.count))
    (ok : sufficient a)
    : Runs e m a s201 (commitLog e a) (commitData e a) := by
  have hb := he.bounds
  obtain ⟨s205,eq201⟩ : ∃ t, t = step i201 s201 := ⟨_,rfl⟩
  obtain ⟨H205,set201,keep201⟩ := i201Write H201 eq201
  have img205 := loaded ha H205
  obtain ⟨s212,eq205⟩ : ∃ t, t = step (i205 a.preset) s205 := ⟨_,rfl⟩
  have loc205 : s205.regs.get .rdi + addr (field a.preset+8) = addr (base a+8) := by rw [keep201 _ (by decide),state,← BitVec.ofNat_add];unfold base;rw [Nat.add_assoc]
  have obs205 : accessOf (i205 a.preset) s205 = [⟨true,addr (base a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i205,Ea.addr,Ea.offset] <;> simpa [addr] using loc205
  have val205 : s205.regs.get .r10 = addr (a.count+1) := by rw [set201,cnt];unfold addr;rw [BitVec.ofNat_add];rfl
  have regs205 : s212.regs = s205.regs := by rw [eq205,i205Step _ H205.live];rfl
  have H212 : At e s212 212 s212.mem := by
    rw [eq205,i205Step _ H205.live]
    exact ⟨H205.live,by rw [Cpu.setRip_rip,H205.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H205.regs,H205.direction,H205.fp⟩
  have mem205 : s212.mem = s205.mem.writeSize .q (addr (base a+8)) (addr (a.count+1)) := by
    rw [eq205,i205Step _ H205.live,loc205,val205] <;> rfl
  obtain ⟨img212,w205⟩ := write ha img205 (base a+8) (a.count+1) (by unfold Fits;omega)
    (by omega) (fun _ h => allowCount ok h)
  rw [← mem205] at img212 w205
  rw [H205.memory,show e.cpu.mem.read = m from funext ha.2.memory] at w205
  have rest := append he ha _ H212 (by rw [regs205,keep201 .rsi (by decide),body]) (by rw [regs205,keep201 .r8 (by decide),out]) (by rw [regs205,keep201 .rdi (by decide),state]) (by rw [regs205,keep201 .rax (by decide),dest]) (by rw [regs205,keep201 .r9 (by decide),votes]) ok img212 (start ok w205)
  have run205 := prepend ha H205 (loaded ha H205) (op := (i205 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq205 rfl rfl rfl obs205 rest
  have run201 := prepend ha H201 (loaded ha H201) (op := i201) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq201 rfl rfl rfl (items := []) rfl run205
  exact run201
private structure Loop (a : Args) (i sum rem : Nat) (s : Cpu) : Prop where
  body : s.regs.get .rsi = addr (a.body)
  out : s.regs.get .r8 = addr (a.out)
  state : s.regs.get .rdi = addr (a.state)
  cnt : s.regs.get .r10 = addr (a.count)
  loc : s.regs.get .rax = addr (row a i)
  total : s.regs.get .r9 = addr (sum)
  left : s.regs.get .rcx = addr (rem)
private theorem neFlag (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = !decide (x = y) := by rw [← cc_eq];rfl

private theorem compare9 {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    {i rem : Nat} (_hi : i < a.count) (restLog : Log) (data : List DataAccess)
    (cont : ∀ t, At e t 191 e.cpu.mem → Loop a i (tally a (i+1)) rem t →
        Runs e m a t (bumpLog e restLog) data)
    (s187 : Cpu) (H187 : At e s187 187 e.cpu.mem)
    (l : Loop a i (tally a i) rem s187)
    (agree : ∀ j, j < 9 → word (previous a i) j = word a.vote j) :
    Runs e m a s187 (cmp9 e a i restLog) (data9 a i data) := by
  obtain ⟨s191,eq187⟩ : ∃ t, t = step i187 s187 := ⟨_,rfl⟩
  obtain ⟨H191,set187,keep187⟩ := i187Write H187 eq187
  have hit : same a i := allWords.mpr agree
  have v : s191.regs.get .r9 = addr (tally a (i+1)) := by
    rw [set187,l.total,tally,ite_eq_left hit];unfold addr;rw [BitVec.ofNat_add];rfl
  have rest := cont _ H191 ⟨by rw [keep187 .rsi (by decide),l.body],by rw [keep187 .r8 (by decide),l.out],by rw [keep187 .rdi (by decide),l.state],by rw [keep187 .r10 (by decide),l.cnt],by rw [keep187 .rax (by decide),l.loc],v,by rw [keep187 .rcx (by decide),l.left]⟩
  have run187 := prepend ha H187 (loaded ha H187) (op := i187) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq187 rfl rfl rfl (items := []) rfl rest
  exact run187

private theorem compare8 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i rem : Nat} (hi : i < a.count) (restLog : Log) (data : List DataAccess)
    (cont : ∀ t, At e t 191 e.cpu.mem → Loop a i (tally a (i+1)) rem t →
        Runs e m a t (bumpLog e restLog) data)
    (s174 : Cpu) (H174 : At e s174 174 e.cpu.mem)
    (l : Loop a i (tally a i) rem s174)
    (agree : ∀ j, j < 8 → word (previous a i) j = word a.vote j) :
    Runs e m a s174 (cmp8 e a i restLog) (data8 a i data) := by
  have hb := he.bounds
  have hr := he.rowBounds hi
  obtain ⟨s178,eq174⟩ : ∃ t, t = step i174 s174 := ⟨_,rfl⟩
  obtain ⟨H178,set174,keep174⟩ := i174Write H174 eq174
  obtain ⟨s185,eq178⟩ : ∃ t, t = step i178 s178 := ⟨_,rfl⟩
  obtain ⟨H185,regs178,flags178⟩ := i178Write H178 eq178
  obtain ⟨s187,eq185⟩ : ∃ t, t = step i185 s185 := ⟨_,rfl⟩
  have loc174 : s174.regs.get .rax + addr 64 = addr (row a i+8*8) := by
    rw [l.loc,← BitVec.ofNat_add] <;> rfl
  have obs174 : accessOf i174 s174 = [⟨false,addr (row a i+8*8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i174,Ea.addr,Ea.offset] <;> simpa [addr] using loc174
  have loc178 : s178.regs.get .rsi + addr 168 = addr (src a+8*8) := by
    rw [keep174 _ (by decide),l.body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs178 : accessOf i178 s178 = [⟨false,addr (src a+8*8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i178,Ea.addr,Ea.offset] <;> simpa [addr] using loc178
  have lhs : s178.regs.get .rdx = addr (word (previous a i) 8) := by
    rw [set174,loc174,H174.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.rowWord hi (by decide)]
  have rhs : s178.mem.readSize .q (s178.regs.get .rsi + addr 168) = addr (word a.vote 8) := by
    rw [loc178,H178.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.voteWord (by decide)]
  have test : Cc.eval .ne s185.flags = decide (word (previous a i) 8 ≠ word a.vote 8) := by
    rw [flags178]
    change Cc.eval .ne (Flags.sub .q _ _ _) = _
    have hx : word (previous a i) 8 < 2^64 := by rw [← he.rowWord hi (by decide)];exact ProcessEth1Data.u64At_lt ..
    have hy : word a.vote 8 < 2^64 := by rw [← he.voteWord (by decide)];exact ProcessEth1Data.u64At_lt ..
    rw [neFlag,lhs,rhs]
    simp [natEq _ _ hx hy]
  obtain ⟨H187,regs185⟩ := jump185 ha H185 eq185 _ test
  have tail : Runs e m a s187
      (if word (previous a i) 8 = word a.vote 8 then cmp9 e a i restLog else bumpLog e restLog)
      (if word (previous a i) 8 = word a.vote 8 then data9 a i data else data) := by
    simp only [ne_eq,ite_not] at H187
    by_cases eq : word (previous a i) 8 = word a.vote 8
    · rw [ite_eq_left eq] at H187 ⊢
      rw [ite_eq_left eq]
      apply compare9 he ha hi _ _ cont _ H187 ⟨by rw [regs185,regs178,keep174 .rsi (by decide),l.body],by rw [regs185,regs178,keep174 .r8 (by decide),l.out],by rw [regs185,regs178,keep174 .rdi (by decide),l.state],by rw [regs185,regs178,keep174 .r10 (by decide),l.cnt],by rw [regs185,regs178,keep174 .rax (by decide),l.loc],by rw [regs185,regs178,keep174 .r9 (by decide),l.total],by rw [regs185,regs178,keep174 .rcx (by decide),l.left]⟩
      intro j hj
      by_cases ke : j = 8
      · subst j;exact eq
      · exact agree j (by omega)
    · rw [ite_eq_right eq] at H187 ⊢
      rw [ite_eq_right eq]
      have miss : ¬same a i := fun hit => eq (allWords.mp hit 8 (by decide))
      apply cont _ H187
      rw [tally,ite_eq_right miss]
      exact ⟨by rw [regs185,regs178,keep174 .rsi (by decide),l.body],by rw [regs185,regs178,keep174 .r8 (by decide),l.out],by rw [regs185,regs178,keep174 .rdi (by decide),l.state],by rw [regs185,regs178,keep174 .r10 (by decide),l.cnt],by rw [regs185,regs178,keep174 .rax (by decide),l.loc],by rw [regs185,regs178,keep174 .r9 (by decide),l.total],by rw [regs185,regs178,keep174 .rcx (by decide),l.left]⟩
  have rest := tail
  have run185 := prepend ha H185 (loaded ha H185) (op := i185) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq185 rfl rfl rfl (items := []) rfl rest
  have run178 := prepend ha H178 (loaded ha H178) (op := i178) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq178 rfl rfl rfl obs178 run185
  have run174 := prepend ha H174 (loaded ha H174) (op := i174) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq174 rfl rfl rfl obs174 run178
  exact run174

private theorem compare7 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i rem : Nat} (hi : i < a.count) (restLog : Log) (data : List DataAccess)
    (cont : ∀ t, At e t 191 e.cpu.mem → Loop a i (tally a (i+1)) rem t →
        Runs e m a t (bumpLog e restLog) data)
    (s161 : Cpu) (H161 : At e s161 161 e.cpu.mem)
    (l : Loop a i (tally a i) rem s161)
    (agree : ∀ j, j < 7 → word (previous a i) j = word a.vote j) :
    Runs e m a s161 (cmp7 e a i restLog) (data7 a i data) := by
  have hb := he.bounds
  have hr := he.rowBounds hi
  obtain ⟨s165,eq161⟩ : ∃ t, t = step i161 s161 := ⟨_,rfl⟩
  obtain ⟨H165,set161,keep161⟩ := i161Write H161 eq161
  obtain ⟨s172,eq165⟩ : ∃ t, t = step i165 s165 := ⟨_,rfl⟩
  obtain ⟨H172,regs165,flags165⟩ := i165Write H165 eq165
  obtain ⟨s174,eq172⟩ : ∃ t, t = step i172 s172 := ⟨_,rfl⟩
  have loc161 : s161.regs.get .rax + addr 56 = addr (row a i+8*7) := by
    rw [l.loc,← BitVec.ofNat_add] <;> rfl
  have obs161 : accessOf i161 s161 = [⟨false,addr (row a i+8*7),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i161,Ea.addr,Ea.offset] <;> simpa [addr] using loc161
  have loc165 : s165.regs.get .rsi + addr 160 = addr (src a+8*7) := by
    rw [keep161 _ (by decide),l.body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs165 : accessOf i165 s165 = [⟨false,addr (src a+8*7),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i165,Ea.addr,Ea.offset] <;> simpa [addr] using loc165
  have lhs : s165.regs.get .rdx = addr (word (previous a i) 7) := by
    rw [set161,loc161,H161.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.rowWord hi (by decide)]
  have rhs : s165.mem.readSize .q (s165.regs.get .rsi + addr 160) = addr (word a.vote 7) := by
    rw [loc165,H165.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.voteWord (by decide)]
  have test : Cc.eval .ne s172.flags = decide (word (previous a i) 7 ≠ word a.vote 7) := by
    rw [flags165]
    change Cc.eval .ne (Flags.sub .q _ _ _) = _
    have hx : word (previous a i) 7 < 2^64 := by rw [← he.rowWord hi (by decide)];exact ProcessEth1Data.u64At_lt ..
    have hy : word a.vote 7 < 2^64 := by rw [← he.voteWord (by decide)];exact ProcessEth1Data.u64At_lt ..
    rw [neFlag,lhs,rhs]
    simp [natEq _ _ hx hy]
  obtain ⟨H174,regs172⟩ := jump172 ha H172 eq172 _ test
  have tail : Runs e m a s174
      (if word (previous a i) 7 = word a.vote 7 then cmp8 e a i restLog else bumpLog e restLog)
      (if word (previous a i) 7 = word a.vote 7 then data8 a i data else data) := by
    simp only [ne_eq,ite_not] at H174
    by_cases eq : word (previous a i) 7 = word a.vote 7
    · rw [ite_eq_left eq] at H174 ⊢
      rw [ite_eq_left eq]
      apply compare8 he ha hi _ _ cont _ H174 ⟨by rw [regs172,regs165,keep161 .rsi (by decide),l.body],by rw [regs172,regs165,keep161 .r8 (by decide),l.out],by rw [regs172,regs165,keep161 .rdi (by decide),l.state],by rw [regs172,regs165,keep161 .r10 (by decide),l.cnt],by rw [regs172,regs165,keep161 .rax (by decide),l.loc],by rw [regs172,regs165,keep161 .r9 (by decide),l.total],by rw [regs172,regs165,keep161 .rcx (by decide),l.left]⟩
      intro j hj
      by_cases ke : j = 7
      · subst j;exact eq
      · exact agree j (by omega)
    · rw [ite_eq_right eq] at H174 ⊢
      rw [ite_eq_right eq]
      have miss : ¬same a i := fun hit => eq (allWords.mp hit 7 (by decide))
      apply cont _ H174
      rw [tally,ite_eq_right miss]
      exact ⟨by rw [regs172,regs165,keep161 .rsi (by decide),l.body],by rw [regs172,regs165,keep161 .r8 (by decide),l.out],by rw [regs172,regs165,keep161 .rdi (by decide),l.state],by rw [regs172,regs165,keep161 .r10 (by decide),l.cnt],by rw [regs172,regs165,keep161 .rax (by decide),l.loc],by rw [regs172,regs165,keep161 .r9 (by decide),l.total],by rw [regs172,regs165,keep161 .rcx (by decide),l.left]⟩
  have rest := tail
  have run172 := prepend ha H172 (loaded ha H172) (op := i172) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq172 rfl rfl rfl (items := []) rfl rest
  have run165 := prepend ha H165 (loaded ha H165) (op := i165) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq165 rfl rfl rfl obs165 run172
  have run161 := prepend ha H161 (loaded ha H161) (op := i161) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq161 rfl rfl rfl obs161 run165
  exact run161

private theorem compare6 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i rem : Nat} (hi : i < a.count) (restLog : Log) (data : List DataAccess)
    (cont : ∀ t, At e t 191 e.cpu.mem → Loop a i (tally a (i+1)) rem t →
        Runs e m a t (bumpLog e restLog) data)
    (s148 : Cpu) (H148 : At e s148 148 e.cpu.mem)
    (l : Loop a i (tally a i) rem s148)
    (agree : ∀ j, j < 6 → word (previous a i) j = word a.vote j) :
    Runs e m a s148 (cmp6 e a i restLog) (data6 a i data) := by
  have hb := he.bounds
  have hr := he.rowBounds hi
  obtain ⟨s152,eq148⟩ : ∃ t, t = step i148 s148 := ⟨_,rfl⟩
  obtain ⟨H152,set148,keep148⟩ := i148Write H148 eq148
  obtain ⟨s159,eq152⟩ : ∃ t, t = step i152 s152 := ⟨_,rfl⟩
  obtain ⟨H159,regs152,flags152⟩ := i152Write H152 eq152
  obtain ⟨s161,eq159⟩ : ∃ t, t = step i159 s159 := ⟨_,rfl⟩
  have loc148 : s148.regs.get .rax + addr 48 = addr (row a i+8*6) := by
    rw [l.loc,← BitVec.ofNat_add] <;> rfl
  have obs148 : accessOf i148 s148 = [⟨false,addr (row a i+8*6),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i148,Ea.addr,Ea.offset] <;> simpa [addr] using loc148
  have loc152 : s152.regs.get .rsi + addr 152 = addr (src a+8*6) := by
    rw [keep148 _ (by decide),l.body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs152 : accessOf i152 s152 = [⟨false,addr (src a+8*6),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i152,Ea.addr,Ea.offset] <;> simpa [addr] using loc152
  have lhs : s152.regs.get .rdx = addr (word (previous a i) 6) := by
    rw [set148,loc148,H148.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.rowWord hi (by decide)]
  have rhs : s152.mem.readSize .q (s152.regs.get .rsi + addr 152) = addr (word a.vote 6) := by
    rw [loc152,H152.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.voteWord (by decide)]
  have test : Cc.eval .ne s159.flags = decide (word (previous a i) 6 ≠ word a.vote 6) := by
    rw [flags152]
    change Cc.eval .ne (Flags.sub .q _ _ _) = _
    have hx : word (previous a i) 6 < 2^64 := by rw [← he.rowWord hi (by decide)];exact ProcessEth1Data.u64At_lt ..
    have hy : word a.vote 6 < 2^64 := by rw [← he.voteWord (by decide)];exact ProcessEth1Data.u64At_lt ..
    rw [neFlag,lhs,rhs]
    simp [natEq _ _ hx hy]
  obtain ⟨H161,regs159⟩ := jump159 ha H159 eq159 _ test
  have tail : Runs e m a s161
      (if word (previous a i) 6 = word a.vote 6 then cmp7 e a i restLog else bumpLog e restLog)
      (if word (previous a i) 6 = word a.vote 6 then data7 a i data else data) := by
    simp only [ne_eq,ite_not] at H161
    by_cases eq : word (previous a i) 6 = word a.vote 6
    · rw [ite_eq_left eq] at H161 ⊢
      rw [ite_eq_left eq]
      apply compare7 he ha hi _ _ cont _ H161 ⟨by rw [regs159,regs152,keep148 .rsi (by decide),l.body],by rw [regs159,regs152,keep148 .r8 (by decide),l.out],by rw [regs159,regs152,keep148 .rdi (by decide),l.state],by rw [regs159,regs152,keep148 .r10 (by decide),l.cnt],by rw [regs159,regs152,keep148 .rax (by decide),l.loc],by rw [regs159,regs152,keep148 .r9 (by decide),l.total],by rw [regs159,regs152,keep148 .rcx (by decide),l.left]⟩
      intro j hj
      by_cases ke : j = 6
      · subst j;exact eq
      · exact agree j (by omega)
    · rw [ite_eq_right eq] at H161 ⊢
      rw [ite_eq_right eq]
      have miss : ¬same a i := fun hit => eq (allWords.mp hit 6 (by decide))
      apply cont _ H161
      rw [tally,ite_eq_right miss]
      exact ⟨by rw [regs159,regs152,keep148 .rsi (by decide),l.body],by rw [regs159,regs152,keep148 .r8 (by decide),l.out],by rw [regs159,regs152,keep148 .rdi (by decide),l.state],by rw [regs159,regs152,keep148 .r10 (by decide),l.cnt],by rw [regs159,regs152,keep148 .rax (by decide),l.loc],by rw [regs159,regs152,keep148 .r9 (by decide),l.total],by rw [regs159,regs152,keep148 .rcx (by decide),l.left]⟩
  have rest := tail
  have run159 := prepend ha H159 (loaded ha H159) (op := i159) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq159 rfl rfl rfl (items := []) rfl rest
  have run152 := prepend ha H152 (loaded ha H152) (op := i152) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq152 rfl rfl rfl obs152 run159
  have run148 := prepend ha H148 (loaded ha H148) (op := i148) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq148 rfl rfl rfl obs148 run152
  exact run148

private theorem compare5 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i rem : Nat} (hi : i < a.count) (restLog : Log) (data : List DataAccess)
    (cont : ∀ t, At e t 191 e.cpu.mem → Loop a i (tally a (i+1)) rem t →
        Runs e m a t (bumpLog e restLog) data)
    (s135 : Cpu) (H135 : At e s135 135 e.cpu.mem)
    (l : Loop a i (tally a i) rem s135)
    (agree : ∀ j, j < 5 → word (previous a i) j = word a.vote j) :
    Runs e m a s135 (cmp5 e a i restLog) (data5 a i data) := by
  have hb := he.bounds
  have hr := he.rowBounds hi
  obtain ⟨s139,eq135⟩ : ∃ t, t = step i135 s135 := ⟨_,rfl⟩
  obtain ⟨H139,set135,keep135⟩ := i135Write H135 eq135
  obtain ⟨s146,eq139⟩ : ∃ t, t = step i139 s139 := ⟨_,rfl⟩
  obtain ⟨H146,regs139,flags139⟩ := i139Write H139 eq139
  obtain ⟨s148,eq146⟩ : ∃ t, t = step i146 s146 := ⟨_,rfl⟩
  have loc135 : s135.regs.get .rax + addr 40 = addr (row a i+8*5) := by
    rw [l.loc,← BitVec.ofNat_add] <;> rfl
  have obs135 : accessOf i135 s135 = [⟨false,addr (row a i+8*5),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i135,Ea.addr,Ea.offset] <;> simpa [addr] using loc135
  have loc139 : s139.regs.get .rsi + addr 144 = addr (src a+8*5) := by
    rw [keep135 _ (by decide),l.body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs139 : accessOf i139 s139 = [⟨false,addr (src a+8*5),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i139,Ea.addr,Ea.offset] <;> simpa [addr] using loc139
  have lhs : s139.regs.get .rdx = addr (word (previous a i) 5) := by
    rw [set135,loc135,H135.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.rowWord hi (by decide)]
  have rhs : s139.mem.readSize .q (s139.regs.get .rsi + addr 144) = addr (word a.vote 5) := by
    rw [loc139,H139.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.voteWord (by decide)]
  have test : Cc.eval .ne s146.flags = decide (word (previous a i) 5 ≠ word a.vote 5) := by
    rw [flags139]
    change Cc.eval .ne (Flags.sub .q _ _ _) = _
    have hx : word (previous a i) 5 < 2^64 := by rw [← he.rowWord hi (by decide)];exact ProcessEth1Data.u64At_lt ..
    have hy : word a.vote 5 < 2^64 := by rw [← he.voteWord (by decide)];exact ProcessEth1Data.u64At_lt ..
    rw [neFlag,lhs,rhs]
    simp [natEq _ _ hx hy]
  obtain ⟨H148,regs146⟩ := jump146 ha H146 eq146 _ test
  have tail : Runs e m a s148
      (if word (previous a i) 5 = word a.vote 5 then cmp6 e a i restLog else bumpLog e restLog)
      (if word (previous a i) 5 = word a.vote 5 then data6 a i data else data) := by
    simp only [ne_eq,ite_not] at H148
    by_cases eq : word (previous a i) 5 = word a.vote 5
    · rw [ite_eq_left eq] at H148 ⊢
      rw [ite_eq_left eq]
      apply compare6 he ha hi _ _ cont _ H148 ⟨by rw [regs146,regs139,keep135 .rsi (by decide),l.body],by rw [regs146,regs139,keep135 .r8 (by decide),l.out],by rw [regs146,regs139,keep135 .rdi (by decide),l.state],by rw [regs146,regs139,keep135 .r10 (by decide),l.cnt],by rw [regs146,regs139,keep135 .rax (by decide),l.loc],by rw [regs146,regs139,keep135 .r9 (by decide),l.total],by rw [regs146,regs139,keep135 .rcx (by decide),l.left]⟩
      intro j hj
      by_cases ke : j = 5
      · subst j;exact eq
      · exact agree j (by omega)
    · rw [ite_eq_right eq] at H148 ⊢
      rw [ite_eq_right eq]
      have miss : ¬same a i := fun hit => eq (allWords.mp hit 5 (by decide))
      apply cont _ H148
      rw [tally,ite_eq_right miss]
      exact ⟨by rw [regs146,regs139,keep135 .rsi (by decide),l.body],by rw [regs146,regs139,keep135 .r8 (by decide),l.out],by rw [regs146,regs139,keep135 .rdi (by decide),l.state],by rw [regs146,regs139,keep135 .r10 (by decide),l.cnt],by rw [regs146,regs139,keep135 .rax (by decide),l.loc],by rw [regs146,regs139,keep135 .r9 (by decide),l.total],by rw [regs146,regs139,keep135 .rcx (by decide),l.left]⟩
  have rest := tail
  have run146 := prepend ha H146 (loaded ha H146) (op := i146) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq146 rfl rfl rfl (items := []) rfl rest
  have run139 := prepend ha H139 (loaded ha H139) (op := i139) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq139 rfl rfl rfl obs139 run146
  have run135 := prepend ha H135 (loaded ha H135) (op := i135) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq135 rfl rfl rfl obs135 run139
  exact run135

private theorem compare4 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i rem : Nat} (hi : i < a.count) (restLog : Log) (data : List DataAccess)
    (cont : ∀ t, At e t 191 e.cpu.mem → Loop a i (tally a (i+1)) rem t →
        Runs e m a t (bumpLog e restLog) data)
    (s122 : Cpu) (H122 : At e s122 122 e.cpu.mem)
    (l : Loop a i (tally a i) rem s122)
    (agree : ∀ j, j < 4 → word (previous a i) j = word a.vote j) :
    Runs e m a s122 (cmp4 e a i restLog) (data4 a i data) := by
  have hb := he.bounds
  have hr := he.rowBounds hi
  obtain ⟨s126,eq122⟩ : ∃ t, t = step i122 s122 := ⟨_,rfl⟩
  obtain ⟨H126,set122,keep122⟩ := i122Write H122 eq122
  obtain ⟨s133,eq126⟩ : ∃ t, t = step i126 s126 := ⟨_,rfl⟩
  obtain ⟨H133,regs126,flags126⟩ := i126Write H126 eq126
  obtain ⟨s135,eq133⟩ : ∃ t, t = step i133 s133 := ⟨_,rfl⟩
  have loc122 : s122.regs.get .rax + addr 32 = addr (row a i+8*4) := by
    rw [l.loc,← BitVec.ofNat_add] <;> rfl
  have obs122 : accessOf i122 s122 = [⟨false,addr (row a i+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i122,Ea.addr,Ea.offset] <;> simpa [addr] using loc122
  have loc126 : s126.regs.get .rsi + addr 136 = addr (src a+8*4) := by
    rw [keep122 _ (by decide),l.body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs126 : accessOf i126 s126 = [⟨false,addr (src a+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i126,Ea.addr,Ea.offset] <;> simpa [addr] using loc126
  have lhs : s126.regs.get .rdx = addr (word (previous a i) 4) := by
    rw [set122,loc122,H122.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.rowWord hi (by decide)]
  have rhs : s126.mem.readSize .q (s126.regs.get .rsi + addr 136) = addr (word a.vote 4) := by
    rw [loc126,H126.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.voteWord (by decide)]
  have test : Cc.eval .ne s133.flags = decide (word (previous a i) 4 ≠ word a.vote 4) := by
    rw [flags126]
    change Cc.eval .ne (Flags.sub .q _ _ _) = _
    have hx : word (previous a i) 4 < 2^64 := by rw [← he.rowWord hi (by decide)];exact ProcessEth1Data.u64At_lt ..
    have hy : word a.vote 4 < 2^64 := by rw [← he.voteWord (by decide)];exact ProcessEth1Data.u64At_lt ..
    rw [neFlag,lhs,rhs]
    simp [natEq _ _ hx hy]
  obtain ⟨H135,regs133⟩ := jump133 ha H133 eq133 _ test
  have tail : Runs e m a s135
      (if word (previous a i) 4 = word a.vote 4 then cmp5 e a i restLog else bumpLog e restLog)
      (if word (previous a i) 4 = word a.vote 4 then data5 a i data else data) := by
    simp only [ne_eq,ite_not] at H135
    by_cases eq : word (previous a i) 4 = word a.vote 4
    · rw [ite_eq_left eq] at H135 ⊢
      rw [ite_eq_left eq]
      apply compare5 he ha hi _ _ cont _ H135 ⟨by rw [regs133,regs126,keep122 .rsi (by decide),l.body],by rw [regs133,regs126,keep122 .r8 (by decide),l.out],by rw [regs133,regs126,keep122 .rdi (by decide),l.state],by rw [regs133,regs126,keep122 .r10 (by decide),l.cnt],by rw [regs133,regs126,keep122 .rax (by decide),l.loc],by rw [regs133,regs126,keep122 .r9 (by decide),l.total],by rw [regs133,regs126,keep122 .rcx (by decide),l.left]⟩
      intro j hj
      by_cases ke : j = 4
      · subst j;exact eq
      · exact agree j (by omega)
    · rw [ite_eq_right eq] at H135 ⊢
      rw [ite_eq_right eq]
      have miss : ¬same a i := fun hit => eq (allWords.mp hit 4 (by decide))
      apply cont _ H135
      rw [tally,ite_eq_right miss]
      exact ⟨by rw [regs133,regs126,keep122 .rsi (by decide),l.body],by rw [regs133,regs126,keep122 .r8 (by decide),l.out],by rw [regs133,regs126,keep122 .rdi (by decide),l.state],by rw [regs133,regs126,keep122 .r10 (by decide),l.cnt],by rw [regs133,regs126,keep122 .rax (by decide),l.loc],by rw [regs133,regs126,keep122 .r9 (by decide),l.total],by rw [regs133,regs126,keep122 .rcx (by decide),l.left]⟩
  have rest := tail
  have run133 := prepend ha H133 (loaded ha H133) (op := i133) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq133 rfl rfl rfl (items := []) rfl rest
  have run126 := prepend ha H126 (loaded ha H126) (op := i126) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq126 rfl rfl rfl obs126 run133
  have run122 := prepend ha H122 (loaded ha H122) (op := i122) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq122 rfl rfl rfl obs122 run126
  exact run122

private theorem compare3 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i rem : Nat} (hi : i < a.count) (restLog : Log) (data : List DataAccess)
    (cont : ∀ t, At e t 191 e.cpu.mem → Loop a i (tally a (i+1)) rem t →
        Runs e m a t (bumpLog e restLog) data)
    (s109 : Cpu) (H109 : At e s109 109 e.cpu.mem)
    (l : Loop a i (tally a i) rem s109)
    (agree : ∀ j, j < 3 → word (previous a i) j = word a.vote j) :
    Runs e m a s109 (cmp3 e a i restLog) (data3 a i data) := by
  have hb := he.bounds
  have hr := he.rowBounds hi
  obtain ⟨s113,eq109⟩ : ∃ t, t = step i109 s109 := ⟨_,rfl⟩
  obtain ⟨H113,set109,keep109⟩ := i109Write H109 eq109
  obtain ⟨s120,eq113⟩ : ∃ t, t = step i113 s113 := ⟨_,rfl⟩
  obtain ⟨H120,regs113,flags113⟩ := i113Write H113 eq113
  obtain ⟨s122,eq120⟩ : ∃ t, t = step i120 s120 := ⟨_,rfl⟩
  have loc109 : s109.regs.get .rax + addr 24 = addr (row a i+8*3) := by
    rw [l.loc,← BitVec.ofNat_add] <;> rfl
  have obs109 : accessOf i109 s109 = [⟨false,addr (row a i+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i109,Ea.addr,Ea.offset] <;> simpa [addr] using loc109
  have loc113 : s113.regs.get .rsi + addr 128 = addr (src a+8*3) := by
    rw [keep109 _ (by decide),l.body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs113 : accessOf i113 s113 = [⟨false,addr (src a+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i113,Ea.addr,Ea.offset] <;> simpa [addr] using loc113
  have lhs : s113.regs.get .rdx = addr (word (previous a i) 3) := by
    rw [set109,loc109,H109.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.rowWord hi (by decide)]
  have rhs : s113.mem.readSize .q (s113.regs.get .rsi + addr 128) = addr (word a.vote 3) := by
    rw [loc113,H113.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.voteWord (by decide)]
  have test : Cc.eval .ne s120.flags = decide (word (previous a i) 3 ≠ word a.vote 3) := by
    rw [flags113]
    change Cc.eval .ne (Flags.sub .q _ _ _) = _
    have hx : word (previous a i) 3 < 2^64 := by rw [← he.rowWord hi (by decide)];exact ProcessEth1Data.u64At_lt ..
    have hy : word a.vote 3 < 2^64 := by rw [← he.voteWord (by decide)];exact ProcessEth1Data.u64At_lt ..
    rw [neFlag,lhs,rhs]
    simp [natEq _ _ hx hy]
  obtain ⟨H122,regs120⟩ := jump120 ha H120 eq120 _ test
  have tail : Runs e m a s122
      (if word (previous a i) 3 = word a.vote 3 then cmp4 e a i restLog else bumpLog e restLog)
      (if word (previous a i) 3 = word a.vote 3 then data4 a i data else data) := by
    simp only [ne_eq,ite_not] at H122
    by_cases eq : word (previous a i) 3 = word a.vote 3
    · rw [ite_eq_left eq] at H122 ⊢
      rw [ite_eq_left eq]
      apply compare4 he ha hi _ _ cont _ H122 ⟨by rw [regs120,regs113,keep109 .rsi (by decide),l.body],by rw [regs120,regs113,keep109 .r8 (by decide),l.out],by rw [regs120,regs113,keep109 .rdi (by decide),l.state],by rw [regs120,regs113,keep109 .r10 (by decide),l.cnt],by rw [regs120,regs113,keep109 .rax (by decide),l.loc],by rw [regs120,regs113,keep109 .r9 (by decide),l.total],by rw [regs120,regs113,keep109 .rcx (by decide),l.left]⟩
      intro j hj
      by_cases ke : j = 3
      · subst j;exact eq
      · exact agree j (by omega)
    · rw [ite_eq_right eq] at H122 ⊢
      rw [ite_eq_right eq]
      have miss : ¬same a i := fun hit => eq (allWords.mp hit 3 (by decide))
      apply cont _ H122
      rw [tally,ite_eq_right miss]
      exact ⟨by rw [regs120,regs113,keep109 .rsi (by decide),l.body],by rw [regs120,regs113,keep109 .r8 (by decide),l.out],by rw [regs120,regs113,keep109 .rdi (by decide),l.state],by rw [regs120,regs113,keep109 .r10 (by decide),l.cnt],by rw [regs120,regs113,keep109 .rax (by decide),l.loc],by rw [regs120,regs113,keep109 .r9 (by decide),l.total],by rw [regs120,regs113,keep109 .rcx (by decide),l.left]⟩
  have rest := tail
  have run120 := prepend ha H120 (loaded ha H120) (op := i120) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq120 rfl rfl rfl (items := []) rfl rest
  have run113 := prepend ha H113 (loaded ha H113) (op := i113) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq113 rfl rfl rfl obs113 run120
  have run109 := prepend ha H109 (loaded ha H109) (op := i109) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq109 rfl rfl rfl obs109 run113
  exact run109

private theorem compare2 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i rem : Nat} (hi : i < a.count) (restLog : Log) (data : List DataAccess)
    (cont : ∀ t, At e t 191 e.cpu.mem → Loop a i (tally a (i+1)) rem t →
        Runs e m a t (bumpLog e restLog) data)
    (s99 : Cpu) (H99 : At e s99 99 e.cpu.mem)
    (l : Loop a i (tally a i) rem s99)
    (agree : ∀ j, j < 2 → word (previous a i) j = word a.vote j) :
    Runs e m a s99 (cmp2 e a i restLog) (data2 a i data) := by
  have hb := he.bounds
  have hr := he.rowBounds hi
  obtain ⟨s103,eq99⟩ : ∃ t, t = step i99 s99 := ⟨_,rfl⟩
  obtain ⟨H103,set99,keep99⟩ := i99Write H99 eq99
  obtain ⟨s107,eq103⟩ : ∃ t, t = step i103 s103 := ⟨_,rfl⟩
  obtain ⟨H107,regs103,flags103⟩ := i103Write H103 eq103
  obtain ⟨s109,eq107⟩ : ∃ t, t = step i107 s107 := ⟨_,rfl⟩
  have loc99 : s99.regs.get .rax + addr 16 = addr (row a i+8*2) := by
    rw [l.loc,← BitVec.ofNat_add] <;> rfl
  have obs99 : accessOf i99 s99 = [⟨false,addr (row a i+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i99,Ea.addr,Ea.offset] <;> simpa [addr] using loc99
  have loc103 : s103.regs.get .rsi + addr 120 = addr (src a+8*2) := by
    rw [keep99 _ (by decide),l.body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs103 : accessOf i103 s103 = [⟨false,addr (src a+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i103,Ea.addr,Ea.offset] <;> simpa [addr] using loc103
  have lhs : s103.regs.get .rdx = addr (word (previous a i) 2) := by
    rw [set99,loc99,H99.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.rowWord hi (by decide)]
  have rhs : s103.mem.readSize .q (s103.regs.get .rsi + addr 120) = addr (word a.vote 2) := by
    rw [loc103,H103.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.voteWord (by decide)]
  have test : Cc.eval .ne s107.flags = decide (word (previous a i) 2 ≠ word a.vote 2) := by
    rw [flags103]
    change Cc.eval .ne (Flags.sub .q _ _ _) = _
    have hx : word (previous a i) 2 < 2^64 := by rw [← he.rowWord hi (by decide)];exact ProcessEth1Data.u64At_lt ..
    have hy : word a.vote 2 < 2^64 := by rw [← he.voteWord (by decide)];exact ProcessEth1Data.u64At_lt ..
    rw [neFlag,lhs,rhs]
    simp [natEq _ _ hx hy]
  obtain ⟨H109,regs107⟩ := jump107 ha H107 eq107 _ test
  have tail : Runs e m a s109
      (if word (previous a i) 2 = word a.vote 2 then cmp3 e a i restLog else bumpLog e restLog)
      (if word (previous a i) 2 = word a.vote 2 then data3 a i data else data) := by
    simp only [ne_eq,ite_not] at H109
    by_cases eq : word (previous a i) 2 = word a.vote 2
    · rw [ite_eq_left eq] at H109 ⊢
      rw [ite_eq_left eq]
      apply compare3 he ha hi _ _ cont _ H109 ⟨by rw [regs107,regs103,keep99 .rsi (by decide),l.body],by rw [regs107,regs103,keep99 .r8 (by decide),l.out],by rw [regs107,regs103,keep99 .rdi (by decide),l.state],by rw [regs107,regs103,keep99 .r10 (by decide),l.cnt],by rw [regs107,regs103,keep99 .rax (by decide),l.loc],by rw [regs107,regs103,keep99 .r9 (by decide),l.total],by rw [regs107,regs103,keep99 .rcx (by decide),l.left]⟩
      intro j hj
      by_cases ke : j = 2
      · subst j;exact eq
      · exact agree j (by omega)
    · rw [ite_eq_right eq] at H109 ⊢
      rw [ite_eq_right eq]
      have miss : ¬same a i := fun hit => eq (allWords.mp hit 2 (by decide))
      apply cont _ H109
      rw [tally,ite_eq_right miss]
      exact ⟨by rw [regs107,regs103,keep99 .rsi (by decide),l.body],by rw [regs107,regs103,keep99 .r8 (by decide),l.out],by rw [regs107,regs103,keep99 .rdi (by decide),l.state],by rw [regs107,regs103,keep99 .r10 (by decide),l.cnt],by rw [regs107,regs103,keep99 .rax (by decide),l.loc],by rw [regs107,regs103,keep99 .r9 (by decide),l.total],by rw [regs107,regs103,keep99 .rcx (by decide),l.left]⟩
  have rest := tail
  have run107 := prepend ha H107 (loaded ha H107) (op := i107) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq107 rfl rfl rfl (items := []) rfl rest
  have run103 := prepend ha H103 (loaded ha H103) (op := i103) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq103 rfl rfl rfl obs103 run107
  have run99 := prepend ha H99 (loaded ha H99) (op := i99) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq99 rfl rfl rfl obs99 run103
  exact run99

private theorem compare1 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i rem : Nat} (hi : i < a.count) (restLog : Log) (data : List DataAccess)
    (cont : ∀ t, At e t 191 e.cpu.mem → Loop a i (tally a (i+1)) rem t →
        Runs e m a t (bumpLog e restLog) data)
    (s89 : Cpu) (H89 : At e s89 89 e.cpu.mem)
    (l : Loop a i (tally a i) rem s89)
    (agree : ∀ j, j < 1 → word (previous a i) j = word a.vote j) :
    Runs e m a s89 (cmp1 e a i restLog) (data1 a i data) := by
  have hb := he.bounds
  have hr := he.rowBounds hi
  obtain ⟨s93,eq89⟩ : ∃ t, t = step i89 s89 := ⟨_,rfl⟩
  obtain ⟨H93,set89,keep89⟩ := i89Write H89 eq89
  obtain ⟨s97,eq93⟩ : ∃ t, t = step i93 s93 := ⟨_,rfl⟩
  obtain ⟨H97,regs93,flags93⟩ := i93Write H93 eq93
  obtain ⟨s99,eq97⟩ : ∃ t, t = step i97 s97 := ⟨_,rfl⟩
  have loc89 : s89.regs.get .rax + addr 8 = addr (row a i+8*1) := by
    rw [l.loc,← BitVec.ofNat_add] <;> rfl
  have obs89 : accessOf i89 s89 = [⟨false,addr (row a i+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i89,Ea.addr,Ea.offset] <;> simpa [addr] using loc89
  have loc93 : s93.regs.get .rsi + addr 112 = addr (src a+8*1) := by
    rw [keep89 _ (by decide),l.body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs93 : accessOf i93 s93 = [⟨false,addr (src a+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i93,Ea.addr,Ea.offset] <;> simpa [addr] using loc93
  have lhs : s93.regs.get .rdx = addr (word (previous a i) 1) := by
    rw [set89,loc89,H89.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.rowWord hi (by decide)]
  have rhs : s93.mem.readSize .q (s93.regs.get .rsi + addr 112) = addr (word a.vote 1) := by
    rw [loc93,H93.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.voteWord (by decide)]
  have test : Cc.eval .ne s97.flags = decide (word (previous a i) 1 ≠ word a.vote 1) := by
    rw [flags93]
    change Cc.eval .ne (Flags.sub .q _ _ _) = _
    have hx : word (previous a i) 1 < 2^64 := by rw [← he.rowWord hi (by decide)];exact ProcessEth1Data.u64At_lt ..
    have hy : word a.vote 1 < 2^64 := by rw [← he.voteWord (by decide)];exact ProcessEth1Data.u64At_lt ..
    rw [neFlag,lhs,rhs]
    simp [natEq _ _ hx hy]
  obtain ⟨H99,regs97⟩ := jump97 ha H97 eq97 _ test
  have tail : Runs e m a s99
      (if word (previous a i) 1 = word a.vote 1 then cmp2 e a i restLog else bumpLog e restLog)
      (if word (previous a i) 1 = word a.vote 1 then data2 a i data else data) := by
    simp only [ne_eq,ite_not] at H99
    by_cases eq : word (previous a i) 1 = word a.vote 1
    · rw [ite_eq_left eq] at H99 ⊢
      rw [ite_eq_left eq]
      apply compare2 he ha hi _ _ cont _ H99 ⟨by rw [regs97,regs93,keep89 .rsi (by decide),l.body],by rw [regs97,regs93,keep89 .r8 (by decide),l.out],by rw [regs97,regs93,keep89 .rdi (by decide),l.state],by rw [regs97,regs93,keep89 .r10 (by decide),l.cnt],by rw [regs97,regs93,keep89 .rax (by decide),l.loc],by rw [regs97,regs93,keep89 .r9 (by decide),l.total],by rw [regs97,regs93,keep89 .rcx (by decide),l.left]⟩
      intro j hj
      by_cases ke : j = 1
      · subst j;exact eq
      · exact agree j (by omega)
    · rw [ite_eq_right eq] at H99 ⊢
      rw [ite_eq_right eq]
      have miss : ¬same a i := fun hit => eq (allWords.mp hit 1 (by decide))
      apply cont _ H99
      rw [tally,ite_eq_right miss]
      exact ⟨by rw [regs97,regs93,keep89 .rsi (by decide),l.body],by rw [regs97,regs93,keep89 .r8 (by decide),l.out],by rw [regs97,regs93,keep89 .rdi (by decide),l.state],by rw [regs97,regs93,keep89 .r10 (by decide),l.cnt],by rw [regs97,regs93,keep89 .rax (by decide),l.loc],by rw [regs97,regs93,keep89 .r9 (by decide),l.total],by rw [regs97,regs93,keep89 .rcx (by decide),l.left]⟩
  have rest := tail
  have run97 := prepend ha H97 (loaded ha H97) (op := i97) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq97 rfl rfl rfl (items := []) rfl rest
  have run93 := prepend ha H93 (loaded ha H93) (op := i93) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq93 rfl rfl rfl obs93 run97
  have run89 := prepend ha H89 (loaded ha H89) (op := i89) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq89 rfl rfl rfl obs89 run93
  exact run89

private theorem compare0 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i rem : Nat} (hi : i < a.count) (restLog : Log) (data : List DataAccess)
    (cont : ∀ t, At e t 191 e.cpu.mem → Loop a i (tally a (i+1)) rem t →
        Runs e m a t (bumpLog e restLog) data)
    (s80 : Cpu) (H80 : At e s80 80 e.cpu.mem)
    (l : Loop a i (tally a i) rem s80)
    (agree : ∀ j, j < 0 → word (previous a i) j = word a.vote j) :
    Runs e m a s80 (cmp0 e a i restLog) (data0 a i data) := by
  have hb := he.bounds
  have hr := he.rowBounds hi
  obtain ⟨s83,eq80⟩ : ∃ t, t = step i80 s80 := ⟨_,rfl⟩
  obtain ⟨H83,set80,keep80⟩ := i80Write H80 eq80
  obtain ⟨s87,eq83⟩ : ∃ t, t = step i83 s83 := ⟨_,rfl⟩
  obtain ⟨H87,regs83,flags83⟩ := i83Write H83 eq83
  obtain ⟨s89,eq87⟩ : ∃ t, t = step i87 s87 := ⟨_,rfl⟩
  have loc80 : s80.regs.get .rax + addr 0 = addr (row a i+8*0) := by
    rw [l.loc,← BitVec.ofNat_add] <;> rfl
  have obs80 : accessOf i80 s80 = [⟨false,addr (row a i+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i80,Ea.addr,Ea.offset] <;> simpa [addr] using loc80
  have loc83 : s83.regs.get .rsi + addr 104 = addr (src a+8*0) := by
    rw [keep80 _ (by decide),l.body,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs83 : accessOf i83 s83 = [⟨false,addr (src a+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i83,Ea.addr,Ea.offset] <;> simpa [addr] using loc83
  have lhs : s83.regs.get .rdx = addr (word (previous a i) 0) := by
    rw [set80,loc80,H80.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.rowWord hi (by decide)]
  have rhs : s83.mem.readSize .q (s83.regs.get .rsi + addr 104) = addr (word a.vote 0) := by
    rw [loc83,H83.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),
      he.voteWord (by decide)]
  have test : Cc.eval .ne s87.flags = decide (word (previous a i) 0 ≠ word a.vote 0) := by
    rw [flags83]
    change Cc.eval .ne (Flags.sub .q _ _ _) = _
    have hx : word (previous a i) 0 < 2^64 := by rw [← he.rowWord hi (by decide)];exact ProcessEth1Data.u64At_lt ..
    have hy : word a.vote 0 < 2^64 := by rw [← he.voteWord (by decide)];exact ProcessEth1Data.u64At_lt ..
    rw [neFlag,lhs,rhs]
    simp [natEq _ _ hx hy]
  obtain ⟨H89,regs87⟩ := jump87 ha H87 eq87 _ test
  have tail : Runs e m a s89
      (if word (previous a i) 0 = word a.vote 0 then cmp1 e a i restLog else bumpLog e restLog)
      (if word (previous a i) 0 = word a.vote 0 then data1 a i data else data) := by
    simp only [ne_eq,ite_not] at H89
    by_cases eq : word (previous a i) 0 = word a.vote 0
    · rw [ite_eq_left eq] at H89 ⊢
      rw [ite_eq_left eq]
      apply compare1 he ha hi _ _ cont _ H89 ⟨by rw [regs87,regs83,keep80 .rsi (by decide),l.body],by rw [regs87,regs83,keep80 .r8 (by decide),l.out],by rw [regs87,regs83,keep80 .rdi (by decide),l.state],by rw [regs87,regs83,keep80 .r10 (by decide),l.cnt],by rw [regs87,regs83,keep80 .rax (by decide),l.loc],by rw [regs87,regs83,keep80 .r9 (by decide),l.total],by rw [regs87,regs83,keep80 .rcx (by decide),l.left]⟩
      intro j hj
      by_cases ke : j = 0
      · subst j;exact eq
      · exact agree j (by omega)
    · rw [ite_eq_right eq] at H89 ⊢
      rw [ite_eq_right eq]
      have miss : ¬same a i := fun hit => eq (allWords.mp hit 0 (by decide))
      apply cont _ H89
      rw [tally,ite_eq_right miss]
      exact ⟨by rw [regs87,regs83,keep80 .rsi (by decide),l.body],by rw [regs87,regs83,keep80 .r8 (by decide),l.out],by rw [regs87,regs83,keep80 .rdi (by decide),l.state],by rw [regs87,regs83,keep80 .r10 (by decide),l.cnt],by rw [regs87,regs83,keep80 .rax (by decide),l.loc],by rw [regs87,regs83,keep80 .r9 (by decide),l.total],by rw [regs87,regs83,keep80 .rcx (by decide),l.left]⟩
  have rest := tail
  have run87 := prepend ha H87 (loaded ha H87) (op := i87) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq87 rfl rfl rfl (items := []) rfl rest
  have run83 := prepend ha H83 (loaded ha H83) (op := i83) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq83 rfl rfl rfl obs83 run87
  have run80 := prepend ha H80 (loaded ha H80) (op := i80) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq80 rfl rfl rfl obs80 run83
  exact run80
private theorem scan {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : sufficient a) (n i : Nat) (count : i+n = a.count)
    (s : Cpu) (h : At e s (if n = 0 then 201 else 80) e.cpu.mem)
    (l : Loop a i (tally a i) n s) :
    Runs e m a s (scanLog e a i n) (scanData e a i n) := by
  induction n generalizing i s with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    exact commit he ha _ h l.body l.out l.state l.loc l.total l.cnt ok
  | succ n ih =>
    rw [scanLog,scanData]
    refine compare0 he ha (rem := n+1) (i := i) (by omega) _ _ ?_ _ h l (by intros;omega)
    intro s191 H191 reg
    have hb := he.bounds
    obtain ⟨s195,eq191⟩ : ∃ t, t = step i191 s191 := ⟨_,rfl⟩
    obtain ⟨H195,set191,keep191⟩ := i191Write H191 eq191
    obtain ⟨s199,eq195⟩ : ∃ t, t = step i195 s195 := ⟨_,rfl⟩
    obtain ⟨H199,set195,keep195⟩ := i195Write H195 eq195
    obtain ⟨s201,eq199⟩ : ∃ t, t = step i199 s199 := ⟨_,rfl⟩
    have test : Cc.eval .ne s199.flags = decide (n ≠ 0) := by
      have rem : s195.regs.get .rcx = addr (n+1) := (keep191 _ (by decide)).trans reg.left
      have eq : addr (n+1) = 1#64 ↔ n+1 = 1 := natEq (n+1) 1 (by omega) (by decide)
      rw [eq195,i195Step H195.live]
      change Cc.eval .ne (Flags.sub .q (s195.regs.get .rcx) 1 s195.flags) = _
      rw [neFlag,rem]
      simp [eq]
    obtain ⟨H201,regs199⟩ := jump199 ha H199 eq199 _ test
    simp only [ne_eq,ite_not] at H201
    have adv : s201.regs.get .rax = addr (row a (i+1)) := by
      rw [regs199,keep195 _ (by decide),set191,reg.loc,show row a (i+1) = row a i+72 by unfold row;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl
    have sub : s201.regs.get .rcx = addr n := by
      rw [regs199,set195,keep191 _ (by decide),reg.left]
      unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
    have tail := ih (i+1) (by omega) _ H201 ⟨by rw [regs199,keep195 .rsi (by decide),keep191 .rsi (by decide),reg.body],by rw [regs199,keep195 .r8 (by decide),keep191 .r8 (by decide),reg.out],by rw [regs199,keep195 .rdi (by decide),keep191 .rdi (by decide),reg.state],by rw [regs199,keep195 .r10 (by decide),keep191 .r10 (by decide),reg.cnt],adv,by rw [regs199,keep195 .r9 (by decide),keep191 .r9 (by decide),reg.total],sub⟩
    have rest := tail
    have run199 := prepend ha H199 (loaded ha H199) (op := i199) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq199 rfl rfl rfl (items := []) rfl rest
    have run195 := prepend ha H195 (loaded ha H195) (op := i195) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq195 rfl rfl rfl (items := []) rfl run199
    have run191 := prepend ha H191 (loaded ha H191) (op := i191) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq191 rfl rfl rfl (items := []) rfl run195
    exact run191

private theorem beginScan {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s63 : Cpu) (H63 : At e s63 63 e.cpu.mem)
    (body : s63.regs.get .rsi = addr (a.body))
    (out : s63.regs.get .r8 = addr (a.out))
    (state : s63.regs.get .rdi = addr (a.state))
    (cnt : s63.regs.get .r10 = addr (a.count))
    (first : s63.regs.get .rax = addr (a.start))
    (ok : sufficient a)
    : Runs e m a s63 (beginLog e a) (scanData e a 0 a.count) := by
  have hb := he.bounds
  obtain ⟨s66,eq63⟩ : ∃ t, t = step i63 s63 := ⟨_,rfl⟩
  obtain ⟨H66,set63,keep63⟩ := i63Write H63 eq63
  obtain ⟨s72,eq66⟩ : ∃ t, t = step i66 s66 := ⟨_,rfl⟩
  obtain ⟨H72,set66,keep66⟩ := i66Write H66 eq66
  obtain ⟨s75,eq72⟩ : ∃ t, t = step i72 s72 := ⟨_,rfl⟩
  obtain ⟨H75,set72,keep72⟩ := i72Write H72 eq72
  obtain ⟨s78,eq75⟩ : ∃ t, t = step i75 s75 := ⟨_,rfl⟩
  obtain ⟨H78,regs75,flags75⟩ := i75Write H75 eq75
  obtain ⟨s80,eq78⟩ : ∃ t, t = step i78 s78 := ⟨_,rfl⟩
  have rem : s75.regs.get .rcx = addr a.count := by rw [set72,keep66 _ (by decide),keep63 _ (by decide),cnt]
  have test : Cc.eval .e s78.flags = decide (a.count = 0) := by
    rw [flags75]
    have zero : addr a.count = 0 ↔ a.count = 0 := natEq a.count 0 (by omega) (by decide)
    simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,rem,BitVec.and_self]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    exact zero
  obtain ⟨H80,regs78⟩ := jump78 ha H78 eq78 _ test
  have pos : s80.regs.get .rax = addr (row a 0) := by
    rw [regs78,regs75,keep72 _ (by decide),keep66 _ (by decide),set63,first,state,← BitVec.ofNat_add]
    unfold row;rw [Nat.add_comm a.start a.state];rfl
  have one : s80.regs.get .r9 = addr (tally a 0) := by
    rw [regs78,regs75,keep72 _ (by decide),set66];rfl
  have tail := scan he ha ok a.count 0 (by omega) _ H80
    ⟨by rw [regs78,regs75,keep72 .rsi (by decide),keep66 .rsi (by decide),keep63 .rsi (by decide),body],by rw [regs78,regs75,keep72 .r8 (by decide),keep66 .r8 (by decide),keep63 .r8 (by decide),out],by rw [regs78,regs75,keep72 .rdi (by decide),keep66 .rdi (by decide),keep63 .rdi (by decide),state],by rw [regs78,regs75,keep72 .r10 (by decide),keep66 .r10 (by decide),keep63 .r10 (by decide),cnt],pos,one,by rw [regs78,regs75,rem]⟩
  have rest := tail
  have run78 := prepend ha H78 (loaded ha H78) (op := i78) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq78 rfl rfl rfl (items := []) rfl rest
  have run75 := prepend ha H75 (loaded ha H75) (op := i75) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq75 rfl rfl rfl (items := []) rfl run78
  have run72 := prepend ha H72 (loaded ha H72) (op := i72) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq72 rfl rfl rfl (items := []) rfl run75
  have run66 := prepend ha H66 (loaded ha H66) (op := i66) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq66 rfl rfl rfl (items := []) rfl run72
  have run63 := prepend ha H63 (loaded ha H63) (op := i63) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq63 rfl rfl rfl (items := []) rfl run66
  exact run63

private theorem failure {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s57 : Cpu) (H57 : At e s57 57 e.cpu.mem)
    (no : ¬sufficient a)
    : Runs e m a s57 (failLog e) (returnData e) := by
  obtain ⟨s62,eq57⟩ : ∃ t, t = step i57 s57 := ⟨_,rfl⟩
  obtain ⟨H62,set57,keep57⟩ := i57Write H57 eq57
  have post : Post m a (s62.regs.get .rax).toNat e.cpu.mem.read := by
    rw [set57,show e.cpu.mem.read = m from funext ha.2.memory]
    exact postError no
  have rest := done he ha 62 (by cases a.preset <;> rfl) (by cases a.preset <;> decide) s62 H62 (by rw [← ha.1.loaded];exact ha.2.loaded) post
  have run57 := prepend ha H57 (loaded ha H57) (op := i57) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq57 rfl rfl rfl (items := []) rfl rest
  exact run57

private theorem checkRoom {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s41 : Cpu) (H41 : At e s41 41 e.cpu.mem)
    (body : s41.regs.get .rsi = addr (a.body))
    (out : s41.regs.get .r8 = addr (a.out))
    (state : s41.regs.get .rdi = addr (a.state))
    (cnt : s41.regs.get .r10 = addr (a.count))
    (first : s41.regs.get .rax = addr (a.start))
    (nxt : s41.regs.get .rdx = addr (a.next))
    (work : 1048576 ≤ a.work) (cap : a.count < bound a)
    : Runs e m a s41 (roomLog e a) (roomData e a) := by
  have hb := he.bounds
  obtain ⟨s44,eq41⟩ : ∃ t, t = step i41 s41 := ⟨_,rfl⟩
  obtain ⟨H44,set41,keep41⟩ := i41Write H41 eq41
  obtain ⟨s48,eq44⟩ : ∃ t, t = step i44 s44 := ⟨_,rfl⟩
  obtain ⟨H48,set44,keep44⟩ := i44Write H44 eq44
  obtain ⟨s51,eq48⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
  obtain ⟨H51,set48,keep48⟩ := i48Write H48 eq48
  obtain ⟨s55,eq51⟩ : ∃ t, t = step i51 s51 := ⟨_,rfl⟩
  obtain ⟨H55,regs51,flags51⟩ := i51Write H51 eq51
  obtain ⟨s57,eq55⟩ : ∃ t, t = step i55 s55 := ⟨_,rfl⟩
  have left : s51.regs.get .rdx = addr (room a) := by
    rw [set48,keep44 _ (by decide),set41,nxt,first,set44,keep41 _ (by decide),cnt,← BitVec.ofNat_mul,he.roomEq]
  have test : Cc.eval .ae s55.flags = decide (72 ≤ room a) := by
    rw [flags51]
    have ub : room a < 2^64 := by unfold room;omega
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,left,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ub,show (72#64).toNat = 72 from rfl]
    by_cases h : 72 ≤ room a
    · simp [h,Nat.not_lt.mpr h]
    · simp [h,Nat.lt_of_not_ge h]
  obtain ⟨H57,regs55⟩ := jump55 ha H55 eq55 _ test
  have tail : Runs e m a s57 (if 72 ≤ room a then beginLog e a else failLog e) (roomData e a) := by
    unfold roomData
    by_cases fit : 72 ≤ room a
    · rw [ite_eq_left fit] at H57 ⊢
      rw [ite_eq_left fit]
      exact beginScan he ha _ H57 (by rw [regs55,regs51,keep48 .rsi (by decide),keep44 .rsi (by decide),keep41 .rsi (by decide),body]) (by rw [regs55,regs51,keep48 .r8 (by decide),keep44 .r8 (by decide),keep41 .r8 (by decide),out]) (by rw [regs55,regs51,keep48 .rdi (by decide),keep44 .rdi (by decide),keep41 .rdi (by decide),state]) (by rw [regs55,regs51,keep48 .r10 (by decide),keep44 .r10 (by decide),keep41 .r10 (by decide),cnt]) (by rw [regs55,regs51,keep48 .rax (by decide),keep44 .rax (by decide),keep41 .rax (by decide),first]) ⟨work,cap,fit⟩
    · rw [ite_eq_right fit] at H57 ⊢
      rw [ite_eq_right fit]
      exact failure he ha _ H57 (fun h => fit h.2.2)
  have rest := tail
  have run55 := prepend ha H55 (loaded ha H55) (op := i55) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq55 rfl rfl rfl (items := []) rfl rest
  have run51 := prepend ha H51 (loaded ha H51) (op := i51) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq51 rfl rfl rfl (items := []) rfl run55
  have run48 := prepend ha H48 (loaded ha H48) (op := i48) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq48 rfl rfl rfl (items := []) rfl run51
  have run44 := prepend ha H44 (loaded ha H44) (op := i44) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq44 rfl rfl rfl (items := []) rfl run48
  have run41 := prepend ha H41 (loaded ha H41) (op := i41) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq41 rfl rfl rfl (items := []) rfl run44
  exact run41

private theorem checkPeriod {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s9 : Cpu) (H9 : At e s9 9 e.cpu.mem)
    (body : s9.regs.get .rsi = addr (a.body))
    (out : s9.regs.get .r8 = addr (a.out))
    (state : s9.regs.get .rdi = addr (a.state))
    (work : 1048576 ≤ a.work)
    : Runs e m a s9 (boundLog e a) (boundData e a) := by
  have hb := he.bounds
  obtain ⟨s16,eq9⟩ : ∃ t, t = step (i9 a.preset) s9 := ⟨_,rfl⟩
  obtain ⟨H16,set9,keep9⟩ := i9Write a.preset H9 eq9
  have loc9 : s9.regs.get .rdi + addr (field a.preset) = addr (base a) := by rw [state,← BitVec.ofNat_add] <;> rfl
  have obs9 : accessOf (i9 a.preset) s9 = [⟨false,addr (base a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i9,Ea.addr,Ea.offset] <;> simpa [addr] using loc9
  have rd9 : s16.regs.get .rax = addr (a.start) := by
    rw [set9,loc9,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H9.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.startEq)
  obtain ⟨s23,eq16⟩ : ∃ t, t = step (i16 a.preset) s16 := ⟨_,rfl⟩
  obtain ⟨H23,set16,keep16⟩ := i16Write a.preset H16 eq16
  have loc16 : s16.regs.get .rdi + addr (field a.preset+8) = addr (base a+8) := by rw [keep9 .rdi (by decide),state,← BitVec.ofNat_add];unfold base;rw [Nat.add_assoc] <;> rfl
  have obs16 : accessOf (i16 a.preset) s16 = [⟨false,addr (base a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i16,Ea.addr,Ea.offset] <;> simpa [addr] using loc16
  have rd16 : s23.regs.get .r10 = addr (a.count) := by
    rw [set16,loc16,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H16.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.countEq)
  obtain ⟨s30,eq23⟩ : ∃ t, t = step (i23 a.preset) s23 := ⟨_,rfl⟩
  obtain ⟨H30,set23,keep23⟩ := i23Write a.preset H23 eq23
  have loc23 : s23.regs.get .rdi + addr (field a.preset+24) = addr (base a+24) := by rw [keep16 .rdi (by decide),keep9 .rdi (by decide),state,← BitVec.ofNat_add];unfold base;rw [Nat.add_assoc] <;> rfl
  have obs23 : accessOf (i23 a.preset) s23 = [⟨false,addr (base a+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i23,Ea.addr,Ea.offset] <;> simpa [addr] using loc23
  have rd23 : s30.regs.get .rdx = addr (a.next) := by
    rw [set23,loc23,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H23.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.nextEq)
  obtain ⟨s36,eq30⟩ : ∃ t, t = step (i30 a.preset) s30 := ⟨_,rfl⟩
  obtain ⟨H36,set30,keep30⟩ := i30Write a.preset H30 eq30
  obtain ⟨s39,eq36⟩ : ∃ t, t = step i36 s36 := ⟨_,rfl⟩
  obtain ⟨H39,regs36,flags36⟩ := i36Write H36 eq36
  obtain ⟨s41,eq39⟩ : ∃ t, t = step i39 s39 := ⟨_,rfl⟩
  have full : Cc.eval .ae s39.flags = decide (bound a ≤ a.count) := by
    have count : s36.regs.get .r10 = addr a.count := by rw [keep30 _ (by decide),keep23 _ (by decide),rd16]
    have limit : s36.regs.get .r11 = addr (bound a) := set30
    rw [flags36]
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,count,limit,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.count < 2^64),Nat.mod_eq_of_lt (by omega : bound a < 2^64)]
    apply Bool.eq_iff_iff.mpr
    simp
  obtain ⟨H41,regs39⟩ := jump39 ha H39 eq39 _ full
  have tail : Runs e m a s41 (if a.count < bound a then roomLog e a else failLog e)
      (if a.count < bound a then roomData e a else returnData e) := by
    by_cases good : a.count < bound a
    · rw [ite_eq_right (Nat.not_le.mpr good)] at H41
      rw [ite_eq_left good,ite_eq_left good]
      exact checkRoom he ha _ H41 (by rw [regs39,regs36,keep30 .rsi (by decide),keep23 .rsi (by decide),keep16 .rsi (by decide),keep9 .rsi (by decide),body]) (by rw [regs39,regs36,keep30 .r8 (by decide),keep23 .r8 (by decide),keep16 .r8 (by decide),keep9 .r8 (by decide),out]) (by rw [regs39,regs36,keep30 .rdi (by decide),keep23 .rdi (by decide),keep16 .rdi (by decide),keep9 .rdi (by decide),state]) (by rw [regs39,regs36,keep30 .r10 (by decide),keep23 .r10 (by decide),rd16]) (by rw [regs39,regs36,keep30 .rax (by decide),keep23 .rax (by decide),keep16 .rax (by decide),rd9]) (by rw [regs39,regs36,keep30 .rdx (by decide),rd23]) work good
    · rw [ite_eq_left (Nat.le_of_not_lt good)] at H41
      rw [ite_eq_right good,ite_eq_right good]
      exact failure he ha _ H41 (fun h => good h.2.1)
  have rest := tail
  have run39 := prepend ha H39 (loaded ha H39) (op := i39) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq39 rfl rfl rfl (items := []) rfl rest
  have run36 := prepend ha H36 (loaded ha H36) (op := i36) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq36 rfl rfl rfl (items := []) rfl run39
  have run30 := prepend ha H30 (loaded ha H30) (op := (i30 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq30 rfl rfl rfl (items := []) rfl run36
  have run23 := prepend ha H23 (loaded ha H23) (op := (i23 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq23 rfl rfl rfl obs23 run30
  have run16 := prepend ha H16 (loaded ha H16) (op := (i16 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq16 rfl rfl rfl obs16 run23
  have run9 := prepend ha H9 (loaded ha H9) (op := (i9 a.preset)) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq9 rfl rfl rfl obs9 run16
  exact run9
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have body : s0.regs.get .rsi = addr a.body := ha.2.argValues 1 (by simp [argsList])
  have scratch : s0.regs.get .rcx = addr a.scratch := ha.2.argValues 3 (by simp [argsList])
  have out : s0.regs.get .r8 = addr a.out := ha.2.argValues 4 (by simp [argsList])
  have hb := he.bounds
  obtain ⟨s7,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H7,regs0,flags0⟩ := i0Write H0 eq0
  obtain ⟨s9,eq7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have obs0 : accessOf i0 s0 = [⟨false,addr a.scratch,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,scratch]
  have test : Cc.eval .b s7.flags = decide (a.work < 1048576) := by
    rw [flags0,scratch,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by unfold Fits;omega),he.workEq]
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.work < 2^64),show (1048576#64).toNat = 1048576 from rfl] <;> rfl
  obtain ⟨H9,regs7⟩ := jump7 ha H7 eq7 _ test
  have tail : Runs e m a s9 (if 1048576 ≤ a.work then boundLog e a else failLog e)
      (if 1048576 ≤ a.work then boundData e a else returnData e) := by
    by_cases work : 1048576 ≤ a.work
    · rw [ite_eq_right (Nat.not_lt.mpr work)] at H9
      rw [ite_eq_left work,ite_eq_left work]
      exact checkPeriod he ha _ H9 (by rw [regs7,regs0,body]) (by rw [regs7,regs0,out]) (by rw [regs7,regs0,state]) work
    · rw [ite_eq_left (Nat.lt_of_not_ge work)] at H9
      rw [ite_eq_right work,ite_eq_right work]
      exact failure he ha _ H9 (fun h => work h.1)
  have rest := tail
  have run7 := prepend ha H7 (loaded ha H7) (op := i7) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq7 rfl rfl rfl (items := []) rfl rest
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq0 rfl rfl rfl obs0 run7
  exact run0
def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Readable a q) ∧ x = ⟨false,addr p,n⟩) ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Writable a q) ∧ x = ⟨true,addr p,n⟩)

private def Allowed (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Allowed e a (accesses e m a) := by
  have hb := he.bounds
  have ret : Allowed e a (returnData e) := fun _ h => .inl (List.mem_singleton.mp h)
  have state (p : Nat) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) :
      okAccess e a ⟨false,addr p,8⟩ :=
    .inr (.inl ⟨_,_,by unfold Fits;omega,fun _ h => .inl (by unfold Within at *;omega),rfl⟩)
  have source (j : Nat) (hj : j < 9) : okAccess e a ⟨false,addr (src a+8*j),8⟩ :=
    .inr (.inl ⟨_,_,by unfold Fits;omega,fun _ h => .inr (.inl (by unfold Within at *;omega)),rfl⟩)
  have done (ok : sufficient a) : Allowed e a (commitData e a) := by
    have hd := he.space ok
    have out : Allowed e a (outData e a) := by
      simp only [Allowed,outData,List.forall_mem_cons]
      exact ⟨.inr (.inr ⟨_,_,he.outFit,fun _ h => allowOut ok h,rfl⟩),ret⟩
    have sel : Allowed e a (selectData e a) := by
      unfold selectData
      split
      · next win =>
        have vote (j : Nat) (hj : j < 9) : okAccess e a ⟨true,addr (selected a+8*j),8⟩ :=
          .inr (.inr ⟨_,_,by unfold Fits;omega,fun _ h => allowAdopt ok win hj h,rfl⟩)
        simp only [Allowed,adoptData,List.forall_mem_cons]
        exact ⟨source 0 (by decide),vote 0 (by decide),source 1 (by decide),vote 1 (by decide),source 2 (by decide),vote 2 (by decide),source 3 (by decide),vote 3 (by decide),source 4 (by decide),vote 4 (by decide),source 5 (by decide),vote 5 (by decide),source 6 (by decide),vote 6 (by decide),source 7 (by decide),vote 7 (by decide),source 8 (by decide),vote 8 (by decide),out⟩
      · exact out
    have vote (j : Nat) (hj : j < 9) : okAccess e a ⟨true,addr (dst a+8*j),8⟩ :=
      .inr (.inr ⟨_,_,by unfold Fits;omega,fun _ h => allowVote ok hj h,rfl⟩)
    simp only [Allowed,commitData,appendData,List.forall_mem_cons]
    exact ⟨.inr (.inr ⟨_,_,by unfold Fits;omega,fun _ h => allowCount ok h,rfl⟩),
      source 0 (by decide),vote 0 (by decide),source 1 (by decide),vote 1 (by decide),source 2 (by decide),vote 2 (by decide),source 3 (by decide),vote 3 (by decide),source 4 (by decide),vote 4 (by decide),source 5 (by decide),vote 5 (by decide),source 6 (by decide),vote 6 (by decide),source 7 (by decide),vote 7 (by decide),source 8 (by decide),vote 8 (by decide),sel⟩
  have scan (ok : sufficient a) (n i : Nat) (count : i+n = a.count) : Allowed e a (scanData e a i n) := by
    induction n generalizing i with
    | zero => exact done ok
    | succ n ih =>
      have rest := ih (i+1) (by omega)
      have hr := he.rowBounds (i := i) (by omega)
      rw [scanData]
      simp only [Allowed,data0,List.forall_mem_cons]
      refine ⟨state _ (by omega) (by omega),source 0 (by decide),?_⟩
      split
      case isFalse => exact rest
      simp only [Allowed,data1,List.forall_mem_cons]
      refine ⟨state _ (by omega) (by omega),source 1 (by decide),?_⟩
      split
      case isFalse => exact rest
      simp only [Allowed,data2,List.forall_mem_cons]
      refine ⟨state _ (by omega) (by omega),source 2 (by decide),?_⟩
      split
      case isFalse => exact rest
      simp only [Allowed,data3,List.forall_mem_cons]
      refine ⟨state _ (by omega) (by omega),source 3 (by decide),?_⟩
      split
      case isFalse => exact rest
      simp only [Allowed,data4,List.forall_mem_cons]
      refine ⟨state _ (by omega) (by omega),source 4 (by decide),?_⟩
      split
      case isFalse => exact rest
      simp only [Allowed,data5,List.forall_mem_cons]
      refine ⟨state _ (by omega) (by omega),source 5 (by decide),?_⟩
      split
      case isFalse => exact rest
      simp only [Allowed,data6,List.forall_mem_cons]
      refine ⟨state _ (by omega) (by omega),source 6 (by decide),?_⟩
      split
      case isFalse => exact rest
      simp only [Allowed,data7,List.forall_mem_cons]
      refine ⟨state _ (by omega) (by omega),source 7 (by decide),?_⟩
      split
      case isFalse => exact rest
      simp only [Allowed,data8,List.forall_mem_cons]
      refine ⟨state _ (by omega) (by omega),source 8 (by decide),?_⟩
      split
      case isFalse => exact rest
      exact rest
  simp only [Allowed,accesses,List.forall_mem_cons]
  refine ⟨.inr (.inl ⟨_,_,by unfold Fits;omega,fun _ h => .inr (.inr h),rfl⟩),?_⟩
  split
  · next work =>
    simp only [boundData,List.forall_mem_cons]
    refine ⟨state _ (by omega) (by omega),state _ (by omega) (by omega),state _ (by omega) (by omega),?_⟩
    split
    · next cap =>
      unfold roomData
      split
      · next room => exact scan ⟨work,cap,room⟩ a.count 0 (by omega)
      · exact ret
    · exact ret
  · exact ret
private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a) (hacc : accessList obs = accesses e m a)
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
    apply perm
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

theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · have scan (n i : Nat) : (scanLog e a i n).length ≤ 44+31*n := by
      induction n generalizing i with
      | zero =>
        simp only [scanLog,commitLog,appendLog,selectLog,adoptLog,outLog,List.length_cons,List.length_nil]
        split <;> simp only [List.length_cons,List.length_nil] <;> decide
      | succ n ih =>
        have tail := ih (i+1)
        rw [scanLog]
        simp only [cmp0,List.length_cons]
        split
        case isFalse => simp only [bumpLog,List.length_cons];omega
        simp only [cmp1,List.length_cons]
        split
        case isFalse => simp only [bumpLog,List.length_cons];omega
        simp only [cmp2,List.length_cons]
        split
        case isFalse => simp only [bumpLog,List.length_cons];omega
        simp only [cmp3,List.length_cons]
        split
        case isFalse => simp only [bumpLog,List.length_cons];omega
        simp only [cmp4,List.length_cons]
        split
        case isFalse => simp only [bumpLog,List.length_cons];omega
        simp only [cmp5,List.length_cons]
        split
        case isFalse => simp only [bumpLog,List.length_cons];omega
        simp only [cmp6,List.length_cons]
        split
        case isFalse => simp only [bumpLog,List.length_cons];omega
        simp only [cmp7,List.length_cons]
        split
        case isFalse => simp only [bumpLog,List.length_cons];omega
        simp only [cmp8,List.length_cons]
        split
        case isFalse => simp only [bumpLog,List.length_cons];omega
        simp only [cmp9,bumpLog,List.length_cons];omega
    have := scan a.count 0
    simp only [trace,boundLog,roomLog,beginLog,failLog,stepBound]
    repeat' split
    all_goals simp only [List.length_cons,List.length_nil] <;> omega
  · simp only [trace,List.map_cons,observe,ne_eq,List.cons_ne_nil,not_false_eq_true]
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
    fun q hq _ _ => hs.2 q hq, rollback hs, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := short e m a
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
  have path (n i : Nat) : scanLog e₁ a i n = scanLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scanLog,commitLog,appendLog,selectLog,adoptLog,outLog,hp.1]
    | succ n ih => simp only [scanLog,cmp0,cmp1,cmp2,cmp3,cmp4,cmp5,cmp6,cmp7,cmp8,cmp9,bumpLog,hp.1,ih]
  have data (n i : Nat) : scanData e₁ a i n = scanData e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scanData,commitData,appendData,selectData,adoptData,outData,returnData,hp.2.2.2.2.2.1]
    | succ n ih => rw [scanData,scanData,ih]
  simp only [trace,accesses,boundLog,roomLog,beginLog,failLog,path,boundData,roomData,data,returnData,hp.1,hp.2.2.2.2.2.1] <;> constructor <;> first | rfl | trivial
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

abbrev ControlTrace : Prop := Lantern.Reference.ProcessEth1Data.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal,.phase0,0x20000,0x30000,0x31000,0x32000,0x33000,0x8000,512,8,0x4000,0,0x8000,Vector.replicate 9 0,#[]⟩
  let mem : Mem := (((((mkCodeMem base (imageBytes .minimal)).write 0x20001 128).write 0x30001 2).write 0x32000 8).write 0x21111 64).write 0x21129 128
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((((Regs.set default .rdi (addr args.state)).set .rsi (addr args.body)).set .rdx (addr args.config)).set .rcx (addr args.scratch)).set .r8 (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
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
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by change i < 5 at hi; omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show lengthOf .minimal = 435 by decide]; bv_omega
      · change ¬(Within 0x20000 0x8000 p ∨ Within 0x30000 512 p ∨ Within 0x32000 8 p)
        unfold Within
        omega
      · intro w;have hw := ent.written w; change Within 0x20000 0x8000 p ∨ Within 0x33000 8 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := ent.written hp
      change Within 0x20000 0x8000 p ∨ Within 0x33000 8 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 435 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_process_eth1_data

namespace Lantern.X86_64.lantern_process_eth1_data

abbrev machine := Lantern.Proofs.X86_64.lantern_process_eth1_data.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_process_eth1_data.stepBound

theorem equal : Lantern.Reference.ProcessEth1Data.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_process_eth1_data.equal

theorem publicTrace : Lantern.Reference.ProcessEth1Data.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_process_eth1_data.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessEth1Data.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_process_eth1_data.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_process_eth1_data.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_process_eth1_data.controlTrace

end Lantern.X86_64.lantern_process_eth1_data
