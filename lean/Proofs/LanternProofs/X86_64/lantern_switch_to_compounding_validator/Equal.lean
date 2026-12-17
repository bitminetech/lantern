import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.SwitchToCompoundingValidator
import LanternModels.X86_64.lantern_switch_to_compounding_validatorImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_switch_to_compounding_validator

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SwitchToCompoundingValidator Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def imageBytes (p : Shape) := match p with
  | .mainnetE => lantern_switch_to_compounding_validator.bytes0
  | .mainnetG => lantern_switch_to_compounding_validator.bytes1
  | .minimalE => lantern_switch_to_compounding_validator.bytes2
  | .minimalG => lantern_switch_to_compounding_validator.bytes3

def lengthOf (_ : Shape) := 302
abbrev stepBound (_ : Memory) (_ : Args) : Nat := 74

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := addr 0}), 3⟩
private def i3 (p : Shape) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr (balRef p)}), 7⟩
private def i10 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i13 : Instr := ⟨.lea .q .r8 {base := some .r8, index := some .rsi, scale := .s8}, 4⟩
private def i17 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := addr 0}), 3⟩
private def i20 : Instr := ⟨.mov .q (.reg .r11) (.imm (addr threshold)), 10⟩
private def i30 (p : Shape) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := addr (head p)}), 7⟩
private def i37 (p : Shape) : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := addr (head p+8)}), 7⟩
private def i44 (p : Shape) : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := addr (head p+16)}), 7⟩
private def i51 : Instr := ⟨.mov .q (.reg .r10) (.reg .rcx), 3⟩
private def i54 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .r10) (.imm8 (BitVec.ofNat 8 p.bits)), 4⟩
private def i58 : Instr := ⟨.jcc .ne 22, 2⟩
private def i60 : Instr := ⟨.imulr .q .r10 (.reg .rcx) (some (addr 192)), 7⟩
private def i67 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩
private def i70 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax), 3⟩
private def i73 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.imm 192), 7⟩
private def i80 : Instr := ⟨.jcc .ae 6, 2⟩
private def i82 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private def i88 : Instr := ⟨.imulr .q .rsi (.reg .rsi) (some (addr 128)), 7⟩
private def i95 (p : Shape) : Instr := ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rdi, disp := addr (balRef p-16)}), 7⟩
private def i102 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩
private def i105 : Instr := ⟨.mov .b (.mem {base := some .rsi, disp := addr 48}) (.imm 2), 4⟩
private def i109 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r11), 3⟩
private def i112 : Instr := ⟨.jcc .a 3, 2⟩
private def i117 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩
private def i121 (p : Shape) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (head p+8)}) (.reg .rcx), 7⟩
private def i128 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := addr 0}) (.reg .r11), 3⟩
private def i131 : Instr := ⟨.bin .sub .q (.reg .r9) (.reg .r11), 3⟩
private def i134 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax), 3⟩
private def i137 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 0}), 3⟩
private def i140 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 0}) (.reg .rax), 3⟩
private def i143 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 8}), 4⟩
private def i147 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 8}) (.reg .rax), 4⟩
private def i151 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 16}), 4⟩
private def i155 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 16}) (.reg .rax), 4⟩
private def i159 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 24}), 4⟩
private def i163 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 24}) (.reg .rax), 4⟩
private def i167 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 32}), 4⟩
private def i171 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 32}) (.reg .rax), 4⟩
private def i175 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 40}), 4⟩
private def i179 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 40}) (.reg .rax), 4⟩
private def i183 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 48}), 4⟩
private def i187 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 48}) (.reg .rax), 4⟩
private def i191 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 56}), 4⟩
private def i195 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 56}) (.reg .rax), 4⟩
private def i199 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 64}), 4⟩
private def i203 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 64}) (.reg .rax), 4⟩
private def i207 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 72}), 4⟩
private def i211 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 72}) (.reg .rax), 4⟩
private def i215 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 80}) (.reg .r9), 4⟩
private def i219 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 88}) (.imm 192), 8⟩
private def i229 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 96}) (.reg .rax), 4⟩
private def i233 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 104}) (.reg .rax), 4⟩
private def i237 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 112}) (.reg .rax), 4⟩
private def i241 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 120}) (.reg .rax), 4⟩
private def i245 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 128}) (.reg .rax), 7⟩
private def i252 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 136}) (.reg .rax), 7⟩
private def i259 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 144}) (.reg .rax), 7⟩
private def i266 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 152}) (.reg .rax), 7⟩
private def i273 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 160}) (.reg .rax), 7⟩
private def i280 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 168}) (.reg .rax), 7⟩
private def i287 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 176}) (.reg .rax), 7⟩
private def i294 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 184}) (.reg .rax), 7⟩

def program (p : Shape) : List (Nat × Instr × List UInt8) := match p with
  | .mainnetE =>
    [(0, i0, [0x48, 0x8b, 0x36]),
     (3, (i3 p), [0x4c, 0x8b, 0x87, 0x38, 0x01, 0x08, 0x00]),
     (10, i10, [0x49, 0x01, 0xf8]),
     (13, i13, [0x4d, 0x8d, 0x04, 0xf0]),
     (17, i17, [0x4d, 0x8b, 0x08]),
     (20, i20, [0x49, 0xbb, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
     (30, (i30 p), [0x48, 0x8b, 0x87, 0xb8, 0xc2, 0x29, 0x00]),
     (37, (i37 p), [0x48, 0x8b, 0x8f, 0xc0, 0xc2, 0x29, 0x00]),
     (44, (i44 p), [0x48, 0x8b, 0x97, 0xc8, 0xc2, 0x29, 0x00]),
     (51, i51, [0x49, 0x89, 0xca]),
     (54, (i54 p), [0x49, 0xc1, 0xea, 0x1b]),
     (58, i58, [0x75, 0x16]),
     (60, i60, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (67, i67, [0x4c, 0x01, 0xd0]),
     (70, i70, [0x48, 0x29, 0xc2]),
     (73, i73, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (80, i80, [0x73, 0x06]),
     (82, i82, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (87, returnInstr, [0xc3]),
     (88, i88, [0x48, 0x69, 0xf6, 0x80, 0x00, 0x00, 0x00]),
     (95, (i95 p), [0x48, 0x03, 0xb7, 0x28, 0x01, 0x08, 0x00]),
     (102, i102, [0x48, 0x01, 0xfe]),
     (105, i105, [0xc6, 0x46, 0x30, 0x02]),
     (109, i109, [0x4d, 0x39, 0xd9]),
     (112, i112, [0x77, 0x03]),
     (114, zeroStatus, [0x31, 0xc0]),
     (116, returnInstr, [0xc3]),
     (117, i117, [0x48, 0x83, 0xc1, 0x01]),
     (121, (i121 p), [0x48, 0x89, 0x8f, 0xc0, 0xc2, 0x29, 0x00]),
     (128, i128, [0x4d, 0x89, 0x18]),
     (131, i131, [0x4d, 0x29, 0xd9]),
     (134, i134, [0x48, 0x01, 0xc7]),
     (137, i137, [0x48, 0x8b, 0x06]),
     (140, i140, [0x48, 0x89, 0x07]),
     (143, i143, [0x48, 0x8b, 0x46, 0x08]),
     (147, i147, [0x48, 0x89, 0x47, 0x08]),
     (151, i151, [0x48, 0x8b, 0x46, 0x10]),
     (155, i155, [0x48, 0x89, 0x47, 0x10]),
     (159, i159, [0x48, 0x8b, 0x46, 0x18]),
     (163, i163, [0x48, 0x89, 0x47, 0x18]),
     (167, i167, [0x48, 0x8b, 0x46, 0x20]),
     (171, i171, [0x48, 0x89, 0x47, 0x20]),
     (175, i175, [0x48, 0x8b, 0x46, 0x28]),
     (179, i179, [0x48, 0x89, 0x47, 0x28]),
     (183, i183, [0x48, 0x8b, 0x46, 0x30]),
     (187, i187, [0x48, 0x89, 0x47, 0x30]),
     (191, i191, [0x48, 0x8b, 0x46, 0x38]),
     (195, i195, [0x48, 0x89, 0x47, 0x38]),
     (199, i199, [0x48, 0x8b, 0x46, 0x40]),
     (203, i203, [0x48, 0x89, 0x47, 0x40]),
     (207, i207, [0x48, 0x8b, 0x46, 0x48]),
     (211, i211, [0x48, 0x89, 0x47, 0x48]),
     (215, i215, [0x4c, 0x89, 0x4f, 0x50]),
     (219, i219, [0x48, 0xc7, 0x47, 0x58, 0xc0, 0x00, 0x00, 0x00]),
     (227, zeroStatus, [0x31, 0xc0]),
     (229, i229, [0x48, 0x89, 0x47, 0x60]),
     (233, i233, [0x48, 0x89, 0x47, 0x68]),
     (237, i237, [0x48, 0x89, 0x47, 0x70]),
     (241, i241, [0x48, 0x89, 0x47, 0x78]),
     (245, i245, [0x48, 0x89, 0x87, 0x80, 0x00, 0x00, 0x00]),
     (252, i252, [0x48, 0x89, 0x87, 0x88, 0x00, 0x00, 0x00]),
     (259, i259, [0x48, 0x89, 0x87, 0x90, 0x00, 0x00, 0x00]),
     (266, i266, [0x48, 0x89, 0x87, 0x98, 0x00, 0x00, 0x00]),
     (273, i273, [0x48, 0x89, 0x87, 0xa0, 0x00, 0x00, 0x00]),
     (280, i280, [0x48, 0x89, 0x87, 0xa8, 0x00, 0x00, 0x00]),
     (287, i287, [0x48, 0x89, 0x87, 0xb0, 0x00, 0x00, 0x00]),
     (294, i294, [0x48, 0x89, 0x87, 0xb8, 0x00, 0x00, 0x00]),
     (301, returnInstr, [0xc3])]
  | .mainnetG =>
    [(0, i0, [0x48, 0x8b, 0x36]),
     (3, (i3 p), [0x4c, 0x8b, 0x87, 0x38, 0x01, 0x08, 0x00]),
     (10, i10, [0x49, 0x01, 0xf8]),
     (13, i13, [0x4d, 0x8d, 0x04, 0xf0]),
     (17, i17, [0x4d, 0x8b, 0x08]),
     (20, i20, [0x49, 0xbb, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
     (30, (i30 p), [0x48, 0x8b, 0x87, 0xc8, 0xc2, 0x29, 0x00]),
     (37, (i37 p), [0x48, 0x8b, 0x8f, 0xd0, 0xc2, 0x29, 0x00]),
     (44, (i44 p), [0x48, 0x8b, 0x97, 0xd8, 0xc2, 0x29, 0x00]),
     (51, i51, [0x49, 0x89, 0xca]),
     (54, (i54 p), [0x49, 0xc1, 0xea, 0x3f]),
     (58, i58, [0x75, 0x16]),
     (60, i60, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (67, i67, [0x4c, 0x01, 0xd0]),
     (70, i70, [0x48, 0x29, 0xc2]),
     (73, i73, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (80, i80, [0x73, 0x06]),
     (82, i82, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (87, returnInstr, [0xc3]),
     (88, i88, [0x48, 0x69, 0xf6, 0x80, 0x00, 0x00, 0x00]),
     (95, (i95 p), [0x48, 0x03, 0xb7, 0x28, 0x01, 0x08, 0x00]),
     (102, i102, [0x48, 0x01, 0xfe]),
     (105, i105, [0xc6, 0x46, 0x30, 0x02]),
     (109, i109, [0x4d, 0x39, 0xd9]),
     (112, i112, [0x77, 0x03]),
     (114, zeroStatus, [0x31, 0xc0]),
     (116, returnInstr, [0xc3]),
     (117, i117, [0x48, 0x83, 0xc1, 0x01]),
     (121, (i121 p), [0x48, 0x89, 0x8f, 0xd0, 0xc2, 0x29, 0x00]),
     (128, i128, [0x4d, 0x89, 0x18]),
     (131, i131, [0x4d, 0x29, 0xd9]),
     (134, i134, [0x48, 0x01, 0xc7]),
     (137, i137, [0x48, 0x8b, 0x06]),
     (140, i140, [0x48, 0x89, 0x07]),
     (143, i143, [0x48, 0x8b, 0x46, 0x08]),
     (147, i147, [0x48, 0x89, 0x47, 0x08]),
     (151, i151, [0x48, 0x8b, 0x46, 0x10]),
     (155, i155, [0x48, 0x89, 0x47, 0x10]),
     (159, i159, [0x48, 0x8b, 0x46, 0x18]),
     (163, i163, [0x48, 0x89, 0x47, 0x18]),
     (167, i167, [0x48, 0x8b, 0x46, 0x20]),
     (171, i171, [0x48, 0x89, 0x47, 0x20]),
     (175, i175, [0x48, 0x8b, 0x46, 0x28]),
     (179, i179, [0x48, 0x89, 0x47, 0x28]),
     (183, i183, [0x48, 0x8b, 0x46, 0x30]),
     (187, i187, [0x48, 0x89, 0x47, 0x30]),
     (191, i191, [0x48, 0x8b, 0x46, 0x38]),
     (195, i195, [0x48, 0x89, 0x47, 0x38]),
     (199, i199, [0x48, 0x8b, 0x46, 0x40]),
     (203, i203, [0x48, 0x89, 0x47, 0x40]),
     (207, i207, [0x48, 0x8b, 0x46, 0x48]),
     (211, i211, [0x48, 0x89, 0x47, 0x48]),
     (215, i215, [0x4c, 0x89, 0x4f, 0x50]),
     (219, i219, [0x48, 0xc7, 0x47, 0x58, 0xc0, 0x00, 0x00, 0x00]),
     (227, zeroStatus, [0x31, 0xc0]),
     (229, i229, [0x48, 0x89, 0x47, 0x60]),
     (233, i233, [0x48, 0x89, 0x47, 0x68]),
     (237, i237, [0x48, 0x89, 0x47, 0x70]),
     (241, i241, [0x48, 0x89, 0x47, 0x78]),
     (245, i245, [0x48, 0x89, 0x87, 0x80, 0x00, 0x00, 0x00]),
     (252, i252, [0x48, 0x89, 0x87, 0x88, 0x00, 0x00, 0x00]),
     (259, i259, [0x48, 0x89, 0x87, 0x90, 0x00, 0x00, 0x00]),
     (266, i266, [0x48, 0x89, 0x87, 0x98, 0x00, 0x00, 0x00]),
     (273, i273, [0x48, 0x89, 0x87, 0xa0, 0x00, 0x00, 0x00]),
     (280, i280, [0x48, 0x89, 0x87, 0xa8, 0x00, 0x00, 0x00]),
     (287, i287, [0x48, 0x89, 0x87, 0xb0, 0x00, 0x00, 0x00]),
     (294, i294, [0x48, 0x89, 0x87, 0xb8, 0x00, 0x00, 0x00]),
     (301, returnInstr, [0xc3])]
  | .minimalE =>
    [(0, i0, [0x48, 0x8b, 0x36]),
     (3, (i3 p), [0x4c, 0x8b, 0x87, 0x38, 0x11, 0x00, 0x00]),
     (10, i10, [0x49, 0x01, 0xf8]),
     (13, i13, [0x4d, 0x8d, 0x04, 0xf0]),
     (17, i17, [0x4d, 0x8b, 0x08]),
     (20, i20, [0x49, 0xbb, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
     (30, (i30 p), [0x48, 0x8b, 0x87, 0xb8, 0x28, 0x00, 0x00]),
     (37, (i37 p), [0x48, 0x8b, 0x8f, 0xc0, 0x28, 0x00, 0x00]),
     (44, (i44 p), [0x48, 0x8b, 0x97, 0xc8, 0x28, 0x00, 0x00]),
     (51, i51, [0x49, 0x89, 0xca]),
     (54, (i54 p), [0x49, 0xc1, 0xea, 0x1b]),
     (58, i58, [0x75, 0x16]),
     (60, i60, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (67, i67, [0x4c, 0x01, 0xd0]),
     (70, i70, [0x48, 0x29, 0xc2]),
     (73, i73, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (80, i80, [0x73, 0x06]),
     (82, i82, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (87, returnInstr, [0xc3]),
     (88, i88, [0x48, 0x69, 0xf6, 0x80, 0x00, 0x00, 0x00]),
     (95, (i95 p), [0x48, 0x03, 0xb7, 0x28, 0x11, 0x00, 0x00]),
     (102, i102, [0x48, 0x01, 0xfe]),
     (105, i105, [0xc6, 0x46, 0x30, 0x02]),
     (109, i109, [0x4d, 0x39, 0xd9]),
     (112, i112, [0x77, 0x03]),
     (114, zeroStatus, [0x31, 0xc0]),
     (116, returnInstr, [0xc3]),
     (117, i117, [0x48, 0x83, 0xc1, 0x01]),
     (121, (i121 p), [0x48, 0x89, 0x8f, 0xc0, 0x28, 0x00, 0x00]),
     (128, i128, [0x4d, 0x89, 0x18]),
     (131, i131, [0x4d, 0x29, 0xd9]),
     (134, i134, [0x48, 0x01, 0xc7]),
     (137, i137, [0x48, 0x8b, 0x06]),
     (140, i140, [0x48, 0x89, 0x07]),
     (143, i143, [0x48, 0x8b, 0x46, 0x08]),
     (147, i147, [0x48, 0x89, 0x47, 0x08]),
     (151, i151, [0x48, 0x8b, 0x46, 0x10]),
     (155, i155, [0x48, 0x89, 0x47, 0x10]),
     (159, i159, [0x48, 0x8b, 0x46, 0x18]),
     (163, i163, [0x48, 0x89, 0x47, 0x18]),
     (167, i167, [0x48, 0x8b, 0x46, 0x20]),
     (171, i171, [0x48, 0x89, 0x47, 0x20]),
     (175, i175, [0x48, 0x8b, 0x46, 0x28]),
     (179, i179, [0x48, 0x89, 0x47, 0x28]),
     (183, i183, [0x48, 0x8b, 0x46, 0x30]),
     (187, i187, [0x48, 0x89, 0x47, 0x30]),
     (191, i191, [0x48, 0x8b, 0x46, 0x38]),
     (195, i195, [0x48, 0x89, 0x47, 0x38]),
     (199, i199, [0x48, 0x8b, 0x46, 0x40]),
     (203, i203, [0x48, 0x89, 0x47, 0x40]),
     (207, i207, [0x48, 0x8b, 0x46, 0x48]),
     (211, i211, [0x48, 0x89, 0x47, 0x48]),
     (215, i215, [0x4c, 0x89, 0x4f, 0x50]),
     (219, i219, [0x48, 0xc7, 0x47, 0x58, 0xc0, 0x00, 0x00, 0x00]),
     (227, zeroStatus, [0x31, 0xc0]),
     (229, i229, [0x48, 0x89, 0x47, 0x60]),
     (233, i233, [0x48, 0x89, 0x47, 0x68]),
     (237, i237, [0x48, 0x89, 0x47, 0x70]),
     (241, i241, [0x48, 0x89, 0x47, 0x78]),
     (245, i245, [0x48, 0x89, 0x87, 0x80, 0x00, 0x00, 0x00]),
     (252, i252, [0x48, 0x89, 0x87, 0x88, 0x00, 0x00, 0x00]),
     (259, i259, [0x48, 0x89, 0x87, 0x90, 0x00, 0x00, 0x00]),
     (266, i266, [0x48, 0x89, 0x87, 0x98, 0x00, 0x00, 0x00]),
     (273, i273, [0x48, 0x89, 0x87, 0xa0, 0x00, 0x00, 0x00]),
     (280, i280, [0x48, 0x89, 0x87, 0xa8, 0x00, 0x00, 0x00]),
     (287, i287, [0x48, 0x89, 0x87, 0xb0, 0x00, 0x00, 0x00]),
     (294, i294, [0x48, 0x89, 0x87, 0xb8, 0x00, 0x00, 0x00]),
     (301, returnInstr, [0xc3])]
  | .minimalG =>
    [(0, i0, [0x48, 0x8b, 0x36]),
     (3, (i3 p), [0x4c, 0x8b, 0x87, 0x38, 0x11, 0x00, 0x00]),
     (10, i10, [0x49, 0x01, 0xf8]),
     (13, i13, [0x4d, 0x8d, 0x04, 0xf0]),
     (17, i17, [0x4d, 0x8b, 0x08]),
     (20, i20, [0x49, 0xbb, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
     (30, (i30 p), [0x48, 0x8b, 0x87, 0xc8, 0x28, 0x00, 0x00]),
     (37, (i37 p), [0x48, 0x8b, 0x8f, 0xd0, 0x28, 0x00, 0x00]),
     (44, (i44 p), [0x48, 0x8b, 0x97, 0xd8, 0x28, 0x00, 0x00]),
     (51, i51, [0x49, 0x89, 0xca]),
     (54, (i54 p), [0x49, 0xc1, 0xea, 0x3f]),
     (58, i58, [0x75, 0x16]),
     (60, i60, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (67, i67, [0x4c, 0x01, 0xd0]),
     (70, i70, [0x48, 0x29, 0xc2]),
     (73, i73, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (80, i80, [0x73, 0x06]),
     (82, i82, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (87, returnInstr, [0xc3]),
     (88, i88, [0x48, 0x69, 0xf6, 0x80, 0x00, 0x00, 0x00]),
     (95, (i95 p), [0x48, 0x03, 0xb7, 0x28, 0x11, 0x00, 0x00]),
     (102, i102, [0x48, 0x01, 0xfe]),
     (105, i105, [0xc6, 0x46, 0x30, 0x02]),
     (109, i109, [0x4d, 0x39, 0xd9]),
     (112, i112, [0x77, 0x03]),
     (114, zeroStatus, [0x31, 0xc0]),
     (116, returnInstr, [0xc3]),
     (117, i117, [0x48, 0x83, 0xc1, 0x01]),
     (121, (i121 p), [0x48, 0x89, 0x8f, 0xd0, 0x28, 0x00, 0x00]),
     (128, i128, [0x4d, 0x89, 0x18]),
     (131, i131, [0x4d, 0x29, 0xd9]),
     (134, i134, [0x48, 0x01, 0xc7]),
     (137, i137, [0x48, 0x8b, 0x06]),
     (140, i140, [0x48, 0x89, 0x07]),
     (143, i143, [0x48, 0x8b, 0x46, 0x08]),
     (147, i147, [0x48, 0x89, 0x47, 0x08]),
     (151, i151, [0x48, 0x8b, 0x46, 0x10]),
     (155, i155, [0x48, 0x89, 0x47, 0x10]),
     (159, i159, [0x48, 0x8b, 0x46, 0x18]),
     (163, i163, [0x48, 0x89, 0x47, 0x18]),
     (167, i167, [0x48, 0x8b, 0x46, 0x20]),
     (171, i171, [0x48, 0x89, 0x47, 0x20]),
     (175, i175, [0x48, 0x8b, 0x46, 0x28]),
     (179, i179, [0x48, 0x89, 0x47, 0x28]),
     (183, i183, [0x48, 0x8b, 0x46, 0x30]),
     (187, i187, [0x48, 0x89, 0x47, 0x30]),
     (191, i191, [0x48, 0x8b, 0x46, 0x38]),
     (195, i195, [0x48, 0x89, 0x47, 0x38]),
     (199, i199, [0x48, 0x8b, 0x46, 0x40]),
     (203, i203, [0x48, 0x89, 0x47, 0x40]),
     (207, i207, [0x48, 0x8b, 0x46, 0x48]),
     (211, i211, [0x48, 0x89, 0x47, 0x48]),
     (215, i215, [0x4c, 0x89, 0x4f, 0x50]),
     (219, i219, [0x48, 0xc7, 0x47, 0x58, 0xc0, 0x00, 0x00, 0x00]),
     (227, zeroStatus, [0x31, 0xc0]),
     (229, i229, [0x48, 0x89, 0x47, 0x60]),
     (233, i233, [0x48, 0x89, 0x47, 0x68]),
     (237, i237, [0x48, 0x89, 0x47, 0x70]),
     (241, i241, [0x48, 0x89, 0x47, 0x78]),
     (245, i245, [0x48, 0x89, 0x87, 0x80, 0x00, 0x00, 0x00]),
     (252, i252, [0x48, 0x89, 0x87, 0x88, 0x00, 0x00, 0x00]),
     (259, i259, [0x48, 0x89, 0x87, 0x90, 0x00, 0x00, 0x00]),
     (266, i266, [0x48, 0x89, 0x87, 0x98, 0x00, 0x00, 0x00]),
     (273, i273, [0x48, 0x89, 0x87, 0xa0, 0x00, 0x00, 0x00]),
     (280, i280, [0x48, 0x89, 0x87, 0xa8, 0x00, 0x00, 0x00]),
     (287, i287, [0x48, 0x89, 0x87, 0xb0, 0x00, 0x00, 0x00]),
     (294, i294, [0x48, 0x89, 0x87, 0xb8, 0x00, 0x00, 0x00]),
     (301, returnInstr, [0xc3])]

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

private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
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

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsi + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.mem.readSize .q (s.regs.get .rsi + addr 0)) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i3Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i3 p) s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr (balRef p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i3Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i3 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr (balRef p))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i17Step {s : Cpu} (h : s.ms = none) :
    X86.step i17 s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .r8 + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i17Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i17 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .r8 + addr 0)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i17Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i30Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i30 p) s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + addr (head p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i30Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i30 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + addr (head p))) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i30Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i37Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i37 p) s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + addr (head p+8)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i37,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i37Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i37 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rdi + addr (head p+8))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i37Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i44Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i44 p) s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdi + addr (head p+16)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i44,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i44Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i44 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rdi + addr (head p+16))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i44Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i137Step {s : Cpu} (h : s.ms = none) :
    X86.step i137 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i137,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i137Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i137 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 0)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i137Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i143Step {s : Cpu} (h : s.ms = none) :
    X86.step i143 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i143,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i143Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i143 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 8)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i143Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i151Step {s : Cpu} (h : s.ms = none) :
    X86.step i151 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i151,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i151Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i151 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i151Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i159Step {s : Cpu} (h : s.ms = none) :
    X86.step i159 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 24))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i159,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i159Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i159 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 24)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i159Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i167Step {s : Cpu} (h : s.ms = none) :
    X86.step i167 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 32))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i167,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i167Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i167 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 32)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i167Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i175Step {s : Cpu} (h : s.ms = none) :
    X86.step i175 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 40))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i175,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i175Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i175 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 40)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i175Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i183Step {s : Cpu} (h : s.ms = none) :
    X86.step i183 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i183,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i183Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i183 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 48)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i183Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i191Step {s : Cpu} (h : s.ms = none) :
    X86.step i191 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 56))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i191,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i191Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i191 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 56)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i191Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i199Step {s : Cpu} (h : s.ms = none) :
    X86.step i199 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 64))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i199,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i199Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i199 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 64)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i199Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i207Step {s : Cpu} (h : s.ms = none) :
    X86.step i207 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 72))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i207,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i207Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i207 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 72)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i207Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i10Step {s : Cpu} (h : s.ms = none) :
    X86.step i10 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdi) s.flags)).setReg .q .r8 (s.regs.get .r8 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i10Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i10 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i10Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i67Step {s : Cpu} (h : s.ms = none) :
    X86.step i67 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r10) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i67,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i67Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i67 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .r10) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i67Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i70Step {s : Cpu} (h : s.ms = none) :
    X86.step i70 s = ((s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rax) s.flags)).setReg .q .rdx (s.regs.get .rdx - s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i70Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i70 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rdx - s.regs.get .rax) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i70Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i117Step {s : Cpu} (h : s.ms = none) :
    X86.step i117 s = ((s.setFlags (Flags.add .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i117,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i117Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i117 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx + 1) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i117Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i131Step {s : Cpu} (h : s.ms = none) :
    X86.step i131 s = ((s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r11) s.flags)).setReg .q .r9 (s.regs.get .r9 - s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i131,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i131Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i131 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 - s.regs.get .r11) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i131Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i102Step {s : Cpu} (h : s.ms = none) :
    X86.step i102 s = ((s.setFlags (Flags.add .q (s.regs.get .rsi) (s.regs.get .rdi) s.flags)).setReg .q .rsi (s.regs.get .rsi + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i102,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i102Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i102 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.regs.get .rsi + s.regs.get .rdi) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i102Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i134Step {s : Cpu} (h : s.ms = none) :
    X86.step i134 s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .rax) s.flags)).setReg .q .rdi (s.regs.get .rdi + s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i134,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i134Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i134 s) :
    At e b (i+3) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + s.regs.get .rax) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i134Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i51Step {s : Cpu} (h : s.ms = none) :
    X86.step i51 s = (s.setReg .q .r10 (s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i51,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i51Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i51 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .rcx) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i51Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i13Step {s : Cpu} (h : s.ms = none) :
    X86.step i13 s = (s.setReg .q .r8 (s.regs.get .r8 + s.regs.get .rsi * 8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i13,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i13Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i13 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + s.regs.get .rsi * 8) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i13Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i20Step {s : Cpu} (h : s.ms = none) :
    X86.step i20 s = (s.setReg .q .r11 (addr threshold)).setRip (s.rip + 10) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i20Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i20 s) :
    At e b (i+10) mem ∧ b.regs.get .r11 = (addr threshold) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i20Step h.live]
  refine ⟨h.same (len := 10) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i95Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i95 p) s = ((s.setFlags (Flags.add .q (s.regs.get .rsi) (s.mem.readSize .q (s.regs.get .rdi + addr (balRef p-16))) s.flags)).setReg .q .rsi (s.regs.get .rsi + s.mem.readSize .q (s.regs.get .rdi + addr (balRef p-16)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i95,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i95Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i95 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rsi = (s.regs.get .rsi + s.mem.readSize .q (s.regs.get .rdi + addr (balRef p-16))) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i95Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
open lantern_db_size (put next)
def shiftReg (s : Cpu) (kind : ShiftKind) (reg : GPR) (count : Nat) (value : Val) : Cpu :=
  next { put s reg value with
    flags := Flags.shiftFlags kind .q (s.regs.get reg) value count
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4
theorem limitStep (p : Shape) (s : Cpu) (h : Live s) :
    step (i54 p) s =
    shiftReg s .shr .r10 (p.bits) (s.regs.get .r10 >>> (p.bits)) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (p.bits)) = p.bits := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (p.bits)) ≠ 0 := by cases p <;> decide
  rw [i54, step_shift_reg_nonzero .shr .q .r10 _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

theorem limitZF (s : Cpu) (p : Shape) (word : Val) :
    (shiftReg s .shr .r10 (p.bits) word).flags.zf = (word == 0) := by
  dsimp only [shiftReg, Flags.shiftFlags, Flags.fromResult, Value.isZero]
  rw [trunc_q]
private theorem i54Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i54 p) s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = s.regs.get .r10 >>> (p.bits) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,limitStep p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · intro g hg; cases g <;> first | contradiction | rfl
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
private theorem i60Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i60 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = s.regs.get .rcx * addr 192 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i60,step_imulr .q .r10 _ (some (addr 192)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i88Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i88 s) :
    At e b (i+7) mem ∧ b.regs.get .rsi = s.regs.get .rsi * addr 128 ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i88,step_imulr .q .rsi _ (some (addr 128)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i109Step {s : Cpu} (h : s.ms = none) :
    X86.step i109 s = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i109,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i109Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i109 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i109Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i73Step {s : Cpu} (h : s.ms = none) :
    X86.step i73 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (192) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i73,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i73Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i73 s) :
    At e b (i+7) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (192) s.flags)).flags := by
  rw [hb,i73Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump112 {e : Env} {s t : Cpu} {a : Args}
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base s.mem) (h : At e s 112 mem) (ht : t = step i112 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .a s.flags = decide P) :
    At e t (if P then 117 else 114) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 114 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (3) = e.base + addr 117 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (3)) = true := by
    rw [jump]
    exact (img.2 ⟨117,by rw [bodySize];cases shape a <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 117 else e.base+addr 114} := by
    rw [ht,i112,step_jcc .a _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump58 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 58 e.cpu.mem) (ht : t = step i58 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 82 else 60) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 60 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (22) = e.base + addr 82 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (22)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨82,by rw [bodySize];cases shape a <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 82 else e.base+addr 60} := by
    rw [ht,i58,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump80 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 80 e.cpu.mem) (ht : t = step i80 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 88 else 82) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 82 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (6) = e.base + addr 88 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (6)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨88,by rw [bodySize];cases shape a <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 88 else e.base+addr 82} := by
    rw [ht,i80,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i121Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i121 p) s = (s.writeMem .q (s.regs.get .rdi + addr (head p+8)) (s.regs.get .rcx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i121,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i128Step {s : Cpu} (h : s.ms = none) :
    X86.step i128 s = (s.writeMem .q (s.regs.get .r8 + addr 0) (s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i128,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i215Step {s : Cpu} (h : s.ms = none) :
    X86.step i215 s = (s.writeMem .q (s.regs.get .rdi + addr 80) (s.regs.get .r9)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i215,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i140Step {s : Cpu} (h : s.ms = none) :
    X86.step i140 s = (s.writeMem .q (s.regs.get .rdi + addr 0) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i140,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i147Step {s : Cpu} (h : s.ms = none) :
    X86.step i147 s = (s.writeMem .q (s.regs.get .rdi + addr 8) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i147,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i155Step {s : Cpu} (h : s.ms = none) :
    X86.step i155 s = (s.writeMem .q (s.regs.get .rdi + addr 16) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i155,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i163Step {s : Cpu} (h : s.ms = none) :
    X86.step i163 s = (s.writeMem .q (s.regs.get .rdi + addr 24) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i163,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i171Step {s : Cpu} (h : s.ms = none) :
    X86.step i171 s = (s.writeMem .q (s.regs.get .rdi + addr 32) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i171,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i179Step {s : Cpu} (h : s.ms = none) :
    X86.step i179 s = (s.writeMem .q (s.regs.get .rdi + addr 40) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i179,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i187Step {s : Cpu} (h : s.ms = none) :
    X86.step i187 s = (s.writeMem .q (s.regs.get .rdi + addr 48) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i187,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i195Step {s : Cpu} (h : s.ms = none) :
    X86.step i195 s = (s.writeMem .q (s.regs.get .rdi + addr 56) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i195,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i203Step {s : Cpu} (h : s.ms = none) :
    X86.step i203 s = (s.writeMem .q (s.regs.get .rdi + addr 64) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i203,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i211Step {s : Cpu} (h : s.ms = none) :
    X86.step i211 s = (s.writeMem .q (s.regs.get .rdi + addr 72) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i211,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i229Step {s : Cpu} (h : s.ms = none) :
    X86.step i229 s = (s.writeMem .q (s.regs.get .rdi + addr 96) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i229,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i233Step {s : Cpu} (h : s.ms = none) :
    X86.step i233 s = (s.writeMem .q (s.regs.get .rdi + addr 104) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i233,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i237Step {s : Cpu} (h : s.ms = none) :
    X86.step i237 s = (s.writeMem .q (s.regs.get .rdi + addr 112) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i237,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i241Step {s : Cpu} (h : s.ms = none) :
    X86.step i241 s = (s.writeMem .q (s.regs.get .rdi + addr 120) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i241,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i245Step {s : Cpu} (h : s.ms = none) :
    X86.step i245 s = (s.writeMem .q (s.regs.get .rdi + addr 128) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i245,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i252Step {s : Cpu} (h : s.ms = none) :
    X86.step i252 s = (s.writeMem .q (s.regs.get .rdi + addr 136) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i252,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i259Step {s : Cpu} (h : s.ms = none) :
    X86.step i259 s = (s.writeMem .q (s.regs.get .rdi + addr 144) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i259,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i266Step {s : Cpu} (h : s.ms = none) :
    X86.step i266 s = (s.writeMem .q (s.regs.get .rdi + addr 152) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i266,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i273Step {s : Cpu} (h : s.ms = none) :
    X86.step i273 s = (s.writeMem .q (s.regs.get .rdi + addr 160) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i273,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i280Step {s : Cpu} (h : s.ms = none) :
    X86.step i280 s = (s.writeMem .q (s.regs.get .rdi + addr 168) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i280,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i287Step {s : Cpu} (h : s.ms = none) :
    X86.step i287 s = (s.writeMem .q (s.regs.get .rdi + addr 176) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i287,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i294Step {s : Cpu} (h : s.ms = none) :
    X86.step i294 s = (s.writeMem .q (s.regs.get .rdi + addr 184) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i294,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i219Step {s : Cpu} (h : s.ms = none) :
    X86.step i219 s = (s.writeMem .q (s.regs.get .rdi + addr 88) 192).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i219,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i82Step {s : Cpu} (h : s.ms = none) :
    X86.step i82 s =
      (s.setReg .d .rax (1#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i82,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i82Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i82 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i82Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i114Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i114Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i114Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i227Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i227Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i227Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
def padLog (e : Env) : Log := (e.base+addr 227,zeroStatus) :: (e.base+addr 229,i229) :: (e.base+addr 233,i233) :: (e.base+addr 237,i237) :: (e.base+addr 241,i241) :: (e.base+addr 245,i245) :: (e.base+addr 252,i252) :: (e.base+addr 259,i259) :: (e.base+addr 266,i266) :: (e.base+addr 273,i273) :: (e.base+addr 280,i280) :: (e.base+addr 287,i287) :: (e.base+addr 294,i294) :: (e.base+addr 301,returnInstr) :: []
def payLog (e : Env) : Log := (e.base+addr 215,i215) :: (e.base+addr 219,i219) :: padLog e
def copyLog (e : Env) : Log := (e.base+addr 137,i137) :: (e.base+addr 140,i140) :: (e.base+addr 143,i143) :: (e.base+addr 147,i147) :: (e.base+addr 151,i151) :: (e.base+addr 155,i155) :: (e.base+addr 159,i159) :: (e.base+addr 163,i163) :: (e.base+addr 167,i167) :: (e.base+addr 171,i171) :: (e.base+addr 175,i175) :: (e.base+addr 179,i179) :: (e.base+addr 183,i183) :: (e.base+addr 187,i187) :: (e.base+addr 191,i191) :: (e.base+addr 195,i195) :: (e.base+addr 199,i199) :: (e.base+addr 203,i203) :: (e.base+addr 207,i207) :: (e.base+addr 211,i211) :: payLog e
def commitLog (e : Env) (a : Args) : Log := (e.base+addr 117,i117) :: (e.base+addr 121,(i121 (shape a))) :: (e.base+addr 128,i128) :: (e.base+addr 131,i131) :: (e.base+addr 134,i134) :: copyLog e
def doneLog (e : Env) : Log := (e.base+addr 114,zeroStatus) :: (e.base+addr 116,returnInstr) :: []
def prefixLog (e : Env) (a : Args) : Log := (e.base+addr 88,i88) :: (e.base+addr 95,(i95 (shape a))) :: (e.base+addr 102,i102) :: (e.base+addr 105,i105) :: (e.base+addr 109,i109) :: (e.base+addr 112,i112) ::
  (if threshold < a.balance then commitLog e a else doneLog e)
def missLog (e : Env) : Log := (e.base+addr 82,i82) :: (e.base+addr 87,returnInstr) :: []
def roomLog (e : Env) (a : Args) : Log := (e.base+addr 60,i60) :: (e.base+addr 67,i67) :: (e.base+addr 70,i70) :: (e.base+addr 73,i73) :: (e.base+addr 80,i80) ::
  (if 192 ≤ room a then prefixLog e a else missLog e)
def capLog (e : Env) (a : Args) : Log := (e.base+addr 30,(i30 (shape a))) :: (e.base+addr 37,(i37 (shape a))) :: (e.base+addr 44,(i44 (shape a))) :: (e.base+addr 51,i51) :: (e.base+addr 54,(i54 (shape a))) :: (e.base+addr 58,i58) ::
  (if a.count >>> (shape a).bits ≠ 0 then missLog e else roomLog e a)
def trace (e : Env) (_ : Memory) (a : Args) : Log := (e.base+addr 0,i0) :: (e.base+addr 3,(i3 (shape a))) :: (e.base+addr 10,i10) :: (e.base+addr 13,i13) :: (e.base+addr 17,i17) :: (e.base+addr 20,i20) :: capLog e a
def padData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (dst a+8*12),8⟩ :: ⟨true,addr (dst a+8*13),8⟩ :: ⟨true,addr (dst a+8*14),8⟩ :: ⟨true,addr (dst a+8*15),8⟩ :: ⟨true,addr (dst a+8*16),8⟩ :: ⟨true,addr (dst a+8*17),8⟩ :: ⟨true,addr (dst a+8*18),8⟩ :: ⟨true,addr (dst a+8*19),8⟩ :: ⟨true,addr (dst a+8*20),8⟩ :: ⟨true,addr (dst a+8*21),8⟩ :: ⟨true,addr (dst a+8*22),8⟩ :: ⟨true,addr (dst a+8*23),8⟩ :: returnData e
def payData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (dst a+8*10),8⟩ :: ⟨true,addr (dst a+8*11),8⟩ :: padData e a
def copyData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (src a+8*0),8⟩ :: ⟨true,addr (dst a+8*0),8⟩ :: ⟨false,addr (src a+8*1),8⟩ :: ⟨true,addr (dst a+8*1),8⟩ :: ⟨false,addr (src a+8*2),8⟩ :: ⟨true,addr (dst a+8*2),8⟩ :: ⟨false,addr (src a+8*3),8⟩ :: ⟨true,addr (dst a+8*3),8⟩ :: ⟨false,addr (src a+8*4),8⟩ :: ⟨true,addr (dst a+8*4),8⟩ :: ⟨false,addr (src a+8*5),8⟩ :: ⟨true,addr (dst a+8*5),8⟩ :: ⟨false,addr (src a+8*6),8⟩ :: ⟨true,addr (dst a+8*6),8⟩ :: ⟨false,addr (src a+8*7),8⟩ :: ⟨true,addr (dst a+8*7),8⟩ :: ⟨false,addr (src a+8*8),8⟩ :: ⟨true,addr (dst a+8*8),8⟩ :: ⟨false,addr (src a+8*9),8⟩ :: ⟨true,addr (dst a+8*9),8⟩ :: payData e a
def commitData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (base a+8),8⟩ :: ⟨true,addr (cell a),8⟩ :: copyData e a
def prefixData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (valRef a),8⟩ :: ⟨true,addr (credential a),1⟩ ::
    (if threshold < a.balance then commitData e a else returnData e)
def roomData (e : Env) (a : Args) := if 192 ≤ room a then prefixData e a else returnData e
def capData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (base a),8⟩ :: ⟨false,addr (base a+8),8⟩ :: ⟨false,addr (base a+16),8⟩ ::
  (if a.count >>> (shape a).bits ≠ 0 then returnData e else roomData e a)
def accesses (e : Env) (_ : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.index,8⟩ :: ⟨false,addr (header a),8⟩ :: ⟨false,addr (cell a),8⟩ ::
  capData e a

private theorem pad {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s227 : Cpu) (H227 : At e s227 227 s227.mem)
    (dest : s227.regs.get .rdi = addr (dst a))
    (ok : Good a) (img227 : bytesLoaded (imageBytes (shape a)) e.base s227.mem)
    (pref : Filled m a 12 s227.mem.read)
    : Runs e m a s227 (padLog e) (padData e a) := by
  have hb := he.bounds
  have hd := he.space ok
  obtain ⟨s229,eq227⟩ : ∃ t, t = step zeroStatus s227 := ⟨_,rfl⟩
  obtain ⟨H229,set227,keep227⟩ := i227Write H227 eq227
  have img229 : bytesLoaded (imageBytes (shape a)) e.base s229.mem := by rw [H229.memory];exact img227
  obtain ⟨s233,eq229⟩ : ∃ t, t = step i229 s229 := ⟨_,rfl⟩
  have loc229 : s229.regs.get .rdi + addr (96) = addr (dst a+8*12) := by rw [keep227 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs229 : accessOf i229 s229 = [⟨true,addr (dst a+8*12),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i229,Ea.addr,Ea.offset] <;> simpa [addr] using loc229
  have val229 : s229.regs.get .rax = addr (0) := by rw [set227] <;> rfl
  have regs229 : s233.regs = s229.regs := by rw [eq229,i229Step H229.live];rfl
  have H233 : At e s233 233 s233.mem := by
    rw [eq229,i229Step H229.live]
    exact ⟨H229.live,by rw [Cpu.setRip_rip,H229.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H229.regs,H229.direction,H229.fp⟩
  have mem229 : s233.mem = s229.mem.writeSize .q (addr (dst a+8*12)) (addr (0)) := by
    rw [eq229,i229Step H229.live,loc229,val229] <;> rfl
  obtain ⟨img233,w229⟩ := write ha img229 (dst a+8*12) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 12) (by decide) h)
  rw [← mem229] at img233 w229
  rw [H229.memory] at w229
  have p13 := pref.next (switchEntry he) ok (by decide) w229
  obtain ⟨s237,eq233⟩ : ∃ t, t = step i233 s233 := ⟨_,rfl⟩
  have loc233 : s233.regs.get .rdi + addr (104) = addr (dst a+8*13) := by rw [regs229,keep227 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs233 : accessOf i233 s233 = [⟨true,addr (dst a+8*13),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i233,Ea.addr,Ea.offset] <;> simpa [addr] using loc233
  have val233 : s233.regs.get .rax = addr (0) := by rw [regs229,set227] <;> rfl
  have regs233 : s237.regs = s233.regs := by rw [eq233,i233Step H233.live];rfl
  have H237 : At e s237 237 s237.mem := by
    rw [eq233,i233Step H233.live]
    exact ⟨H233.live,by rw [Cpu.setRip_rip,H233.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H233.regs,H233.direction,H233.fp⟩
  have mem233 : s237.mem = s233.mem.writeSize .q (addr (dst a+8*13)) (addr (0)) := by
    rw [eq233,i233Step H233.live,loc233,val233] <;> rfl
  obtain ⟨img237,w233⟩ := write ha img233 (dst a+8*13) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 13) (by decide) h)
  rw [← mem233] at img237 w233
  have p14 := p13.next (switchEntry he) ok (by decide) w233
  obtain ⟨s241,eq237⟩ : ∃ t, t = step i237 s237 := ⟨_,rfl⟩
  have loc237 : s237.regs.get .rdi + addr (112) = addr (dst a+8*14) := by rw [regs233,regs229,keep227 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs237 : accessOf i237 s237 = [⟨true,addr (dst a+8*14),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i237,Ea.addr,Ea.offset] <;> simpa [addr] using loc237
  have val237 : s237.regs.get .rax = addr (0) := by rw [regs233,regs229,set227] <;> rfl
  have regs237 : s241.regs = s237.regs := by rw [eq237,i237Step H237.live];rfl
  have H241 : At e s241 241 s241.mem := by
    rw [eq237,i237Step H237.live]
    exact ⟨H237.live,by rw [Cpu.setRip_rip,H237.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H237.regs,H237.direction,H237.fp⟩
  have mem237 : s241.mem = s237.mem.writeSize .q (addr (dst a+8*14)) (addr (0)) := by
    rw [eq237,i237Step H237.live,loc237,val237] <;> rfl
  obtain ⟨img241,w237⟩ := write ha img237 (dst a+8*14) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 14) (by decide) h)
  rw [← mem237] at img241 w237
  have p15 := p14.next (switchEntry he) ok (by decide) w237
  obtain ⟨s245,eq241⟩ : ∃ t, t = step i241 s241 := ⟨_,rfl⟩
  have loc241 : s241.regs.get .rdi + addr (120) = addr (dst a+8*15) := by rw [regs237,regs233,regs229,keep227 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs241 : accessOf i241 s241 = [⟨true,addr (dst a+8*15),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i241,Ea.addr,Ea.offset] <;> simpa [addr] using loc241
  have val241 : s241.regs.get .rax = addr (0) := by rw [regs237,regs233,regs229,set227] <;> rfl
  have regs241 : s245.regs = s241.regs := by rw [eq241,i241Step H241.live];rfl
  have H245 : At e s245 245 s245.mem := by
    rw [eq241,i241Step H241.live]
    exact ⟨H241.live,by rw [Cpu.setRip_rip,H241.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H241.regs,H241.direction,H241.fp⟩
  have mem241 : s245.mem = s241.mem.writeSize .q (addr (dst a+8*15)) (addr (0)) := by
    rw [eq241,i241Step H241.live,loc241,val241] <;> rfl
  obtain ⟨img245,w241⟩ := write ha img241 (dst a+8*15) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 15) (by decide) h)
  rw [← mem241] at img245 w241
  have p16 := p15.next (switchEntry he) ok (by decide) w241
  obtain ⟨s252,eq245⟩ : ∃ t, t = step i245 s245 := ⟨_,rfl⟩
  have loc245 : s245.regs.get .rdi + addr (128) = addr (dst a+8*16) := by rw [regs241,regs237,regs233,regs229,keep227 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs245 : accessOf i245 s245 = [⟨true,addr (dst a+8*16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i245,Ea.addr,Ea.offset] <;> simpa [addr] using loc245
  have val245 : s245.regs.get .rax = addr (0) := by rw [regs241,regs237,regs233,regs229,set227] <;> rfl
  have regs245 : s252.regs = s245.regs := by rw [eq245,i245Step H245.live];rfl
  have H252 : At e s252 252 s252.mem := by
    rw [eq245,i245Step H245.live]
    exact ⟨H245.live,by rw [Cpu.setRip_rip,H245.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H245.regs,H245.direction,H245.fp⟩
  have mem245 : s252.mem = s245.mem.writeSize .q (addr (dst a+8*16)) (addr (0)) := by
    rw [eq245,i245Step H245.live,loc245,val245] <;> rfl
  obtain ⟨img252,w245⟩ := write ha img245 (dst a+8*16) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 16) (by decide) h)
  rw [← mem245] at img252 w245
  have p17 := p16.next (switchEntry he) ok (by decide) w245
  obtain ⟨s259,eq252⟩ : ∃ t, t = step i252 s252 := ⟨_,rfl⟩
  have loc252 : s252.regs.get .rdi + addr (136) = addr (dst a+8*17) := by rw [regs245,regs241,regs237,regs233,regs229,keep227 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs252 : accessOf i252 s252 = [⟨true,addr (dst a+8*17),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i252,Ea.addr,Ea.offset] <;> simpa [addr] using loc252
  have val252 : s252.regs.get .rax = addr (0) := by rw [regs245,regs241,regs237,regs233,regs229,set227] <;> rfl
  have regs252 : s259.regs = s252.regs := by rw [eq252,i252Step H252.live];rfl
  have H259 : At e s259 259 s259.mem := by
    rw [eq252,i252Step H252.live]
    exact ⟨H252.live,by rw [Cpu.setRip_rip,H252.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H252.regs,H252.direction,H252.fp⟩
  have mem252 : s259.mem = s252.mem.writeSize .q (addr (dst a+8*17)) (addr (0)) := by
    rw [eq252,i252Step H252.live,loc252,val252] <;> rfl
  obtain ⟨img259,w252⟩ := write ha img252 (dst a+8*17) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 17) (by decide) h)
  rw [← mem252] at img259 w252
  have p18 := p17.next (switchEntry he) ok (by decide) w252
  obtain ⟨s266,eq259⟩ : ∃ t, t = step i259 s259 := ⟨_,rfl⟩
  have loc259 : s259.regs.get .rdi + addr (144) = addr (dst a+8*18) := by rw [regs252,regs245,regs241,regs237,regs233,regs229,keep227 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs259 : accessOf i259 s259 = [⟨true,addr (dst a+8*18),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i259,Ea.addr,Ea.offset] <;> simpa [addr] using loc259
  have val259 : s259.regs.get .rax = addr (0) := by rw [regs252,regs245,regs241,regs237,regs233,regs229,set227] <;> rfl
  have regs259 : s266.regs = s259.regs := by rw [eq259,i259Step H259.live];rfl
  have H266 : At e s266 266 s266.mem := by
    rw [eq259,i259Step H259.live]
    exact ⟨H259.live,by rw [Cpu.setRip_rip,H259.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H259.regs,H259.direction,H259.fp⟩
  have mem259 : s266.mem = s259.mem.writeSize .q (addr (dst a+8*18)) (addr (0)) := by
    rw [eq259,i259Step H259.live,loc259,val259] <;> rfl
  obtain ⟨img266,w259⟩ := write ha img259 (dst a+8*18) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 18) (by decide) h)
  rw [← mem259] at img266 w259
  have p19 := p18.next (switchEntry he) ok (by decide) w259
  obtain ⟨s273,eq266⟩ : ∃ t, t = step i266 s266 := ⟨_,rfl⟩
  have loc266 : s266.regs.get .rdi + addr (152) = addr (dst a+8*19) := by rw [regs259,regs252,regs245,regs241,regs237,regs233,regs229,keep227 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs266 : accessOf i266 s266 = [⟨true,addr (dst a+8*19),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i266,Ea.addr,Ea.offset] <;> simpa [addr] using loc266
  have val266 : s266.regs.get .rax = addr (0) := by rw [regs259,regs252,regs245,regs241,regs237,regs233,regs229,set227] <;> rfl
  have regs266 : s273.regs = s266.regs := by rw [eq266,i266Step H266.live];rfl
  have H273 : At e s273 273 s273.mem := by
    rw [eq266,i266Step H266.live]
    exact ⟨H266.live,by rw [Cpu.setRip_rip,H266.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H266.regs,H266.direction,H266.fp⟩
  have mem266 : s273.mem = s266.mem.writeSize .q (addr (dst a+8*19)) (addr (0)) := by
    rw [eq266,i266Step H266.live,loc266,val266] <;> rfl
  obtain ⟨img273,w266⟩ := write ha img266 (dst a+8*19) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 19) (by decide) h)
  rw [← mem266] at img273 w266
  have p20 := p19.next (switchEntry he) ok (by decide) w266
  obtain ⟨s280,eq273⟩ : ∃ t, t = step i273 s273 := ⟨_,rfl⟩
  have loc273 : s273.regs.get .rdi + addr (160) = addr (dst a+8*20) := by rw [regs266,regs259,regs252,regs245,regs241,regs237,regs233,regs229,keep227 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs273 : accessOf i273 s273 = [⟨true,addr (dst a+8*20),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i273,Ea.addr,Ea.offset] <;> simpa [addr] using loc273
  have val273 : s273.regs.get .rax = addr (0) := by rw [regs266,regs259,regs252,regs245,regs241,regs237,regs233,regs229,set227] <;> rfl
  have regs273 : s280.regs = s273.regs := by rw [eq273,i273Step H273.live];rfl
  have H280 : At e s280 280 s280.mem := by
    rw [eq273,i273Step H273.live]
    exact ⟨H273.live,by rw [Cpu.setRip_rip,H273.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H273.regs,H273.direction,H273.fp⟩
  have mem273 : s280.mem = s273.mem.writeSize .q (addr (dst a+8*20)) (addr (0)) := by
    rw [eq273,i273Step H273.live,loc273,val273] <;> rfl
  obtain ⟨img280,w273⟩ := write ha img273 (dst a+8*20) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 20) (by decide) h)
  rw [← mem273] at img280 w273
  have p21 := p20.next (switchEntry he) ok (by decide) w273
  obtain ⟨s287,eq280⟩ : ∃ t, t = step i280 s280 := ⟨_,rfl⟩
  have loc280 : s280.regs.get .rdi + addr (168) = addr (dst a+8*21) := by rw [regs273,regs266,regs259,regs252,regs245,regs241,regs237,regs233,regs229,keep227 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs280 : accessOf i280 s280 = [⟨true,addr (dst a+8*21),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i280,Ea.addr,Ea.offset] <;> simpa [addr] using loc280
  have val280 : s280.regs.get .rax = addr (0) := by rw [regs273,regs266,regs259,regs252,regs245,regs241,regs237,regs233,regs229,set227] <;> rfl
  have regs280 : s287.regs = s280.regs := by rw [eq280,i280Step H280.live];rfl
  have H287 : At e s287 287 s287.mem := by
    rw [eq280,i280Step H280.live]
    exact ⟨H280.live,by rw [Cpu.setRip_rip,H280.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H280.regs,H280.direction,H280.fp⟩
  have mem280 : s287.mem = s280.mem.writeSize .q (addr (dst a+8*21)) (addr (0)) := by
    rw [eq280,i280Step H280.live,loc280,val280] <;> rfl
  obtain ⟨img287,w280⟩ := write ha img280 (dst a+8*21) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 21) (by decide) h)
  rw [← mem280] at img287 w280
  have p22 := p21.next (switchEntry he) ok (by decide) w280
  obtain ⟨s294,eq287⟩ : ∃ t, t = step i287 s287 := ⟨_,rfl⟩
  have loc287 : s287.regs.get .rdi + addr (176) = addr (dst a+8*22) := by rw [regs280,regs273,regs266,regs259,regs252,regs245,regs241,regs237,regs233,regs229,keep227 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs287 : accessOf i287 s287 = [⟨true,addr (dst a+8*22),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i287,Ea.addr,Ea.offset] <;> simpa [addr] using loc287
  have val287 : s287.regs.get .rax = addr (0) := by rw [regs280,regs273,regs266,regs259,regs252,regs245,regs241,regs237,regs233,regs229,set227] <;> rfl
  have regs287 : s294.regs = s287.regs := by rw [eq287,i287Step H287.live];rfl
  have H294 : At e s294 294 s294.mem := by
    rw [eq287,i287Step H287.live]
    exact ⟨H287.live,by rw [Cpu.setRip_rip,H287.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H287.regs,H287.direction,H287.fp⟩
  have mem287 : s294.mem = s287.mem.writeSize .q (addr (dst a+8*22)) (addr (0)) := by
    rw [eq287,i287Step H287.live,loc287,val287] <;> rfl
  obtain ⟨img294,w287⟩ := write ha img287 (dst a+8*22) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 22) (by decide) h)
  rw [← mem287] at img294 w287
  have p23 := p22.next (switchEntry he) ok (by decide) w287
  obtain ⟨s301,eq294⟩ : ∃ t, t = step i294 s294 := ⟨_,rfl⟩
  have loc294 : s294.regs.get .rdi + addr (184) = addr (dst a+8*23) := by rw [regs287,regs280,regs273,regs266,regs259,regs252,regs245,regs241,regs237,regs233,regs229,keep227 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs294 : accessOf i294 s294 = [⟨true,addr (dst a+8*23),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i294,Ea.addr,Ea.offset] <;> simpa [addr] using loc294
  have val294 : s294.regs.get .rax = addr (0) := by rw [regs287,regs280,regs273,regs266,regs259,regs252,regs245,regs241,regs237,regs233,regs229,set227] <;> rfl
  have regs294 : s301.regs = s294.regs := by rw [eq294,i294Step H294.live];rfl
  have H301 : At e s301 301 s301.mem := by
    rw [eq294,i294Step H294.live]
    exact ⟨H294.live,by rw [Cpu.setRip_rip,H294.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H294.regs,H294.direction,H294.fp⟩
  have mem294 : s301.mem = s294.mem.writeSize .q (addr (dst a+8*23)) (addr (0)) := by
    rw [eq294,i294Step H294.live,loc294,val294] <;> rfl
  obtain ⟨img301,w294⟩ := write ha img294 (dst a+8*23) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 23) (by decide) h)
  rw [← mem294] at img301 w294
  have p24 := p23.next (switchEntry he) ok (by decide) w294
  have post : Post m a (s301.regs.get .rax).toNat s301.mem.read := by
    rw [regs294,regs287,regs280,regs273,regs266,regs259,regs252,regs245,regs241,regs237,regs233,regs229,set227]
    exact complete he ok p24
  have rest := done he ha 301 (by cases shape a <;> rfl) (by cases shape a <;> decide) s301 H301 img301 post
  have run294 := prepend ha H294 img294 (op := i294) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq294 rfl rfl rfl obs294 rest
  have run287 := prepend ha H287 img287 (op := i287) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq287 rfl rfl rfl obs287 run294
  have run280 := prepend ha H280 img280 (op := i280) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq280 rfl rfl rfl obs280 run287
  have run273 := prepend ha H273 img273 (op := i273) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq273 rfl rfl rfl obs273 run280
  have run266 := prepend ha H266 img266 (op := i266) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq266 rfl rfl rfl obs266 run273
  have run259 := prepend ha H259 img259 (op := i259) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq259 rfl rfl rfl obs259 run266
  have run252 := prepend ha H252 img252 (op := i252) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq252 rfl rfl rfl obs252 run259
  have run245 := prepend ha H245 img245 (op := i245) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq245 rfl rfl rfl obs245 run252
  have run241 := prepend ha H241 img241 (op := i241) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq241 rfl rfl rfl obs241 run245
  have run237 := prepend ha H237 img237 (op := i237) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq237 rfl rfl rfl obs237 run241
  have run233 := prepend ha H233 img233 (op := i233) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq233 rfl rfl rfl obs233 run237
  have run229 := prepend ha H229 img229 (op := i229) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq229 rfl rfl rfl obs229 run233
  have run227 := prepend ha H227 img227 (op := zeroStatus) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq227 rfl rfl rfl (items := []) rfl run229
  exact run227

private theorem pay {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s215 : Cpu) (H215 : At e s215 215 s215.mem)
    (dest : s215.regs.get .rdi = addr (dst a))
    (excess : s215.regs.get .r9 = addr (a.balance-threshold))
    (ok : Good a) (img215 : bytesLoaded (imageBytes (shape a)) e.base s215.mem)
    (pref : Filled m a 10 s215.mem.read)
    : Runs e m a s215 (payLog e) (payData e a) := by
  have hb := he.bounds
  have hd := he.space ok
  obtain ⟨s219,eq215⟩ : ∃ t, t = step i215 s215 := ⟨_,rfl⟩
  have loc215 : s215.regs.get .rdi + addr (80) = addr (dst a+8*10) := by rw [dest,← BitVec.ofNat_add] <;> rfl
  have obs215 : accessOf i215 s215 = [⟨true,addr (dst a+8*10),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i215,Ea.addr,Ea.offset] <;> simpa [addr] using loc215
  have val215 : s215.regs.get .r9 = addr (a.balance-threshold) := by exact excess
  have regs215 : s219.regs = s215.regs := by rw [eq215,i215Step H215.live];rfl
  have H219 : At e s219 219 s219.mem := by
    rw [eq215,i215Step H215.live]
    exact ⟨H215.live,by rw [Cpu.setRip_rip,H215.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H215.regs,H215.direction,H215.fp⟩
  have mem215 : s219.mem = s215.mem.writeSize .q (addr (dst a+8*10)) (addr (a.balance-threshold)) := by
    rw [eq215,i215Step H215.live,loc215,val215] <;> rfl
  obtain ⟨img219,w215⟩ := write ha img215 (dst a+8*10) (a.balance-threshold) (by unfold Fits;omega)
    (by omega) (fun _ h => allowData ok (i := 10) (by decide) h)
  rw [← mem215] at img219 w215
  have p11 : Filled m a 11 s219.mem.read := by apply pref.next (switchEntry he) ok (by decide);rw [show word (switched m a) a 10 = a.balance-threshold by simp [word]];exact w215
  obtain ⟨s227,eq219⟩ : ∃ t, t = step i219 s219 := ⟨_,rfl⟩
  have loc219 : s219.regs.get .rdi + addr (88) = addr (dst a+8*11) := by rw [regs215,dest,← BitVec.ofNat_add] <;> rfl
  have obs219 : accessOf i219 s219 = [⟨true,addr (dst a+8*11),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i219,Ea.addr,Ea.offset] <;> simpa [addr] using loc219

  have regs219 : s227.regs = s219.regs := by rw [eq219,i219Step H219.live];rfl
  have H227 : At e s227 227 s227.mem := by
    rw [eq219,i219Step H219.live]
    exact ⟨H219.live,by rw [Cpu.setRip_rip,H219.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H219.regs,H219.direction,H219.fp⟩
  have mem219 : s227.mem = s219.mem.writeSize .q (addr (dst a+8*11)) (addr (192)) := by
    rw [eq219,i219Step H219.live,loc219] <;> rfl
  obtain ⟨img227,w219⟩ := write ha img219 (dst a+8*11) (192) (by unfold Fits;omega)
    (by decide) (fun _ h => allowData ok (i := 11) (by decide) h)
  rw [← mem219] at img227 w219
  have p12 : Filled m a 12 s227.mem.read := by apply p11.next (switchEntry he) ok (by decide);rw [show word (switched m a) a 11 = 192 by simp [word]];exact w219
  have rest := pad he ha _ H227 (by rw [regs219,regs215,dest]) ok img227 p12
  have run219 := prepend ha H219 img219 (op := i219) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq219 rfl rfl rfl obs219 rest
  have run215 := prepend ha H215 img215 (op := i215) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq215 rfl rfl rfl obs215 run219
  exact run215

private theorem copy {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s137 : Cpu) (H137 : At e s137 137 s137.mem)
    (source : s137.regs.get .rsi = addr (src a))
    (dest : s137.regs.get .rdi = addr (dst a))
    (excess : s137.regs.get .r9 = addr (a.balance-threshold))
    (ok : Good a) (img137 : bytesLoaded (imageBytes (shape a)) e.base s137.mem)
    (pref : Filled m a 0 s137.mem.read)
    : Runs e m a s137 (copyLog e) (copyData e a) := by
  have hb := he.bounds
  have hd := he.space ok
  obtain ⟨s140,eq137⟩ : ∃ t, t = step i137 s137 := ⟨_,rfl⟩
  obtain ⟨H140,set137,keep137⟩ := i137Write H137 eq137
  have img140 : bytesLoaded (imageBytes (shape a)) e.base s140.mem := by rw [H140.memory];exact img137
  have loc137 : s137.regs.get .rsi + addr 0 = addr (src a+8*0) := by
    rw [source,← BitVec.ofNat_add] <;> rfl
  have obs137 : accessOf i137 s137 = [⟨false,addr (src a+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i137,Ea.addr,Ea.offset] <;> simpa [addr] using loc137
  obtain ⟨s143,eq140⟩ : ∃ t, t = step i140 s140 := ⟨_,rfl⟩
  have loc140 : s140.regs.get .rdi + addr (0) = addr (dst a+8*0) := by rw [keep137 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs140 : accessOf i140 s140 = [⟨true,addr (dst a+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i140,Ea.addr,Ea.offset] <;> simpa [addr] using loc140
  have val140 : s140.regs.get .rax = addr (u64At s137.mem.read (src a+8*0)) := by rw [set137,loc137,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs140 : s143.regs = s140.regs := by rw [eq140,i140Step H140.live];rfl
  have H143 : At e s143 143 s143.mem := by
    rw [eq140,i140Step H140.live]
    exact ⟨H140.live,by rw [Cpu.setRip_rip,H140.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H140.regs,H140.direction,H140.fp⟩
  have mem140 : s143.mem = s140.mem.writeSize .q (addr (dst a+8*0)) (addr (u64At s137.mem.read (src a+8*0))) := by
    rw [eq140,i140Step H140.live,loc140,val140] <;> rfl
  obtain ⟨img143,w140⟩ := write ha img140 (dst a+8*0) (u64At s137.mem.read (src a+8*0)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => allowData ok (i := 0) (by decide) h)
  rw [← mem140] at img143 w140
  rw [H140.memory] at w140
  have p1 := pref.copy (switchEntry he) ok (by decide) w140
  obtain ⟨s147,eq143⟩ : ∃ t, t = step i143 s143 := ⟨_,rfl⟩
  obtain ⟨H147,set143,keep143⟩ := i143Write H143 eq143
  have img147 : bytesLoaded (imageBytes (shape a)) e.base s147.mem := by rw [H147.memory];exact img143
  have loc143 : s143.regs.get .rsi + addr 8 = addr (src a+8*1) := by
    rw [regs140,keep137 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs143 : accessOf i143 s143 = [⟨false,addr (src a+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i143,Ea.addr,Ea.offset] <;> simpa [addr] using loc143
  obtain ⟨s151,eq147⟩ : ∃ t, t = step i147 s147 := ⟨_,rfl⟩
  have loc147 : s147.regs.get .rdi + addr (8) = addr (dst a+8*1) := by rw [keep143 .rdi (by decide),regs140,keep137 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs147 : accessOf i147 s147 = [⟨true,addr (dst a+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i147,Ea.addr,Ea.offset] <;> simpa [addr] using loc147
  have val147 : s147.regs.get .rax = addr (u64At s143.mem.read (src a+8*1)) := by rw [set143,loc143,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs147 : s151.regs = s147.regs := by rw [eq147,i147Step H147.live];rfl
  have H151 : At e s151 151 s151.mem := by
    rw [eq147,i147Step H147.live]
    exact ⟨H147.live,by rw [Cpu.setRip_rip,H147.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H147.regs,H147.direction,H147.fp⟩
  have mem147 : s151.mem = s147.mem.writeSize .q (addr (dst a+8*1)) (addr (u64At s143.mem.read (src a+8*1))) := by
    rw [eq147,i147Step H147.live,loc147,val147] <;> rfl
  obtain ⟨img151,w147⟩ := write ha img147 (dst a+8*1) (u64At s143.mem.read (src a+8*1)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => allowData ok (i := 1) (by decide) h)
  rw [← mem147] at img151 w147
  rw [H147.memory] at w147
  have p2 := p1.copy (switchEntry he) ok (by decide) w147
  obtain ⟨s155,eq151⟩ : ∃ t, t = step i151 s151 := ⟨_,rfl⟩
  obtain ⟨H155,set151,keep151⟩ := i151Write H151 eq151
  have img155 : bytesLoaded (imageBytes (shape a)) e.base s155.mem := by rw [H155.memory];exact img151
  have loc151 : s151.regs.get .rsi + addr 16 = addr (src a+8*2) := by
    rw [regs147,keep143 .rsi (by decide),regs140,keep137 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs151 : accessOf i151 s151 = [⟨false,addr (src a+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i151,Ea.addr,Ea.offset] <;> simpa [addr] using loc151
  obtain ⟨s159,eq155⟩ : ∃ t, t = step i155 s155 := ⟨_,rfl⟩
  have loc155 : s155.regs.get .rdi + addr (16) = addr (dst a+8*2) := by rw [keep151 .rdi (by decide),regs147,keep143 .rdi (by decide),regs140,keep137 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs155 : accessOf i155 s155 = [⟨true,addr (dst a+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i155,Ea.addr,Ea.offset] <;> simpa [addr] using loc155
  have val155 : s155.regs.get .rax = addr (u64At s151.mem.read (src a+8*2)) := by rw [set151,loc151,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs155 : s159.regs = s155.regs := by rw [eq155,i155Step H155.live];rfl
  have H159 : At e s159 159 s159.mem := by
    rw [eq155,i155Step H155.live]
    exact ⟨H155.live,by rw [Cpu.setRip_rip,H155.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H155.regs,H155.direction,H155.fp⟩
  have mem155 : s159.mem = s155.mem.writeSize .q (addr (dst a+8*2)) (addr (u64At s151.mem.read (src a+8*2))) := by
    rw [eq155,i155Step H155.live,loc155,val155] <;> rfl
  obtain ⟨img159,w155⟩ := write ha img155 (dst a+8*2) (u64At s151.mem.read (src a+8*2)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => allowData ok (i := 2) (by decide) h)
  rw [← mem155] at img159 w155
  rw [H155.memory] at w155
  have p3 := p2.copy (switchEntry he) ok (by decide) w155
  obtain ⟨s163,eq159⟩ : ∃ t, t = step i159 s159 := ⟨_,rfl⟩
  obtain ⟨H163,set159,keep159⟩ := i159Write H159 eq159
  have img163 : bytesLoaded (imageBytes (shape a)) e.base s163.mem := by rw [H163.memory];exact img159
  have loc159 : s159.regs.get .rsi + addr 24 = addr (src a+8*3) := by
    rw [regs155,keep151 .rsi (by decide),regs147,keep143 .rsi (by decide),regs140,keep137 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs159 : accessOf i159 s159 = [⟨false,addr (src a+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i159,Ea.addr,Ea.offset] <;> simpa [addr] using loc159
  obtain ⟨s167,eq163⟩ : ∃ t, t = step i163 s163 := ⟨_,rfl⟩
  have loc163 : s163.regs.get .rdi + addr (24) = addr (dst a+8*3) := by rw [keep159 .rdi (by decide),regs155,keep151 .rdi (by decide),regs147,keep143 .rdi (by decide),regs140,keep137 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs163 : accessOf i163 s163 = [⟨true,addr (dst a+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i163,Ea.addr,Ea.offset] <;> simpa [addr] using loc163
  have val163 : s163.regs.get .rax = addr (u64At s159.mem.read (src a+8*3)) := by rw [set159,loc159,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs163 : s167.regs = s163.regs := by rw [eq163,i163Step H163.live];rfl
  have H167 : At e s167 167 s167.mem := by
    rw [eq163,i163Step H163.live]
    exact ⟨H163.live,by rw [Cpu.setRip_rip,H163.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H163.regs,H163.direction,H163.fp⟩
  have mem163 : s167.mem = s163.mem.writeSize .q (addr (dst a+8*3)) (addr (u64At s159.mem.read (src a+8*3))) := by
    rw [eq163,i163Step H163.live,loc163,val163] <;> rfl
  obtain ⟨img167,w163⟩ := write ha img163 (dst a+8*3) (u64At s159.mem.read (src a+8*3)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => allowData ok (i := 3) (by decide) h)
  rw [← mem163] at img167 w163
  rw [H163.memory] at w163
  have p4 := p3.copy (switchEntry he) ok (by decide) w163
  obtain ⟨s171,eq167⟩ : ∃ t, t = step i167 s167 := ⟨_,rfl⟩
  obtain ⟨H171,set167,keep167⟩ := i167Write H167 eq167
  have img171 : bytesLoaded (imageBytes (shape a)) e.base s171.mem := by rw [H171.memory];exact img167
  have loc167 : s167.regs.get .rsi + addr 32 = addr (src a+8*4) := by
    rw [regs163,keep159 .rsi (by decide),regs155,keep151 .rsi (by decide),regs147,keep143 .rsi (by decide),regs140,keep137 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs167 : accessOf i167 s167 = [⟨false,addr (src a+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i167,Ea.addr,Ea.offset] <;> simpa [addr] using loc167
  obtain ⟨s175,eq171⟩ : ∃ t, t = step i171 s171 := ⟨_,rfl⟩
  have loc171 : s171.regs.get .rdi + addr (32) = addr (dst a+8*4) := by rw [keep167 .rdi (by decide),regs163,keep159 .rdi (by decide),regs155,keep151 .rdi (by decide),regs147,keep143 .rdi (by decide),regs140,keep137 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs171 : accessOf i171 s171 = [⟨true,addr (dst a+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i171,Ea.addr,Ea.offset] <;> simpa [addr] using loc171
  have val171 : s171.regs.get .rax = addr (u64At s167.mem.read (src a+8*4)) := by rw [set167,loc167,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs171 : s175.regs = s171.regs := by rw [eq171,i171Step H171.live];rfl
  have H175 : At e s175 175 s175.mem := by
    rw [eq171,i171Step H171.live]
    exact ⟨H171.live,by rw [Cpu.setRip_rip,H171.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H171.regs,H171.direction,H171.fp⟩
  have mem171 : s175.mem = s171.mem.writeSize .q (addr (dst a+8*4)) (addr (u64At s167.mem.read (src a+8*4))) := by
    rw [eq171,i171Step H171.live,loc171,val171] <;> rfl
  obtain ⟨img175,w171⟩ := write ha img171 (dst a+8*4) (u64At s167.mem.read (src a+8*4)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => allowData ok (i := 4) (by decide) h)
  rw [← mem171] at img175 w171
  rw [H171.memory] at w171
  have p5 := p4.copy (switchEntry he) ok (by decide) w171
  obtain ⟨s179,eq175⟩ : ∃ t, t = step i175 s175 := ⟨_,rfl⟩
  obtain ⟨H179,set175,keep175⟩ := i175Write H175 eq175
  have img179 : bytesLoaded (imageBytes (shape a)) e.base s179.mem := by rw [H179.memory];exact img175
  have loc175 : s175.regs.get .rsi + addr 40 = addr (src a+8*5) := by
    rw [regs171,keep167 .rsi (by decide),regs163,keep159 .rsi (by decide),regs155,keep151 .rsi (by decide),regs147,keep143 .rsi (by decide),regs140,keep137 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs175 : accessOf i175 s175 = [⟨false,addr (src a+8*5),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i175,Ea.addr,Ea.offset] <;> simpa [addr] using loc175
  obtain ⟨s183,eq179⟩ : ∃ t, t = step i179 s179 := ⟨_,rfl⟩
  have loc179 : s179.regs.get .rdi + addr (40) = addr (dst a+8*5) := by rw [keep175 .rdi (by decide),regs171,keep167 .rdi (by decide),regs163,keep159 .rdi (by decide),regs155,keep151 .rdi (by decide),regs147,keep143 .rdi (by decide),regs140,keep137 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs179 : accessOf i179 s179 = [⟨true,addr (dst a+8*5),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i179,Ea.addr,Ea.offset] <;> simpa [addr] using loc179
  have val179 : s179.regs.get .rax = addr (u64At s175.mem.read (src a+8*5)) := by rw [set175,loc175,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs179 : s183.regs = s179.regs := by rw [eq179,i179Step H179.live];rfl
  have H183 : At e s183 183 s183.mem := by
    rw [eq179,i179Step H179.live]
    exact ⟨H179.live,by rw [Cpu.setRip_rip,H179.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H179.regs,H179.direction,H179.fp⟩
  have mem179 : s183.mem = s179.mem.writeSize .q (addr (dst a+8*5)) (addr (u64At s175.mem.read (src a+8*5))) := by
    rw [eq179,i179Step H179.live,loc179,val179] <;> rfl
  obtain ⟨img183,w179⟩ := write ha img179 (dst a+8*5) (u64At s175.mem.read (src a+8*5)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => allowData ok (i := 5) (by decide) h)
  rw [← mem179] at img183 w179
  rw [H179.memory] at w179
  have p6 := p5.copy (switchEntry he) ok (by decide) w179
  obtain ⟨s187,eq183⟩ : ∃ t, t = step i183 s183 := ⟨_,rfl⟩
  obtain ⟨H187,set183,keep183⟩ := i183Write H183 eq183
  have img187 : bytesLoaded (imageBytes (shape a)) e.base s187.mem := by rw [H187.memory];exact img183
  have loc183 : s183.regs.get .rsi + addr 48 = addr (src a+8*6) := by
    rw [regs179,keep175 .rsi (by decide),regs171,keep167 .rsi (by decide),regs163,keep159 .rsi (by decide),regs155,keep151 .rsi (by decide),regs147,keep143 .rsi (by decide),regs140,keep137 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs183 : accessOf i183 s183 = [⟨false,addr (src a+8*6),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i183,Ea.addr,Ea.offset] <;> simpa [addr] using loc183
  obtain ⟨s191,eq187⟩ : ∃ t, t = step i187 s187 := ⟨_,rfl⟩
  have loc187 : s187.regs.get .rdi + addr (48) = addr (dst a+8*6) := by rw [keep183 .rdi (by decide),regs179,keep175 .rdi (by decide),regs171,keep167 .rdi (by decide),regs163,keep159 .rdi (by decide),regs155,keep151 .rdi (by decide),regs147,keep143 .rdi (by decide),regs140,keep137 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs187 : accessOf i187 s187 = [⟨true,addr (dst a+8*6),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i187,Ea.addr,Ea.offset] <;> simpa [addr] using loc187
  have val187 : s187.regs.get .rax = addr (u64At s183.mem.read (src a+8*6)) := by rw [set183,loc183,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs187 : s191.regs = s187.regs := by rw [eq187,i187Step H187.live];rfl
  have H191 : At e s191 191 s191.mem := by
    rw [eq187,i187Step H187.live]
    exact ⟨H187.live,by rw [Cpu.setRip_rip,H187.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H187.regs,H187.direction,H187.fp⟩
  have mem187 : s191.mem = s187.mem.writeSize .q (addr (dst a+8*6)) (addr (u64At s183.mem.read (src a+8*6))) := by
    rw [eq187,i187Step H187.live,loc187,val187] <;> rfl
  obtain ⟨img191,w187⟩ := write ha img187 (dst a+8*6) (u64At s183.mem.read (src a+8*6)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => allowData ok (i := 6) (by decide) h)
  rw [← mem187] at img191 w187
  rw [H187.memory] at w187
  have p7 := p6.copy (switchEntry he) ok (by decide) w187
  obtain ⟨s195,eq191⟩ : ∃ t, t = step i191 s191 := ⟨_,rfl⟩
  obtain ⟨H195,set191,keep191⟩ := i191Write H191 eq191
  have img195 : bytesLoaded (imageBytes (shape a)) e.base s195.mem := by rw [H195.memory];exact img191
  have loc191 : s191.regs.get .rsi + addr 56 = addr (src a+8*7) := by
    rw [regs187,keep183 .rsi (by decide),regs179,keep175 .rsi (by decide),regs171,keep167 .rsi (by decide),regs163,keep159 .rsi (by decide),regs155,keep151 .rsi (by decide),regs147,keep143 .rsi (by decide),regs140,keep137 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs191 : accessOf i191 s191 = [⟨false,addr (src a+8*7),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i191,Ea.addr,Ea.offset] <;> simpa [addr] using loc191
  obtain ⟨s199,eq195⟩ : ∃ t, t = step i195 s195 := ⟨_,rfl⟩
  have loc195 : s195.regs.get .rdi + addr (56) = addr (dst a+8*7) := by rw [keep191 .rdi (by decide),regs187,keep183 .rdi (by decide),regs179,keep175 .rdi (by decide),regs171,keep167 .rdi (by decide),regs163,keep159 .rdi (by decide),regs155,keep151 .rdi (by decide),regs147,keep143 .rdi (by decide),regs140,keep137 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs195 : accessOf i195 s195 = [⟨true,addr (dst a+8*7),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i195,Ea.addr,Ea.offset] <;> simpa [addr] using loc195
  have val195 : s195.regs.get .rax = addr (u64At s191.mem.read (src a+8*7)) := by rw [set191,loc191,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs195 : s199.regs = s195.regs := by rw [eq195,i195Step H195.live];rfl
  have H199 : At e s199 199 s199.mem := by
    rw [eq195,i195Step H195.live]
    exact ⟨H195.live,by rw [Cpu.setRip_rip,H195.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H195.regs,H195.direction,H195.fp⟩
  have mem195 : s199.mem = s195.mem.writeSize .q (addr (dst a+8*7)) (addr (u64At s191.mem.read (src a+8*7))) := by
    rw [eq195,i195Step H195.live,loc195,val195] <;> rfl
  obtain ⟨img199,w195⟩ := write ha img195 (dst a+8*7) (u64At s191.mem.read (src a+8*7)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => allowData ok (i := 7) (by decide) h)
  rw [← mem195] at img199 w195
  rw [H195.memory] at w195
  have p8 := p7.copy (switchEntry he) ok (by decide) w195
  obtain ⟨s203,eq199⟩ : ∃ t, t = step i199 s199 := ⟨_,rfl⟩
  obtain ⟨H203,set199,keep199⟩ := i199Write H199 eq199
  have img203 : bytesLoaded (imageBytes (shape a)) e.base s203.mem := by rw [H203.memory];exact img199
  have loc199 : s199.regs.get .rsi + addr 64 = addr (src a+8*8) := by
    rw [regs195,keep191 .rsi (by decide),regs187,keep183 .rsi (by decide),regs179,keep175 .rsi (by decide),regs171,keep167 .rsi (by decide),regs163,keep159 .rsi (by decide),regs155,keep151 .rsi (by decide),regs147,keep143 .rsi (by decide),regs140,keep137 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs199 : accessOf i199 s199 = [⟨false,addr (src a+8*8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i199,Ea.addr,Ea.offset] <;> simpa [addr] using loc199
  obtain ⟨s207,eq203⟩ : ∃ t, t = step i203 s203 := ⟨_,rfl⟩
  have loc203 : s203.regs.get .rdi + addr (64) = addr (dst a+8*8) := by rw [keep199 .rdi (by decide),regs195,keep191 .rdi (by decide),regs187,keep183 .rdi (by decide),regs179,keep175 .rdi (by decide),regs171,keep167 .rdi (by decide),regs163,keep159 .rdi (by decide),regs155,keep151 .rdi (by decide),regs147,keep143 .rdi (by decide),regs140,keep137 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs203 : accessOf i203 s203 = [⟨true,addr (dst a+8*8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i203,Ea.addr,Ea.offset] <;> simpa [addr] using loc203
  have val203 : s203.regs.get .rax = addr (u64At s199.mem.read (src a+8*8)) := by rw [set199,loc199,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs203 : s207.regs = s203.regs := by rw [eq203,i203Step H203.live];rfl
  have H207 : At e s207 207 s207.mem := by
    rw [eq203,i203Step H203.live]
    exact ⟨H203.live,by rw [Cpu.setRip_rip,H203.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H203.regs,H203.direction,H203.fp⟩
  have mem203 : s207.mem = s203.mem.writeSize .q (addr (dst a+8*8)) (addr (u64At s199.mem.read (src a+8*8))) := by
    rw [eq203,i203Step H203.live,loc203,val203] <;> rfl
  obtain ⟨img207,w203⟩ := write ha img203 (dst a+8*8) (u64At s199.mem.read (src a+8*8)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => allowData ok (i := 8) (by decide) h)
  rw [← mem203] at img207 w203
  rw [H203.memory] at w203
  have p9 := p8.copy (switchEntry he) ok (by decide) w203
  obtain ⟨s211,eq207⟩ : ∃ t, t = step i207 s207 := ⟨_,rfl⟩
  obtain ⟨H211,set207,keep207⟩ := i207Write H207 eq207
  have img211 : bytesLoaded (imageBytes (shape a)) e.base s211.mem := by rw [H211.memory];exact img207
  have loc207 : s207.regs.get .rsi + addr 72 = addr (src a+8*9) := by
    rw [regs203,keep199 .rsi (by decide),regs195,keep191 .rsi (by decide),regs187,keep183 .rsi (by decide),regs179,keep175 .rsi (by decide),regs171,keep167 .rsi (by decide),regs163,keep159 .rsi (by decide),regs155,keep151 .rsi (by decide),regs147,keep143 .rsi (by decide),regs140,keep137 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs207 : accessOf i207 s207 = [⟨false,addr (src a+8*9),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i207,Ea.addr,Ea.offset] <;> simpa [addr] using loc207
  obtain ⟨s215,eq211⟩ : ∃ t, t = step i211 s211 := ⟨_,rfl⟩
  have loc211 : s211.regs.get .rdi + addr (72) = addr (dst a+8*9) := by rw [keep207 .rdi (by decide),regs203,keep199 .rdi (by decide),regs195,keep191 .rdi (by decide),regs187,keep183 .rdi (by decide),regs179,keep175 .rdi (by decide),regs171,keep167 .rdi (by decide),regs163,keep159 .rdi (by decide),regs155,keep151 .rdi (by decide),regs147,keep143 .rdi (by decide),regs140,keep137 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs211 : accessOf i211 s211 = [⟨true,addr (dst a+8*9),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i211,Ea.addr,Ea.offset] <;> simpa [addr] using loc211
  have val211 : s211.regs.get .rax = addr (u64At s207.mem.read (src a+8*9)) := by rw [set207,loc207,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs211 : s215.regs = s211.regs := by rw [eq211,i211Step H211.live];rfl
  have H215 : At e s215 215 s215.mem := by
    rw [eq211,i211Step H211.live]
    exact ⟨H211.live,by rw [Cpu.setRip_rip,H211.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H211.regs,H211.direction,H211.fp⟩
  have mem211 : s215.mem = s211.mem.writeSize .q (addr (dst a+8*9)) (addr (u64At s207.mem.read (src a+8*9))) := by
    rw [eq211,i211Step H211.live,loc211,val211] <;> rfl
  obtain ⟨img215,w211⟩ := write ha img211 (dst a+8*9) (u64At s207.mem.read (src a+8*9)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => allowData ok (i := 9) (by decide) h)
  rw [← mem211] at img215 w211
  rw [H211.memory] at w211
  have p10 := p9.copy (switchEntry he) ok (by decide) w211
  have tail : Runs e m a s215 (payLog e) (payData e a) := by
    apply pay he ha _ H215 _ _ ok img215 p10
    · rw [regs211,keep207 .rdi (by decide),regs203,keep199 .rdi (by decide),regs195,keep191 .rdi (by decide),regs187,keep183 .rdi (by decide),regs179,keep175 .rdi (by decide),regs171,keep167 .rdi (by decide),regs163,keep159 .rdi (by decide),regs155,keep151 .rdi (by decide),regs147,keep143 .rdi (by decide),regs140,keep137 .rdi (by decide),dest]
    · rw [regs211,keep207 .r9 (by decide),regs203,keep199 .r9 (by decide),regs195,keep191 .r9 (by decide),regs187,keep183 .r9 (by decide),regs179,keep175 .r9 (by decide),regs171,keep167 .r9 (by decide),regs163,keep159 .r9 (by decide),regs155,keep151 .r9 (by decide),regs147,keep143 .r9 (by decide),regs140,keep137 .r9 (by decide),excess]
  have rest := tail
  have run211 := prepend ha H211 img211 (op := i211) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq211 rfl rfl rfl obs211 rest
  have run207 := prepend ha H207 img207 (op := i207) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq207 rfl rfl rfl obs207 run211
  have run203 := prepend ha H203 img203 (op := i203) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq203 rfl rfl rfl obs203 run207
  have run199 := prepend ha H199 img199 (op := i199) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq199 rfl rfl rfl obs199 run203
  have run195 := prepend ha H195 img195 (op := i195) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq195 rfl rfl rfl obs195 run199
  have run191 := prepend ha H191 img191 (op := i191) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq191 rfl rfl rfl obs191 run195
  have run187 := prepend ha H187 img187 (op := i187) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq187 rfl rfl rfl obs187 run191
  have run183 := prepend ha H183 img183 (op := i183) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq183 rfl rfl rfl obs183 run187
  have run179 := prepend ha H179 img179 (op := i179) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq179 rfl rfl rfl obs179 run183
  have run175 := prepend ha H175 img175 (op := i175) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq175 rfl rfl rfl obs175 run179
  have run171 := prepend ha H171 img171 (op := i171) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq171 rfl rfl rfl obs171 run175
  have run167 := prepend ha H167 img167 (op := i167) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq167 rfl rfl rfl obs167 run171
  have run163 := prepend ha H163 img163 (op := i163) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq163 rfl rfl rfl obs163 run167
  have run159 := prepend ha H159 img159 (op := i159) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq159 rfl rfl rfl obs159 run163
  have run155 := prepend ha H155 img155 (op := i155) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq155 rfl rfl rfl obs155 run159
  have run151 := prepend ha H151 img151 (op := i151) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq151 rfl rfl rfl obs151 run155
  have run147 := prepend ha H147 img147 (op := i147) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq147 rfl rfl rfl obs147 run151
  have run143 := prepend ha H143 img143 (op := i143) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq143 rfl rfl rfl obs143 run147
  have run140 := prepend ha H140 img140 (op := i140) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq140 rfl rfl rfl obs140 run143
  have run137 := prepend ha H137 img137 (op := i137) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq137 rfl rfl rfl obs137 run140
  exact run137

private theorem commit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s117 : Cpu) (H117 : At e s117 117 s117.mem)
    (state : s117.regs.get .rdi = addr (a.state))
    (source : s117.regs.get .rsi = addr (src a))
    (bal : s117.regs.get .r9 = addr (a.balance))
    (th : s117.regs.get .r11 = addr (threshold))
    (off : s117.regs.get .rax = addr (offset a))
    (ptr : s117.regs.get .r8 = addr (cell a))
    (cnt : s117.regs.get .rcx = addr (a.count))
    (ok : Good a) (img117 : bytesLoaded (imageBytes (shape a)) e.base s117.mem) (mem : s117.mem.read = switched m a)
    : Runs e m a s117 (commitLog e a) (commitData e a) := by
  have hb := he.bounds
  obtain ⟨s121,eq117⟩ : ∃ t, t = step i117 s117 := ⟨_,rfl⟩
  obtain ⟨H121,set117,keep117⟩ := i117Write H117 eq117
  have img121 : bytesLoaded (imageBytes (shape a)) e.base s121.mem := by rw [H121.memory];exact img117
  obtain ⟨s128,eq121⟩ : ∃ t, t = step (i121 (shape a)) s121 := ⟨_,rfl⟩
  have loc121 : s121.regs.get .rdi + addr (head (shape a)+8) = addr (base a+8) := by rw [keep117 _ (by decide),state,← BitVec.ofNat_add];unfold base;rw [Nat.add_assoc]
  have obs121 : accessOf (i121 (shape a)) s121 = [⟨true,addr (base a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i121,Ea.addr,Ea.offset] <;> simpa [addr] using loc121
  have val121 : s121.regs.get .rcx = addr (a.count+1) := by rw [set117,cnt];unfold addr;rw [BitVec.ofNat_add] <;> rfl
  have regs121 : s128.regs = s121.regs := by rw [eq121,i121Step _ H121.live];rfl
  have H128 : At e s128 128 s128.mem := by
    rw [eq121,i121Step _ H121.live]
    exact ⟨H121.live,by rw [Cpu.setRip_rip,H121.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H121.regs,H121.direction,H121.fp⟩
  have mem121 : s128.mem = s121.mem.writeSize .q (addr (base a+8)) (addr (a.count+1)) := by
    rw [eq121,i121Step _ H121.live,loc121,val121] <;> rfl
  obtain ⟨img128,w121⟩ := write ha img121 (base a+8) (a.count+1) (by unfold Fits;omega)
    (by omega) (fun _ h => allowCount ok h)
  rw [← mem121] at img128 w121
  obtain ⟨s131,eq128⟩ : ∃ t, t = step i128 s128 := ⟨_,rfl⟩
  have loc128 : s128.regs.get .r8 + addr (0) = addr (cell a) := by rw [regs121,keep117 _ (by decide),ptr,← BitVec.ofNat_add];rfl
  have obs128 : accessOf i128 s128 = [⟨true,addr (cell a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i128,Ea.addr,Ea.offset] <;> simpa [addr] using loc128
  have val128 : s128.regs.get .r11 = addr (threshold) := by rw [regs121,keep117 _ (by decide),th]
  have regs128 : s131.regs = s128.regs := by rw [eq128,i128Step H128.live];rfl
  have H131 : At e s131 131 s131.mem := by
    rw [eq128,i128Step H128.live]
    exact ⟨H128.live,by rw [Cpu.setRip_rip,H128.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H128.regs,H128.direction,H128.fp⟩
  have mem128 : s131.mem = s128.mem.writeSize .q (addr (cell a)) (addr (threshold)) := by
    rw [eq128,i128Step H128.live,loc128,val128] <;> rfl
  obtain ⟨img131,w128⟩ := write ha img128 (cell a) (threshold) (by unfold Fits;omega)
    (by decide) (fun _ h => allowBalance ok h)
  rw [← mem128] at img131 w128
  rw [H121.memory,mem] at w121
  have pref := start he ok w121 w128
  obtain ⟨s134,eq131⟩ : ∃ t, t = step i131 s131 := ⟨_,rfl⟩
  obtain ⟨H134,set131,keep131⟩ := i131Write H131 eq131
  have img134 : bytesLoaded (imageBytes (shape a)) e.base s134.mem := by rw [H134.memory];exact img131
  obtain ⟨s137,eq134⟩ : ∃ t, t = step i134 s134 := ⟨_,rfl⟩
  obtain ⟨H137,set134,keep134⟩ := i134Write H134 eq134
  have tail : Runs e m a s137 (copyLog e) (copyData e a) := by
    refine copy he ha _ (by rw [H137.memory];exact H137) ?_ ?_ ?_ ok ?_ ?_
    · rw [keep134 .rsi (by decide),keep131 .rsi (by decide),regs128,regs121,keep117 .rsi (by decide),source]
    · rw [set134,keep131 .rdi (by decide),regs128,regs121,keep117 .rdi (by decide),state,keep131 .rax (by decide),regs128,regs121,keep117 .rax (by decide),off,← BitVec.ofNat_add];rfl
    · have hz : a.balance - threshold + threshold = a.balance := Nat.sub_add_cancel (Nat.le_of_lt ok.excess)
      rw [keep134 _ (by decide),set131,regs128,regs121,keep117 .r9 (by decide),bal,keep117 .r11 (by decide),th]
      rw [← hz];unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel, Nat.add_sub_cancel]
    · rw [H137.memory];exact img131
    · rw [H137.memory];exact pref
  have rest := tail
  have run134 := prepend ha H134 img134 (op := i134) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq134 rfl rfl rfl (items := []) rfl rest
  have run131 := prepend ha H131 img131 (op := i131) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq131 rfl rfl rfl (items := []) rfl run134
  have run128 := prepend ha H128 img128 (op := i128) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq128 rfl rfl rfl obs128 run131
  have run121 := prepend ha H121 img121 (op := (i121 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq121 rfl rfl rfl obs121 run128
  have run117 := prepend ha H117 img117 (op := i117) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq117 rfl rfl rfl (items := []) rfl run121
  exact run117

private theorem skipLow {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s114 : Cpu) (H114 : At e s114 114 s114.mem)
    (hs : space a) (no : ¬threshold < a.balance) (img114 : bytesLoaded (imageBytes (shape a)) e.base s114.mem) (mem : s114.mem.read = switched m a)
    : Runs e m a s114 (doneLog e) (returnData e) := by
  obtain ⟨s116,eq114⟩ : ∃ t, t = step zeroStatus s114 := ⟨_,rfl⟩
  obtain ⟨H116,set114,keep114⟩ := i114Write H114 eq114
  have post : Post m a (s116.regs.get .rax).toNat s114.mem.read := by
    rw [set114,mem];exact noExcess he hs no
  have rest := done he ha 116 (by cases shape a <;> rfl) (by cases shape a <;> decide) s116 H116 img114 post
  have run114 := prepend ha H114 img114 (op := zeroStatus) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq114 rfl rfl rfl (items := []) rfl rest
  exact run114

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s82 : Cpu) (H82 : At e s82 82 e.cpu.mem)
    (no : ¬space a)
    : Runs e m a s82 (missLog e) (returnData e) := by
  obtain ⟨s87,eq82⟩ : ∃ t, t = step i82 s82 := ⟨_,rfl⟩
  obtain ⟨H87,set82,keep82⟩ := i82Write H82 eq82
  have post : Post m a (s87.regs.get .rax).toNat e.cpu.mem.read := by
    rw [set82,show e.cpu.mem.read = m from funext ha.2.memory];exact postError no
  have rest := done he ha 87 (by cases shape a <;> rfl) (by cases shape a <;> decide) s87 H87 (by rw [← ha.1.loaded];exact ha.2.loaded) post
  have run82 := prepend ha H82 (loaded ha H82) (op := i82) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq82 rfl rfl rfl (items := []) rfl rest
  exact run82
private theorem write_b_read_same (mem : Mem) (a : Val) (v : BitVec 8) :
    (mem.writeSize .b a (v.zeroExtend 64)).read a = v := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read_write_same]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem write_b_read_ne (mem : Mem) (a p v : Val) (hne : p ≠ a) :
    (mem.writeSize .b a v).read p = mem.read p := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes]
  exact Mem.read_write_ne mem a p (v.setWidth 8) hne

private theorem bytesLoaded_write_b {bytes : ByteArray} {base : Val} {mem : Mem}
    (hload : bytesLoaded bytes base mem) (a v : Val)
    (hnc : ¬((a - base).toNat < bytes.size)) :
    bytesLoaded bytes base (mem.writeSize .b a v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hne : base + BitVec.ofNat 64 k.val ≠ a := by
    intro heq
    apply hnc
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    exact k.isLt
  rw [write_b_read_ne mem a _ v hne]
  exact (hload.2 k).2
private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private theorem i105Step {s : Cpu} (h : s.ms = none) :
    X86.step i105 s = (s.writeMem .b (s.regs.get .rsi + addr 48) 2).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i105,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem setCredential {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s88 : Cpu) (H88 : At e s88 88 e.cpu.mem)
    (state : s88.regs.get .rdi = addr (a.state))
    (pos : s88.regs.get .rsi = addr (a.pos))
    (bal : s88.regs.get .r9 = addr (a.balance))
    (th : s88.regs.get .r11 = addr (threshold))
    (off : s88.regs.get .rax = addr (offset a))
    (ptr : s88.regs.get .r8 = addr (cell a))
    (cnt : s88.regs.get .rcx = addr (a.count))
    (hs : space a)
    : Runs e m a s88 (prefixLog e a) (prefixData e a) := by
  have hb := he.bounds
  obtain ⟨s95,eq88⟩ : ∃ t, t = step i88 s88 := ⟨_,rfl⟩
  obtain ⟨H95,set88,keep88⟩ := i88Write H88 eq88
  obtain ⟨s102,eq95⟩ : ∃ t, t = step (i95 (shape a)) s95 := ⟨_,rfl⟩
  obtain ⟨H102,set95,keep95⟩ := i95Write (shape a) H95 eq95
  obtain ⟨s105,eq102⟩ : ∃ t, t = step i102 s102 := ⟨_,rfl⟩
  obtain ⟨H105,set102,keep102⟩ := i102Write H102 eq102
  obtain ⟨s109,eq105⟩ : ∃ t, t = step i105 s105 := ⟨_,rfl⟩
  have loc95 : s95.regs.get .rdi + addr (balRef (shape a)-16) = addr (valRef a) := by
    rw [keep88 _ (by decide),state,← BitVec.ofNat_add];rfl
  have obs95 : accessOf (i95 (shape a)) s95 = [⟨false,addr (valRef a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i95,Ea.addr,Ea.offset] <;> simpa [addr] using loc95
  have vals : s102.regs.get .rsi = addr (a.pos*128 + a.vals) := by
    rw [set95,loc95,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),
      H95.memory,show e.cpu.mem.read = m from funext ha.2.memory,he.valsEq,set88,pos,
      ← BitVec.ofNat_mul,← BitVec.ofNat_add]
  have source : s105.regs.get .rsi = addr (src a) := by
    rw [set102,vals,keep95 .rdi (by decide),keep88 .rdi (by decide),state,← BitVec.ofNat_add]
    unfold src;rw [Nat.add_comm (a.pos*128),Nat.add_comm _ a.state,Nat.add_assoc]
  have loc105 : s105.regs.get .rsi + addr 48 = addr (credential a) := by
    rw [source,← BitVec.ofNat_add];rfl
  have obs105 : accessOf i105 s105 = [⟨true,addr (credential a),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i105,Ea.addr,Ea.offset] <;> simpa [addr] using loc105
  have regs105 : s109.regs = s105.regs := by rw [eq105,i105Step H105.live];rfl
  have H109 : At e s109 109 s109.mem := by
    rw [eq105,i105Step H105.live]
    exact ⟨H105.live,by rw [Cpu.setRip_rip,H105.pc,BitVec.add_assoc];rfl,rfl,H105.regs,H105.direction,H105.fp⟩
  have mem105 : s109.mem = e.cpu.mem.writeSize .b (addr (credential a)) 2 := by
    rw [eq105,i105Step H105.live,loc105]
    change s105.mem.writeSize .b _ _ = _
    rw [H105.memory]
  have img109 : bytesLoaded (imageBytes (shape a)) e.base s109.mem := by
    rw [mem105]
    apply bytesLoaded_write_b (by rw [← ha.1.loaded];exact ha.2.loaded)
    intro hc
    apply ha.2.dataApart _ (allowPrefix hs (q := addr (credential a)) _)
    · unfold Lantern.Proofs.X86_64.Contract.code
      rw [ha.1.size]
      exact hc
    · unfold Within credential
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have after : s109.mem.read = switched m a := by
    rw [mem105]
    funext q
    unfold switched
    split
    · next h => subst q;exact write_b_read_same _ _ 2
    · next h => rw [write_b_read_ne _ _ _ _ h];exact ha.2.memory _
  obtain ⟨s112,eq109⟩ : ∃ t, t = step i109 s109 := ⟨_,rfl⟩
  obtain ⟨H112,regs109,flags109⟩ := i109Write H109 eq109
  have img112 : bytesLoaded (imageBytes (shape a)) e.base s112.mem := by rw [H112.memory];exact img109
  obtain ⟨s114,eq112⟩ : ∃ t, t = step i112 s112 := ⟨_,rfl⟩
  have b109 : s109.regs.get .r9 = addr a.balance := by rw [regs105,keep102 .r9 (by decide),keep95 .r9 (by decide),keep88 .r9 (by decide),bal]
  have t109 : s109.regs.get .r11 = addr threshold := by rw [regs105,keep102 .r11 (by decide),keep95 .r11 (by decide),keep88 .r11 (by decide),th]
  have test : Cc.eval .a s112.flags = decide (threshold < a.balance) := by
    rw [flags109]
    have zf := cc_eq (s109.regs.get .r9) (s109.regs.get .r11) s109.flags
    change (Flags.sub .q _ _ _).zf = _ at zf
    simp only [Cpu.setFlags,Cc.eval,zf]
    simp only [Flags.sub,Flags.subCF,uval_q,b109,t109,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb.2.2.1,Nat.mod_eq_of_lt (by decide : threshold < 2^64)]
    have eq : addr a.balance = addr threshold ↔ a.balance = threshold := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb.2.2.1,
        Nat.mod_eq_of_lt (by decide : threshold < 2^64)]
    apply Bool.eq_iff_iff.mpr
    simp [eq] <;> omega
  obtain ⟨H114,regs112⟩ := jump112 img112 H112 eq112 _ test
  have tail : Runs e m a s114 (if threshold < a.balance then commitLog e a else doneLog e)
      (if threshold < a.balance then commitData e a else returnData e) := by
    by_cases nz : threshold < a.balance
    · rw [ite_eq_left nz] at H114 ⊢
      rw [ite_eq_left nz]
      apply commit he ha _ (by rw [H114.memory];exact H114)
      · rw [regs112,regs109,regs105,keep102 .rdi (by decide),keep95 .rdi (by decide),keep88 .rdi (by decide),state]
      · rw [regs112,regs109,regs105,source]
      · rw [regs112,regs109,regs105,keep102 .r9 (by decide),keep95 .r9 (by decide),keep88 .r9 (by decide),bal]
      · rw [regs112,regs109,regs105,keep102 .r11 (by decide),keep95 .r11 (by decide),keep88 .r11 (by decide),th]
      · rw [regs112,regs109,regs105,keep102 .rax (by decide),keep95 .rax (by decide),keep88 .rax (by decide),off]
      · rw [regs112,regs109,regs105,keep102 .r8 (by decide),keep95 .r8 (by decide),keep88 .r8 (by decide),ptr]
      · rw [regs112,regs109,regs105,keep102 .rcx (by decide),keep95 .rcx (by decide),keep88 .rcx (by decide),cnt]
      · exact ⟨nz,hs⟩
      · rw [H114.memory];exact img109
      · rw [H114.memory];exact after
    rw [ite_eq_right nz] at H114 ⊢
    rw [ite_eq_right nz]
    apply skipLow he ha _ (by rw [H114.memory];exact H114) hs nz
    · rw [H114.memory];exact img109
    · rw [H114.memory];exact after
  have rest := tail
  have run112 := prepend ha H112 img112 (op := i112) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq112 rfl rfl rfl (items := []) rfl rest
  have run109 := prepend ha H109 img109 (op := i109) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq109 rfl rfl rfl (items := []) rfl run112
  have run105 := prepend ha H105 (loaded ha H105) (op := i105) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq105 rfl rfl rfl obs105 run109
  have run102 := prepend ha H102 (loaded ha H102) (op := i102) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq102 rfl rfl rfl (items := []) rfl run105
  have run95 := prepend ha H95 (loaded ha H95) (op := (i95 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq95 rfl rfl rfl obs95 run102
  have run88 := prepend ha H88 (loaded ha H88) (op := i88) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq88 rfl rfl rfl (items := []) rfl run95
  exact run88

private theorem checkRoom {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s60 : Cpu) (H60 : At e s60 60 e.cpu.mem)
    (state : s60.regs.get .rdi = addr (a.state))
    (pos : s60.regs.get .rsi = addr (a.pos))
    (bal : s60.regs.get .r9 = addr (a.balance))
    (th : s60.regs.get .r11 = addr (threshold))
    (ptr : s60.regs.get .r8 = addr (cell a))
    (cnt : s60.regs.get .rcx = addr (a.count))
    (first : s60.regs.get .rax = addr (a.start))
    (nxt : s60.regs.get .rdx = addr (a.next))
     (cap : a.count >>> (shape a).bits = 0)
    : Runs e m a s60 (roomLog e a) (roomData e a) := by
  have hb := he.bounds
  unfold roomLog roomData
  obtain ⟨s67,eq60⟩ : ∃ t, t = step i60 s60 := ⟨_,rfl⟩
  obtain ⟨H67,set60,keep60⟩ := i60Write H60 eq60
  obtain ⟨s70,eq67⟩ : ∃ t, t = step i67 s67 := ⟨_,rfl⟩
  obtain ⟨H70,set67,keep67⟩ := i67Write H67 eq67
  obtain ⟨s73,eq70⟩ : ∃ t, t = step i70 s70 := ⟨_,rfl⟩
  obtain ⟨H73,set70,keep70⟩ := i70Write H70 eq70
  obtain ⟨s80,eq73⟩ : ∃ t, t = step i73 s73 := ⟨_,rfl⟩
  obtain ⟨H80,regs73,flags73⟩ := i73Write H73 eq73
  obtain ⟨s82,eq80⟩ : ∃ t, t = step i80 s80 := ⟨_,rfl⟩
  have off : s70.regs.get .rax = addr (offset a) := by
    rw [set67,keep60 _ (by decide),first,set60,cnt,← BitVec.ofNat_mul,← BitVec.ofNat_add];rfl
  have left : s73.regs.get .rdx = addr (room a) := by
    rw [set70,off,keep67 _ (by decide),keep60 _ (by decide),nxt,he.roomEq]
  have test : Cc.eval .ae s80.flags = decide (192 ≤ room a) := by
    rw [flags73]
    have ub : room a < 2^64 := by unfold room;omega
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,left,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ub,show (192#64).toNat = 192 from rfl]
    by_cases h : 192 ≤ room a
    · simp [h,Nat.not_lt.mpr h]
    · simp [h,Nat.lt_of_not_ge h]
  obtain ⟨H82,regs80⟩ := jump80 ha H80 eq80 _ test
  have tail : Runs e m a s82 (if 192 ≤ room a then prefixLog e a else missLog e)
      (if 192 ≤ room a then prefixData e a else returnData e) := by
    by_cases fit : 192 ≤ room a
    · rw [ite_eq_left fit] at H82 ⊢
      rw [ite_eq_left fit]
      apply setCredential he ha _ H82
      · rw [regs80,regs73,keep70 .rdi (by decide),keep67 .rdi (by decide),keep60 .rdi (by decide),state]
      · rw [regs80,regs73,keep70 .rsi (by decide),keep67 .rsi (by decide),keep60 .rsi (by decide),pos]
      · rw [regs80,regs73,keep70 .r9 (by decide),keep67 .r9 (by decide),keep60 .r9 (by decide),bal]
      · rw [regs80,regs73,keep70 .r11 (by decide),keep67 .r11 (by decide),keep60 .r11 (by decide),th]
      · rw [regs80,regs73,keep70 .rax (by decide),off]
      · rw [regs80,regs73,keep70 .r8 (by decide),keep67 .r8 (by decide),keep60 .r8 (by decide),ptr]
      · rw [regs80,regs73,keep70 .rcx (by decide),keep67 .rcx (by decide),keep60 .rcx (by decide),cnt]
      · exact (enough he).mpr ⟨cap,fit⟩
    rw [ite_eq_right fit] at H82 ⊢
    rw [ite_eq_right fit]
    exact miss he ha _ H82 (fun h => fit h.2)
  have rest := tail
  have run80 := prepend ha H80 (loaded ha H80) (op := i80) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq80 rfl rfl rfl (items := []) rfl rest
  have run73 := prepend ha H73 (loaded ha H73) (op := i73) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq73 rfl rfl rfl (items := []) rfl run80
  have run70 := prepend ha H70 (loaded ha H70) (op := i70) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq70 rfl rfl rfl (items := []) rfl run73
  have run67 := prepend ha H67 (loaded ha H67) (op := i67) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq67 rfl rfl rfl (items := []) rfl run70
  have run60 := prepend ha H60 (loaded ha H60) (op := i60) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq60 rfl rfl rfl (items := []) rfl run67
  exact run60

private theorem capacityCheck {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s30 : Cpu) (H30 : At e s30 30 e.cpu.mem)
    (state : s30.regs.get .rdi = addr (a.state))
    (pos : s30.regs.get .rsi = addr (a.pos))
    (bal : s30.regs.get .r9 = addr (a.balance))
    (th : s30.regs.get .r11 = addr (threshold))
    (ptr : s30.regs.get .r8 = addr (cell a))
    : Runs e m a s30 (capLog e a) (capData e a) := by
  have hb := he.bounds
  unfold capLog capData
  obtain ⟨s37,eq30⟩ : ∃ t, t = step (i30 (shape a)) s30 := ⟨_,rfl⟩
  obtain ⟨H37,set30,keep30⟩ := i30Write (shape a) H30 eq30
  have loc30 : s30.regs.get .rdi + addr (head (shape a)) = addr (base a) := by rw [state,← BitVec.ofNat_add] <;> rfl
  have obs30 : accessOf (i30 (shape a)) s30 = [⟨false,addr (base a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i30,Ea.addr,Ea.offset] <;> simpa [addr] using loc30
  have rd30 : s37.regs.get .rax = addr (a.start) := by
    rw [set30,loc30,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H30.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.startEq)
  obtain ⟨s44,eq37⟩ : ∃ t, t = step (i37 (shape a)) s37 := ⟨_,rfl⟩
  obtain ⟨H44,set37,keep37⟩ := i37Write (shape a) H37 eq37
  have loc37 : s37.regs.get .rdi + addr (head (shape a)+8) = addr (base a+8) := by rw [keep30 _ (by decide),state,← BitVec.ofNat_add];unfold base;rw [Nat.add_assoc] <;> rfl
  have obs37 : accessOf (i37 (shape a)) s37 = [⟨false,addr (base a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i37,Ea.addr,Ea.offset] <;> simpa [addr] using loc37
  have rd37 : s44.regs.get .rcx = addr (a.count) := by
    rw [set37,loc37,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H37.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.countEq)
  obtain ⟨s51,eq44⟩ : ∃ t, t = step (i44 (shape a)) s44 := ⟨_,rfl⟩
  obtain ⟨H51,set44,keep44⟩ := i44Write (shape a) H44 eq44
  have loc44 : s44.regs.get .rdi + addr (head (shape a)+16) = addr (base a+16) := by rw [keep37 _ (by decide),keep30 _ (by decide),state,← BitVec.ofNat_add];unfold base;rw [Nat.add_assoc] <;> rfl
  have obs44 : accessOf (i44 (shape a)) s44 = [⟨false,addr (base a+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i44,Ea.addr,Ea.offset] <;> simpa [addr] using loc44
  have rd44 : s51.regs.get .rdx = addr (a.next) := by
    rw [set44,loc44,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H44.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.nextEq)
  obtain ⟨s54,eq51⟩ : ∃ t, t = step i51 s51 := ⟨_,rfl⟩
  obtain ⟨H54,set51,keep51⟩ := i51Write H51 eq51
  obtain ⟨s58,eq54⟩ : ∃ t, t = step (i54 (shape a)) s54 := ⟨_,rfl⟩
  obtain ⟨H58,set54,keep54⟩ := i54Write (shape a) H54 eq54
  obtain ⟨s60,eq58⟩ : ∃ t, t = step i58 s58 := ⟨_,rfl⟩
  have test : Cc.eval .ne s58.flags = decide (a.count >>> (shape a).bits ≠ 0) := by
    rw [eq54,limitStep _ _ H54.live]
    change (! (shiftReg _ _ _ _ _).flags.zf) = _
    rw [limitZF,set51,keep44 _ (by decide),rd37,shiftNat he]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
    exact not_congr (QueueExcessActiveBalance.shifted he)
  obtain ⟨H60,regs58⟩ := jump58 ha H58 eq58 _ test
  have tail : Runs e m a s60 (if a.count >>> (shape a).bits ≠ 0 then missLog e else roomLog e a)
      (if a.count >>> (shape a).bits ≠ 0 then returnData e else roomData e a) := by
    by_cases big : a.count >>> (shape a).bits ≠ 0
    · rw [ite_eq_left big] at H60 ⊢
      rw [ite_eq_left big]
      exact miss he ha _ H60 (fun h => big ((enough he).mp h).1)
    rw [ite_eq_right big] at H60 ⊢
    rw [ite_eq_right big]
    apply checkRoom he ha _ H60
    · rw [regs58,keep54 .rdi (by decide),keep51 .rdi (by decide),keep44 .rdi (by decide),keep37 .rdi (by decide),keep30 .rdi (by decide),state]
    · rw [regs58,keep54 .rsi (by decide),keep51 .rsi (by decide),keep44 .rsi (by decide),keep37 .rsi (by decide),keep30 .rsi (by decide),pos]
    · rw [regs58,keep54 .r9 (by decide),keep51 .r9 (by decide),keep44 .r9 (by decide),keep37 .r9 (by decide),keep30 .r9 (by decide),bal]
    · rw [regs58,keep54 .r11 (by decide),keep51 .r11 (by decide),keep44 .r11 (by decide),keep37 .r11 (by decide),keep30 .r11 (by decide),th]
    · rw [regs58,keep54 .r8 (by decide),keep51 .r8 (by decide),keep44 .r8 (by decide),keep37 .r8 (by decide),keep30 .r8 (by decide),ptr]
    · rw [regs58,keep54 .rcx (by decide),keep51 .rcx (by decide),keep44 .rcx (by decide),rd37]
    · rw [regs58,keep54 .rax (by decide),keep51 .rax (by decide),keep44 .rax (by decide),keep37 .rax (by decide),rd30]
    · rw [regs58,keep54 .rdx (by decide),keep51 .rdx (by decide),rd44]
    · exact Classical.byContradiction big
  have rest := tail
  have run58 := prepend ha H58 (loaded ha H58) (op := i58) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq58 rfl rfl rfl (items := []) rfl rest
  have run54 := prepend ha H54 (loaded ha H54) (op := (i54 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq54 rfl rfl rfl (items := []) rfl run58
  have run51 := prepend ha H51 (loaded ha H51) (op := i51) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq51 rfl rfl rfl (items := []) rfl run54
  have run44 := prepend ha H44 (loaded ha H44) (op := (i44 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq44 rfl rfl rfl obs44 run51
  have run37 := prepend ha H37 (loaded ha H37) (op := (i37 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq37 rfl rfl rfl obs37 run44
  have run30 := prepend ha H30 (loaded ha H30) (op := (i30 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq30 rfl rfl rfl obs30 run37
  exact run30
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have idx : s0.regs.get .rsi = addr a.index := ha.2.argValues 1 (by simp [argsList])
  have hb := he.bounds
  unfold trace accesses
  obtain ⟨s3,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  have loc0 : s0.regs.get .rsi + addr 0 = addr (a.index) := by rw [idx,← BitVec.ofNat_add] <;> rfl
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.index),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  have rd0 : s3.regs.get .rsi = addr (a.pos) := by
    rw [set0,loc0,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (he.indexFit)]
    exact congrArg addr (by rw [H0.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.indexEq)
  obtain ⟨s10,eq3⟩ : ∃ t, t = step (i3 (shape a)) s3 := ⟨_,rfl⟩
  obtain ⟨H10,set3,keep3⟩ := i3Write (shape a) H3 eq3
  have loc3 : s3.regs.get .rdi + addr (balRef (shape a)) = addr (header a) := by rw [keep0 _ (by decide),state,← BitVec.ofNat_add] <;> rfl
  have obs3 : accessOf (i3 (shape a)) s3 = [⟨false,addr (header a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset] <;> simpa [addr] using loc3
  have rd3 : s10.regs.get .r8 = addr (a.bals) := by
    rw [set3,loc3,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H3.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.balsEq)
  obtain ⟨s13,eq10⟩ : ∃ t, t = step i10 s10 := ⟨_,rfl⟩
  obtain ⟨H13,set10,keep10⟩ := i10Write H10 eq10
  obtain ⟨s17,eq13⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  obtain ⟨H17,set13,keep13⟩ := i13Write H13 eq13
  have ptr : s17.regs.get .r8 = addr (cell a) := by
    rw [set13,set10,rd3,keep3 _ (by decide),keep0 _ (by decide),state,
      keep10 _ (by decide),keep3 _ (by decide),rd0,BitVec.add_comm (addr a.bals),
      show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  obtain ⟨s20,eq17⟩ : ∃ t, t = step i17 s17 := ⟨_,rfl⟩
  obtain ⟨H20,set17,keep17⟩ := i17Write H17 eq17
  have loc17 : s17.regs.get .r8 + addr 0 = addr (cell a) := by rw [ptr,← BitVec.ofNat_add] <;> rfl
  have obs17 : accessOf i17 s17 = [⟨false,addr (cell a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset] <;> simpa [addr] using loc17
  have rd17 : s20.regs.get .r9 = addr (a.balance) := by
    rw [set17,loc17,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H17.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.balanceEq)
  obtain ⟨s30,eq20⟩ : ∃ t, t = step i20 s20 := ⟨_,rfl⟩
  obtain ⟨H30,set20,keep20⟩ := i20Write H20 eq20
  have tail : Runs e m a s30 (capLog e a) (capData e a) := by
    apply capacityCheck he ha _ H30
    · rw [keep20 .rdi (by decide),keep17 .rdi (by decide),keep13 .rdi (by decide),keep10 .rdi (by decide),keep3 .rdi (by decide),keep0 .rdi (by decide),state]
    · rw [keep20 .rsi (by decide),keep17 .rsi (by decide),keep13 .rsi (by decide),keep10 .rsi (by decide),keep3 .rsi (by decide),rd0]
    · rw [keep20 .r9 (by decide),rd17]
    · rw [set20]
    · rw [keep20 .r8 (by decide),keep17 .r8 (by decide),ptr]
  have rest := tail
  have run20 := prepend ha H20 (loaded ha H20) (op := i20) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq20 rfl rfl rfl (items := []) rfl rest
  have run17 := prepend ha H17 (loaded ha H17) (op := i17) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq17 rfl rfl rfl obs17 run20
  have run13 := prepend ha H13 (loaded ha H13) (op := i13) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq13 rfl rfl rfl (items := []) rfl run17
  have run10 := prepend ha H10 (loaded ha H10) (op := i10) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq10 rfl rfl rfl (items := []) rfl run13
  have run3 := prepend ha H3 (loaded ha H3) (op := (i3 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq3 rfl rfl rfl obs3 run10
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq0 rfl rfl rfl obs0 run3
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
  simp only [Allowed,accesses,List.forall_mem_cons]
  refine ⟨.inr (.inl ⟨_,_,he.indexFit,fun _ h => .inr h,rfl⟩),
    state _ (by omega) (by omega),state _ (by omega) (by omega),?_⟩
  simp only [capData,List.forall_mem_cons]
  refine ⟨state _ (by omega) (by omega),state _ (by omega) (by omega),state _ (by omega) (by omega),?_⟩
  split
  · exact ret
  · next cap =>
    unfold roomData
    split
    · next fit =>
      have hs := (enough he).mpr ⟨Classical.byContradiction cap,fit⟩
      simp only [prefixData,List.forall_mem_cons]
      refine ⟨state _ (by omega) (by omega),.inr (.inr ⟨_,_,by unfold Fits credential;omega,
        fun _ h => allowPrefix hs h,rfl⟩),?_⟩
      split
      · next nz =>
        have ok : Good a := ⟨nz,hs⟩
        have hd := he.space ok
        have wd (i : Nat) (h : i < 24) : okAccess e a ⟨true,addr (dst a+8*i),8⟩ :=
          .inr (.inr ⟨_,_,by unfold Fits;omega,fun _ hq => allowData ok h hq,rfl⟩)
        have rd (i : Nat) (h : i < 10) : okAccess e a ⟨false,addr (src a+8*i),8⟩ :=
          state _ (by omega) (by omega)
        simp only [commitData,copyData,payData,padData,List.forall_mem_cons]
        exact ⟨.inr (.inr ⟨_,_,by unfold Fits;omega,fun _ h => allowCount ok h,rfl⟩),
          .inr (.inr ⟨_,_,by unfold Fits;omega,fun _ h => allowBalance ok h,rfl⟩),
          rd 0 (by decide),wd 0 (by decide),
          rd 1 (by decide),wd 1 (by decide),
          rd 2 (by decide),wd 2 (by decide),
          rd 3 (by decide),wd 3 (by decide),
          rd 4 (by decide),wd 4 (by decide),
          rd 5 (by decide),wd 5 (by decide),
          rd 6 (by decide),wd 6 (by decide),
          rd 7 (by decide),wd 7 (by decide),
          rd 8 (by decide),wd 8 (by decide),
          rd 9 (by decide),wd 9 (by decide),
          wd 10 (by decide),
          wd 11 (by decide),
          wd 12 (by decide),
          wd 13 (by decide),
          wd 14 (by decide),
          wd 15 (by decide),
          wd 16 (by decide),
          wd 17 (by decide),
          wd 18 (by decide),
          wd 19 (by decide),
          wd 20 (by decide),
          wd 21 (by decide),
          wd 22 (by decide),
          wd 23 (by decide),
          ret⟩
      · exact ret
    · exact ret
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
  · simp only [trace,capLog,roomLog,commitLog,prefixLog,copyLog,payLog,padLog,missLog,doneLog,stepBound]
    repeat' split
    all_goals simp only [List.length_cons,List.length_nil] <;> decide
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
  simp only [trace,accesses,capLog,roomLog,commitLog,prefixLog,copyLog,payLog,padLog,missLog,doneLog,
    capData,roomData,commitData,prefixData,copyData,payData,padData,returnData,hp.1,hp.2.2.2.2.2.1] <;> constructor <;> first | rfl | trivial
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

abbrev ControlTrace : Prop := Lantern.Reference.SwitchToCompoundingValidator.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal,.electra,0x20000,0x30000,0x8000,0x4000,0x4080,1,0x4100,0,0x8000,0,0⟩
  let mem : Mem := ((((((((mkCodeMem base (imageBytes .minimalE)).write 0x20001 128).write 0x21129 64).write 0x21130 1).write 0x21138 128).write 0x21139 64).write 0x21140 1).write 0x228b9 65).write 0x228c9 128
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.state)).set .rsi (addr args.index)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimalE).size, fetchAt (imageBytes .minimalE) (instrAt .minimalE) base, bytesLoaded (imageBytes .minimalE) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimalE) base mem := by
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimalE).size)
        rw [bodySize,show lengthOf .minimalE = 302 by decide]; bv_omega
      · change ¬(Within 0x20000 0x8000 p ∨ Within 0x30000 8 p)
        unfold Within
        omega
      · intro w;have hw := written ent w; change Within 0x20000 0x8000 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written ent hp
      change Within 0x20000 0x8000 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimalE).size)
      rw [bodySize,show lengthOf .minimalE = 302 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_switch_to_compounding_validator

namespace Lantern.X86_64.lantern_switch_to_compounding_validator

abbrev machine := Lantern.Proofs.X86_64.lantern_switch_to_compounding_validator.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_switch_to_compounding_validator.stepBound

theorem equal : Lantern.Reference.SwitchToCompoundingValidator.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_switch_to_compounding_validator.equal

theorem publicTrace : Lantern.Reference.SwitchToCompoundingValidator.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_switch_to_compounding_validator.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SwitchToCompoundingValidator.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_switch_to_compounding_validator.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_switch_to_compounding_validator.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_switch_to_compounding_validator.controlTrace

end Lantern.X86_64.lantern_switch_to_compounding_validator
