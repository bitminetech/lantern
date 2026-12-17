import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.QueueExcessActiveBalance
import LanternModels.X86_64.lantern_queue_excess_active_balanceImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_queue_excess_active_balance

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.QueueExcessActiveBalance Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def imageBytes (p : Shape) := match p with
  | .mainnetE => lantern_queue_excess_active_balance.bytes0
  | .mainnetG => lantern_queue_excess_active_balance.bytes1
  | .minimalE => lantern_queue_excess_active_balance.bytes2
  | .minimalG => lantern_queue_excess_active_balance.bytes3

def lengthOf (_ : Shape) := 298
abbrev stepBound (_ : Memory) (_ : Args) : Nat := 72

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := addr 0}), 3⟩
private def i3 (p : Shape) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr (balRef p)}), 7⟩
private def i10 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i13 : Instr := ⟨.lea .q .r8 {base := some .r8, index := some .rsi, scale := .s8}, 4⟩
private def i17 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := addr 0}), 3⟩
private def i20 : Instr := ⟨.mov .q (.reg .r11) (.imm (addr threshold)), 10⟩
private def i30 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r11), 3⟩
private def i33 : Instr := ⟨.jcc .a 3, 2⟩
private def i38 (p : Shape) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := addr (head p)}), 7⟩
private def i45 (p : Shape) : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := addr (head p+8)}), 7⟩
private def i52 (p : Shape) : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := addr (head p+16)}), 7⟩
private def i59 : Instr := ⟨.mov .q (.reg .r10) (.reg .rcx), 3⟩
private def i62 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .r10) (.imm8 (BitVec.ofNat 8 p.bits)), 4⟩
private def i66 : Instr := ⟨.jcc .ne 22, 2⟩
private def i68 : Instr := ⟨.imulr .q .r10 (.reg .rcx) (some (addr 192)), 7⟩
private def i75 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩
private def i78 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax), 3⟩
private def i81 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.imm 192), 7⟩
private def i88 : Instr := ⟨.jcc .ae 6, 2⟩
private def i90 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private def i96 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩
private def i100 (p : Shape) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (head p+8)}) (.reg .rcx), 7⟩
private def i107 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := addr 0}) (.reg .r11), 3⟩
private def i110 : Instr := ⟨.bin .sub .q (.reg .r9) (.reg .r11), 3⟩
private def i113 : Instr := ⟨.imulr .q .rsi (.reg .rsi) (some (addr 128)), 7⟩
private def i120 (p : Shape) : Instr := ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rdi, disp := addr (balRef p-16)}), 7⟩
private def i127 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩
private def i130 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax), 3⟩
private def i133 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 0}), 3⟩
private def i136 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 0}) (.reg .rax), 3⟩
private def i139 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 8}), 4⟩
private def i143 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 8}) (.reg .rax), 4⟩
private def i147 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 16}), 4⟩
private def i151 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 16}) (.reg .rax), 4⟩
private def i155 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 24}), 4⟩
private def i159 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 24}) (.reg .rax), 4⟩
private def i163 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 32}), 4⟩
private def i167 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 32}) (.reg .rax), 4⟩
private def i171 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 40}), 4⟩
private def i175 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 40}) (.reg .rax), 4⟩
private def i179 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 48}), 4⟩
private def i183 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 48}) (.reg .rax), 4⟩
private def i187 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 56}), 4⟩
private def i191 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 56}) (.reg .rax), 4⟩
private def i195 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 64}), 4⟩
private def i199 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 64}) (.reg .rax), 4⟩
private def i203 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 72}), 4⟩
private def i207 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 72}) (.reg .rax), 4⟩
private def i211 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 80}) (.reg .r9), 4⟩
private def i215 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 88}) (.imm 192), 8⟩
private def i225 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 96}) (.reg .rax), 4⟩
private def i229 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 104}) (.reg .rax), 4⟩
private def i233 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 112}) (.reg .rax), 4⟩
private def i237 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 120}) (.reg .rax), 4⟩
private def i241 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 128}) (.reg .rax), 7⟩
private def i248 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 136}) (.reg .rax), 7⟩
private def i255 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 144}) (.reg .rax), 7⟩
private def i262 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 152}) (.reg .rax), 7⟩
private def i269 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 160}) (.reg .rax), 7⟩
private def i276 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 168}) (.reg .rax), 7⟩
private def i283 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 176}) (.reg .rax), 7⟩
private def i290 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 184}) (.reg .rax), 7⟩

def program (p : Shape) : List (Nat × Instr × List UInt8) := match p with
  | .mainnetE =>
    [(0, i0, [0x48, 0x8b, 0x36]),
     (3, (i3 p), [0x4c, 0x8b, 0x87, 0x38, 0x01, 0x08, 0x00]),
     (10, i10, [0x49, 0x01, 0xf8]),
     (13, i13, [0x4d, 0x8d, 0x04, 0xf0]),
     (17, i17, [0x4d, 0x8b, 0x08]),
     (20, i20, [0x49, 0xbb, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
     (30, i30, [0x4d, 0x39, 0xd9]),
     (33, i33, [0x77, 0x03]),
     (35, zeroStatus, [0x31, 0xc0]),
     (37, returnInstr, [0xc3]),
     (38, (i38 p), [0x48, 0x8b, 0x87, 0xb8, 0xc2, 0x29, 0x00]),
     (45, (i45 p), [0x48, 0x8b, 0x8f, 0xc0, 0xc2, 0x29, 0x00]),
     (52, (i52 p), [0x48, 0x8b, 0x97, 0xc8, 0xc2, 0x29, 0x00]),
     (59, i59, [0x49, 0x89, 0xca]),
     (62, (i62 p), [0x49, 0xc1, 0xea, 0x1b]),
     (66, i66, [0x75, 0x16]),
     (68, i68, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (75, i75, [0x4c, 0x01, 0xd0]),
     (78, i78, [0x48, 0x29, 0xc2]),
     (81, i81, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (88, i88, [0x73, 0x06]),
     (90, i90, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (95, returnInstr, [0xc3]),
     (96, i96, [0x48, 0x83, 0xc1, 0x01]),
     (100, (i100 p), [0x48, 0x89, 0x8f, 0xc0, 0xc2, 0x29, 0x00]),
     (107, i107, [0x4d, 0x89, 0x18]),
     (110, i110, [0x4d, 0x29, 0xd9]),
     (113, i113, [0x48, 0x69, 0xf6, 0x80, 0x00, 0x00, 0x00]),
     (120, (i120 p), [0x48, 0x03, 0xb7, 0x28, 0x01, 0x08, 0x00]),
     (127, i127, [0x48, 0x01, 0xfe]),
     (130, i130, [0x48, 0x01, 0xc7]),
     (133, i133, [0x48, 0x8b, 0x06]),
     (136, i136, [0x48, 0x89, 0x07]),
     (139, i139, [0x48, 0x8b, 0x46, 0x08]),
     (143, i143, [0x48, 0x89, 0x47, 0x08]),
     (147, i147, [0x48, 0x8b, 0x46, 0x10]),
     (151, i151, [0x48, 0x89, 0x47, 0x10]),
     (155, i155, [0x48, 0x8b, 0x46, 0x18]),
     (159, i159, [0x48, 0x89, 0x47, 0x18]),
     (163, i163, [0x48, 0x8b, 0x46, 0x20]),
     (167, i167, [0x48, 0x89, 0x47, 0x20]),
     (171, i171, [0x48, 0x8b, 0x46, 0x28]),
     (175, i175, [0x48, 0x89, 0x47, 0x28]),
     (179, i179, [0x48, 0x8b, 0x46, 0x30]),
     (183, i183, [0x48, 0x89, 0x47, 0x30]),
     (187, i187, [0x48, 0x8b, 0x46, 0x38]),
     (191, i191, [0x48, 0x89, 0x47, 0x38]),
     (195, i195, [0x48, 0x8b, 0x46, 0x40]),
     (199, i199, [0x48, 0x89, 0x47, 0x40]),
     (203, i203, [0x48, 0x8b, 0x46, 0x48]),
     (207, i207, [0x48, 0x89, 0x47, 0x48]),
     (211, i211, [0x4c, 0x89, 0x4f, 0x50]),
     (215, i215, [0x48, 0xc7, 0x47, 0x58, 0xc0, 0x00, 0x00, 0x00]),
     (223, zeroStatus, [0x31, 0xc0]),
     (225, i225, [0x48, 0x89, 0x47, 0x60]),
     (229, i229, [0x48, 0x89, 0x47, 0x68]),
     (233, i233, [0x48, 0x89, 0x47, 0x70]),
     (237, i237, [0x48, 0x89, 0x47, 0x78]),
     (241, i241, [0x48, 0x89, 0x87, 0x80, 0x00, 0x00, 0x00]),
     (248, i248, [0x48, 0x89, 0x87, 0x88, 0x00, 0x00, 0x00]),
     (255, i255, [0x48, 0x89, 0x87, 0x90, 0x00, 0x00, 0x00]),
     (262, i262, [0x48, 0x89, 0x87, 0x98, 0x00, 0x00, 0x00]),
     (269, i269, [0x48, 0x89, 0x87, 0xa0, 0x00, 0x00, 0x00]),
     (276, i276, [0x48, 0x89, 0x87, 0xa8, 0x00, 0x00, 0x00]),
     (283, i283, [0x48, 0x89, 0x87, 0xb0, 0x00, 0x00, 0x00]),
     (290, i290, [0x48, 0x89, 0x87, 0xb8, 0x00, 0x00, 0x00]),
     (297, returnInstr, [0xc3])]
  | .mainnetG =>
    [(0, i0, [0x48, 0x8b, 0x36]),
     (3, (i3 p), [0x4c, 0x8b, 0x87, 0x38, 0x01, 0x08, 0x00]),
     (10, i10, [0x49, 0x01, 0xf8]),
     (13, i13, [0x4d, 0x8d, 0x04, 0xf0]),
     (17, i17, [0x4d, 0x8b, 0x08]),
     (20, i20, [0x49, 0xbb, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
     (30, i30, [0x4d, 0x39, 0xd9]),
     (33, i33, [0x77, 0x03]),
     (35, zeroStatus, [0x31, 0xc0]),
     (37, returnInstr, [0xc3]),
     (38, (i38 p), [0x48, 0x8b, 0x87, 0xc8, 0xc2, 0x29, 0x00]),
     (45, (i45 p), [0x48, 0x8b, 0x8f, 0xd0, 0xc2, 0x29, 0x00]),
     (52, (i52 p), [0x48, 0x8b, 0x97, 0xd8, 0xc2, 0x29, 0x00]),
     (59, i59, [0x49, 0x89, 0xca]),
     (62, (i62 p), [0x49, 0xc1, 0xea, 0x3f]),
     (66, i66, [0x75, 0x16]),
     (68, i68, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (75, i75, [0x4c, 0x01, 0xd0]),
     (78, i78, [0x48, 0x29, 0xc2]),
     (81, i81, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (88, i88, [0x73, 0x06]),
     (90, i90, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (95, returnInstr, [0xc3]),
     (96, i96, [0x48, 0x83, 0xc1, 0x01]),
     (100, (i100 p), [0x48, 0x89, 0x8f, 0xd0, 0xc2, 0x29, 0x00]),
     (107, i107, [0x4d, 0x89, 0x18]),
     (110, i110, [0x4d, 0x29, 0xd9]),
     (113, i113, [0x48, 0x69, 0xf6, 0x80, 0x00, 0x00, 0x00]),
     (120, (i120 p), [0x48, 0x03, 0xb7, 0x28, 0x01, 0x08, 0x00]),
     (127, i127, [0x48, 0x01, 0xfe]),
     (130, i130, [0x48, 0x01, 0xc7]),
     (133, i133, [0x48, 0x8b, 0x06]),
     (136, i136, [0x48, 0x89, 0x07]),
     (139, i139, [0x48, 0x8b, 0x46, 0x08]),
     (143, i143, [0x48, 0x89, 0x47, 0x08]),
     (147, i147, [0x48, 0x8b, 0x46, 0x10]),
     (151, i151, [0x48, 0x89, 0x47, 0x10]),
     (155, i155, [0x48, 0x8b, 0x46, 0x18]),
     (159, i159, [0x48, 0x89, 0x47, 0x18]),
     (163, i163, [0x48, 0x8b, 0x46, 0x20]),
     (167, i167, [0x48, 0x89, 0x47, 0x20]),
     (171, i171, [0x48, 0x8b, 0x46, 0x28]),
     (175, i175, [0x48, 0x89, 0x47, 0x28]),
     (179, i179, [0x48, 0x8b, 0x46, 0x30]),
     (183, i183, [0x48, 0x89, 0x47, 0x30]),
     (187, i187, [0x48, 0x8b, 0x46, 0x38]),
     (191, i191, [0x48, 0x89, 0x47, 0x38]),
     (195, i195, [0x48, 0x8b, 0x46, 0x40]),
     (199, i199, [0x48, 0x89, 0x47, 0x40]),
     (203, i203, [0x48, 0x8b, 0x46, 0x48]),
     (207, i207, [0x48, 0x89, 0x47, 0x48]),
     (211, i211, [0x4c, 0x89, 0x4f, 0x50]),
     (215, i215, [0x48, 0xc7, 0x47, 0x58, 0xc0, 0x00, 0x00, 0x00]),
     (223, zeroStatus, [0x31, 0xc0]),
     (225, i225, [0x48, 0x89, 0x47, 0x60]),
     (229, i229, [0x48, 0x89, 0x47, 0x68]),
     (233, i233, [0x48, 0x89, 0x47, 0x70]),
     (237, i237, [0x48, 0x89, 0x47, 0x78]),
     (241, i241, [0x48, 0x89, 0x87, 0x80, 0x00, 0x00, 0x00]),
     (248, i248, [0x48, 0x89, 0x87, 0x88, 0x00, 0x00, 0x00]),
     (255, i255, [0x48, 0x89, 0x87, 0x90, 0x00, 0x00, 0x00]),
     (262, i262, [0x48, 0x89, 0x87, 0x98, 0x00, 0x00, 0x00]),
     (269, i269, [0x48, 0x89, 0x87, 0xa0, 0x00, 0x00, 0x00]),
     (276, i276, [0x48, 0x89, 0x87, 0xa8, 0x00, 0x00, 0x00]),
     (283, i283, [0x48, 0x89, 0x87, 0xb0, 0x00, 0x00, 0x00]),
     (290, i290, [0x48, 0x89, 0x87, 0xb8, 0x00, 0x00, 0x00]),
     (297, returnInstr, [0xc3])]
  | .minimalE =>
    [(0, i0, [0x48, 0x8b, 0x36]),
     (3, (i3 p), [0x4c, 0x8b, 0x87, 0x38, 0x11, 0x00, 0x00]),
     (10, i10, [0x49, 0x01, 0xf8]),
     (13, i13, [0x4d, 0x8d, 0x04, 0xf0]),
     (17, i17, [0x4d, 0x8b, 0x08]),
     (20, i20, [0x49, 0xbb, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
     (30, i30, [0x4d, 0x39, 0xd9]),
     (33, i33, [0x77, 0x03]),
     (35, zeroStatus, [0x31, 0xc0]),
     (37, returnInstr, [0xc3]),
     (38, (i38 p), [0x48, 0x8b, 0x87, 0xb8, 0x28, 0x00, 0x00]),
     (45, (i45 p), [0x48, 0x8b, 0x8f, 0xc0, 0x28, 0x00, 0x00]),
     (52, (i52 p), [0x48, 0x8b, 0x97, 0xc8, 0x28, 0x00, 0x00]),
     (59, i59, [0x49, 0x89, 0xca]),
     (62, (i62 p), [0x49, 0xc1, 0xea, 0x1b]),
     (66, i66, [0x75, 0x16]),
     (68, i68, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (75, i75, [0x4c, 0x01, 0xd0]),
     (78, i78, [0x48, 0x29, 0xc2]),
     (81, i81, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (88, i88, [0x73, 0x06]),
     (90, i90, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (95, returnInstr, [0xc3]),
     (96, i96, [0x48, 0x83, 0xc1, 0x01]),
     (100, (i100 p), [0x48, 0x89, 0x8f, 0xc0, 0x28, 0x00, 0x00]),
     (107, i107, [0x4d, 0x89, 0x18]),
     (110, i110, [0x4d, 0x29, 0xd9]),
     (113, i113, [0x48, 0x69, 0xf6, 0x80, 0x00, 0x00, 0x00]),
     (120, (i120 p), [0x48, 0x03, 0xb7, 0x28, 0x11, 0x00, 0x00]),
     (127, i127, [0x48, 0x01, 0xfe]),
     (130, i130, [0x48, 0x01, 0xc7]),
     (133, i133, [0x48, 0x8b, 0x06]),
     (136, i136, [0x48, 0x89, 0x07]),
     (139, i139, [0x48, 0x8b, 0x46, 0x08]),
     (143, i143, [0x48, 0x89, 0x47, 0x08]),
     (147, i147, [0x48, 0x8b, 0x46, 0x10]),
     (151, i151, [0x48, 0x89, 0x47, 0x10]),
     (155, i155, [0x48, 0x8b, 0x46, 0x18]),
     (159, i159, [0x48, 0x89, 0x47, 0x18]),
     (163, i163, [0x48, 0x8b, 0x46, 0x20]),
     (167, i167, [0x48, 0x89, 0x47, 0x20]),
     (171, i171, [0x48, 0x8b, 0x46, 0x28]),
     (175, i175, [0x48, 0x89, 0x47, 0x28]),
     (179, i179, [0x48, 0x8b, 0x46, 0x30]),
     (183, i183, [0x48, 0x89, 0x47, 0x30]),
     (187, i187, [0x48, 0x8b, 0x46, 0x38]),
     (191, i191, [0x48, 0x89, 0x47, 0x38]),
     (195, i195, [0x48, 0x8b, 0x46, 0x40]),
     (199, i199, [0x48, 0x89, 0x47, 0x40]),
     (203, i203, [0x48, 0x8b, 0x46, 0x48]),
     (207, i207, [0x48, 0x89, 0x47, 0x48]),
     (211, i211, [0x4c, 0x89, 0x4f, 0x50]),
     (215, i215, [0x48, 0xc7, 0x47, 0x58, 0xc0, 0x00, 0x00, 0x00]),
     (223, zeroStatus, [0x31, 0xc0]),
     (225, i225, [0x48, 0x89, 0x47, 0x60]),
     (229, i229, [0x48, 0x89, 0x47, 0x68]),
     (233, i233, [0x48, 0x89, 0x47, 0x70]),
     (237, i237, [0x48, 0x89, 0x47, 0x78]),
     (241, i241, [0x48, 0x89, 0x87, 0x80, 0x00, 0x00, 0x00]),
     (248, i248, [0x48, 0x89, 0x87, 0x88, 0x00, 0x00, 0x00]),
     (255, i255, [0x48, 0x89, 0x87, 0x90, 0x00, 0x00, 0x00]),
     (262, i262, [0x48, 0x89, 0x87, 0x98, 0x00, 0x00, 0x00]),
     (269, i269, [0x48, 0x89, 0x87, 0xa0, 0x00, 0x00, 0x00]),
     (276, i276, [0x48, 0x89, 0x87, 0xa8, 0x00, 0x00, 0x00]),
     (283, i283, [0x48, 0x89, 0x87, 0xb0, 0x00, 0x00, 0x00]),
     (290, i290, [0x48, 0x89, 0x87, 0xb8, 0x00, 0x00, 0x00]),
     (297, returnInstr, [0xc3])]
  | .minimalG =>
    [(0, i0, [0x48, 0x8b, 0x36]),
     (3, (i3 p), [0x4c, 0x8b, 0x87, 0x38, 0x11, 0x00, 0x00]),
     (10, i10, [0x49, 0x01, 0xf8]),
     (13, i13, [0x4d, 0x8d, 0x04, 0xf0]),
     (17, i17, [0x4d, 0x8b, 0x08]),
     (20, i20, [0x49, 0xbb, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
     (30, i30, [0x4d, 0x39, 0xd9]),
     (33, i33, [0x77, 0x03]),
     (35, zeroStatus, [0x31, 0xc0]),
     (37, returnInstr, [0xc3]),
     (38, (i38 p), [0x48, 0x8b, 0x87, 0xc8, 0x28, 0x00, 0x00]),
     (45, (i45 p), [0x48, 0x8b, 0x8f, 0xd0, 0x28, 0x00, 0x00]),
     (52, (i52 p), [0x48, 0x8b, 0x97, 0xd8, 0x28, 0x00, 0x00]),
     (59, i59, [0x49, 0x89, 0xca]),
     (62, (i62 p), [0x49, 0xc1, 0xea, 0x3f]),
     (66, i66, [0x75, 0x16]),
     (68, i68, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (75, i75, [0x4c, 0x01, 0xd0]),
     (78, i78, [0x48, 0x29, 0xc2]),
     (81, i81, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (88, i88, [0x73, 0x06]),
     (90, i90, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (95, returnInstr, [0xc3]),
     (96, i96, [0x48, 0x83, 0xc1, 0x01]),
     (100, (i100 p), [0x48, 0x89, 0x8f, 0xd0, 0x28, 0x00, 0x00]),
     (107, i107, [0x4d, 0x89, 0x18]),
     (110, i110, [0x4d, 0x29, 0xd9]),
     (113, i113, [0x48, 0x69, 0xf6, 0x80, 0x00, 0x00, 0x00]),
     (120, (i120 p), [0x48, 0x03, 0xb7, 0x28, 0x11, 0x00, 0x00]),
     (127, i127, [0x48, 0x01, 0xfe]),
     (130, i130, [0x48, 0x01, 0xc7]),
     (133, i133, [0x48, 0x8b, 0x06]),
     (136, i136, [0x48, 0x89, 0x07]),
     (139, i139, [0x48, 0x8b, 0x46, 0x08]),
     (143, i143, [0x48, 0x89, 0x47, 0x08]),
     (147, i147, [0x48, 0x8b, 0x46, 0x10]),
     (151, i151, [0x48, 0x89, 0x47, 0x10]),
     (155, i155, [0x48, 0x8b, 0x46, 0x18]),
     (159, i159, [0x48, 0x89, 0x47, 0x18]),
     (163, i163, [0x48, 0x8b, 0x46, 0x20]),
     (167, i167, [0x48, 0x89, 0x47, 0x20]),
     (171, i171, [0x48, 0x8b, 0x46, 0x28]),
     (175, i175, [0x48, 0x89, 0x47, 0x28]),
     (179, i179, [0x48, 0x8b, 0x46, 0x30]),
     (183, i183, [0x48, 0x89, 0x47, 0x30]),
     (187, i187, [0x48, 0x8b, 0x46, 0x38]),
     (191, i191, [0x48, 0x89, 0x47, 0x38]),
     (195, i195, [0x48, 0x8b, 0x46, 0x40]),
     (199, i199, [0x48, 0x89, 0x47, 0x40]),
     (203, i203, [0x48, 0x8b, 0x46, 0x48]),
     (207, i207, [0x48, 0x89, 0x47, 0x48]),
     (211, i211, [0x4c, 0x89, 0x4f, 0x50]),
     (215, i215, [0x48, 0xc7, 0x47, 0x58, 0xc0, 0x00, 0x00, 0x00]),
     (223, zeroStatus, [0x31, 0xc0]),
     (225, i225, [0x48, 0x89, 0x47, 0x60]),
     (229, i229, [0x48, 0x89, 0x47, 0x68]),
     (233, i233, [0x48, 0x89, 0x47, 0x70]),
     (237, i237, [0x48, 0x89, 0x47, 0x78]),
     (241, i241, [0x48, 0x89, 0x87, 0x80, 0x00, 0x00, 0x00]),
     (248, i248, [0x48, 0x89, 0x87, 0x88, 0x00, 0x00, 0x00]),
     (255, i255, [0x48, 0x89, 0x87, 0x90, 0x00, 0x00, 0x00]),
     (262, i262, [0x48, 0x89, 0x87, 0x98, 0x00, 0x00, 0x00]),
     (269, i269, [0x48, 0x89, 0x87, 0xa0, 0x00, 0x00, 0x00]),
     (276, i276, [0x48, 0x89, 0x87, 0xa8, 0x00, 0x00, 0x00]),
     (283, i283, [0x48, 0x89, 0x87, 0xb0, 0x00, 0x00, 0x00]),
     (290, i290, [0x48, 0x89, 0x87, 0xb8, 0x00, 0x00, 0x00]),
     (297, returnInstr, [0xc3])]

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

private theorem i38Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i38 p) s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + addr (head p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i38,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i38Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i38 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + addr (head p))) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i38Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i45Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i45 p) s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + addr (head p+8)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i45Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i45 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rdi + addr (head p+8))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i45Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i52Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i52 p) s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdi + addr (head p+16)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i52Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i52 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rdi + addr (head p+16))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i52Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i133Step {s : Cpu} (h : s.ms = none) :
    X86.step i133 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i133,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i133Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i133 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 0)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i133Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i139Step {s : Cpu} (h : s.ms = none) :
    X86.step i139 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i139,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i139Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i139 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 8)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i139Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i147Step {s : Cpu} (h : s.ms = none) :
    X86.step i147 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i147,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i147Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i147 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i147Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i155Step {s : Cpu} (h : s.ms = none) :
    X86.step i155 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 24))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i155,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i155Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i155 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 24)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i155Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i163Step {s : Cpu} (h : s.ms = none) :
    X86.step i163 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 32))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i163,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i163Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i163 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 32)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i163Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i171Step {s : Cpu} (h : s.ms = none) :
    X86.step i171 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 40))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i171,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i171Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i171 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 40)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i171Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i179Step {s : Cpu} (h : s.ms = none) :
    X86.step i179 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i179,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i179Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i179 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 48)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i179Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i187Step {s : Cpu} (h : s.ms = none) :
    X86.step i187 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 56))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i187,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i187Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i187 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 56)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i187Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i195Step {s : Cpu} (h : s.ms = none) :
    X86.step i195 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 64))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i195,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i195Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i195 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 64)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i195Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i203Step {s : Cpu} (h : s.ms = none) :
    X86.step i203 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 72))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i203,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i203Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i203 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 72)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i203Step h.live]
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

private theorem i75Step {s : Cpu} (h : s.ms = none) :
    X86.step i75 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r10) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i75,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i75Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i75 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .r10) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i75Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i78Step {s : Cpu} (h : s.ms = none) :
    X86.step i78 s = ((s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rax) s.flags)).setReg .q .rdx (s.regs.get .rdx - s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i78,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i78Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i78 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rdx - s.regs.get .rax) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i78Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i96Step {s : Cpu} (h : s.ms = none) :
    X86.step i96 s = ((s.setFlags (Flags.add .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i96,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i96Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i96 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx + 1) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i96Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i110Step {s : Cpu} (h : s.ms = none) :
    X86.step i110 s = ((s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r11) s.flags)).setReg .q .r9 (s.regs.get .r9 - s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i110,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i110Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i110 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 - s.regs.get .r11) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i110Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i127Step {s : Cpu} (h : s.ms = none) :
    X86.step i127 s = ((s.setFlags (Flags.add .q (s.regs.get .rsi) (s.regs.get .rdi) s.flags)).setReg .q .rsi (s.regs.get .rsi + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i127,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i127Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i127 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.regs.get .rsi + s.regs.get .rdi) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i127Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i130Step {s : Cpu} (h : s.ms = none) :
    X86.step i130 s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .rax) s.flags)).setReg .q .rdi (s.regs.get .rdi + s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i130,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i130Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i130 s) :
    At e b (i+3) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + s.regs.get .rax) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i130Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i59Step {s : Cpu} (h : s.ms = none) :
    X86.step i59 s = (s.setReg .q .r10 (s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i59,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i59Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i59 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .rcx) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i59Step h.live]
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

private theorem i120Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i120 p) s = ((s.setFlags (Flags.add .q (s.regs.get .rsi) (s.mem.readSize .q (s.regs.get .rdi + addr (balRef p-16))) s.flags)).setReg .q .rsi (s.regs.get .rsi + s.mem.readSize .q (s.regs.get .rdi + addr (balRef p-16)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i120,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i120Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i120 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rsi = (s.regs.get .rsi + s.mem.readSize .q (s.regs.get .rdi + addr (balRef p-16))) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i120Step p h.live]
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
    step (i62 p) s =
    shiftReg s .shr .r10 (p.bits) (s.regs.get .r10 >>> (p.bits)) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (p.bits)) = p.bits := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (p.bits)) ≠ 0 := by cases p <;> decide
  rw [i62, step_shift_reg_nonzero .shr .q .r10 _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

theorem limitZF (s : Cpu) (p : Shape) (word : Val) :
    (shiftReg s .shr .r10 (p.bits) word).flags.zf = (word == 0) := by
  dsimp only [shiftReg, Flags.shiftFlags, Flags.fromResult, Value.isZero]
  rw [trunc_q]
private theorem i62Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i62 p) s) :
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
private theorem i68Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i68 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = s.regs.get .rcx * addr 192 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i68,step_imulr .q .r10 _ (some (addr 192)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i113Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i113 s) :
    At e b (i+7) mem ∧ b.regs.get .rsi = s.regs.get .rsi * addr 128 ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i113,step_imulr .q .rsi _ (some (addr 128)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i30Step {s : Cpu} (h : s.ms = none) :
    X86.step i30 s = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i30Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i30Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i81Step {s : Cpu} (h : s.ms = none) :
    X86.step i81 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (192) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i81,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i81Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i81 s) :
    At e b (i+7) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (192) s.flags)).flags := by
  rw [hb,i81Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump33 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 33 e.cpu.mem) (ht : t = step i33 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .a s.flags = decide P) :
    At e t (if P then 38 else 35) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 35 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (3) = e.base + addr 38 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (3)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨38,by rw [bodySize];cases shape a <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 38 else e.base+addr 35} := by
    rw [ht,i33,step_jcc .a _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump66 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 66 e.cpu.mem) (ht : t = step i66 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 90 else 68) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 68 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (22) = e.base + addr 90 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (22)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨90,by rw [bodySize];cases shape a <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 90 else e.base+addr 68} := by
    rw [ht,i66,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump88 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 88 e.cpu.mem) (ht : t = step i88 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 96 else 90) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 90 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (6) = e.base + addr 96 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (6)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨96,by rw [bodySize];cases shape a <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 96 else e.base+addr 90} := by
    rw [ht,i88,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i100Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i100 p) s = (s.writeMem .q (s.regs.get .rdi + addr (head p+8)) (s.regs.get .rcx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i100,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i107Step {s : Cpu} (h : s.ms = none) :
    X86.step i107 s = (s.writeMem .q (s.regs.get .r8 + addr 0) (s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i107,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i211Step {s : Cpu} (h : s.ms = none) :
    X86.step i211 s = (s.writeMem .q (s.regs.get .rdi + addr 80) (s.regs.get .r9)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i211,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i136Step {s : Cpu} (h : s.ms = none) :
    X86.step i136 s = (s.writeMem .q (s.regs.get .rdi + addr 0) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i136,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i143Step {s : Cpu} (h : s.ms = none) :
    X86.step i143 s = (s.writeMem .q (s.regs.get .rdi + addr 8) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i143,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i151Step {s : Cpu} (h : s.ms = none) :
    X86.step i151 s = (s.writeMem .q (s.regs.get .rdi + addr 16) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i151,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i159Step {s : Cpu} (h : s.ms = none) :
    X86.step i159 s = (s.writeMem .q (s.regs.get .rdi + addr 24) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i159,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i167Step {s : Cpu} (h : s.ms = none) :
    X86.step i167 s = (s.writeMem .q (s.regs.get .rdi + addr 32) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i167,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i175Step {s : Cpu} (h : s.ms = none) :
    X86.step i175 s = (s.writeMem .q (s.regs.get .rdi + addr 40) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i175,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i183Step {s : Cpu} (h : s.ms = none) :
    X86.step i183 s = (s.writeMem .q (s.regs.get .rdi + addr 48) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i183,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i191Step {s : Cpu} (h : s.ms = none) :
    X86.step i191 s = (s.writeMem .q (s.regs.get .rdi + addr 56) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i191,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i199Step {s : Cpu} (h : s.ms = none) :
    X86.step i199 s = (s.writeMem .q (s.regs.get .rdi + addr 64) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i199,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i207Step {s : Cpu} (h : s.ms = none) :
    X86.step i207 s = (s.writeMem .q (s.regs.get .rdi + addr 72) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i207,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i225Step {s : Cpu} (h : s.ms = none) :
    X86.step i225 s = (s.writeMem .q (s.regs.get .rdi + addr 96) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i225,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i229Step {s : Cpu} (h : s.ms = none) :
    X86.step i229 s = (s.writeMem .q (s.regs.get .rdi + addr 104) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i229,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i233Step {s : Cpu} (h : s.ms = none) :
    X86.step i233 s = (s.writeMem .q (s.regs.get .rdi + addr 112) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i233,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i237Step {s : Cpu} (h : s.ms = none) :
    X86.step i237 s = (s.writeMem .q (s.regs.get .rdi + addr 120) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i237,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i241Step {s : Cpu} (h : s.ms = none) :
    X86.step i241 s = (s.writeMem .q (s.regs.get .rdi + addr 128) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i241,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i248Step {s : Cpu} (h : s.ms = none) :
    X86.step i248 s = (s.writeMem .q (s.regs.get .rdi + addr 136) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i248,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i255Step {s : Cpu} (h : s.ms = none) :
    X86.step i255 s = (s.writeMem .q (s.regs.get .rdi + addr 144) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i255,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i262Step {s : Cpu} (h : s.ms = none) :
    X86.step i262 s = (s.writeMem .q (s.regs.get .rdi + addr 152) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i262,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i269Step {s : Cpu} (h : s.ms = none) :
    X86.step i269 s = (s.writeMem .q (s.regs.get .rdi + addr 160) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i269,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i276Step {s : Cpu} (h : s.ms = none) :
    X86.step i276 s = (s.writeMem .q (s.regs.get .rdi + addr 168) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i276,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i283Step {s : Cpu} (h : s.ms = none) :
    X86.step i283 s = (s.writeMem .q (s.regs.get .rdi + addr 176) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i283,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i290Step {s : Cpu} (h : s.ms = none) :
    X86.step i290 s = (s.writeMem .q (s.regs.get .rdi + addr 184) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i290,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i215Step {s : Cpu} (h : s.ms = none) :
    X86.step i215 s = (s.writeMem .q (s.regs.get .rdi + addr 88) 192).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i215,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i90Step {s : Cpu} (h : s.ms = none) :
    X86.step i90 s =
      (s.setReg .d .rax (1#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i90,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i90Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i90 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i90Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i35Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i35Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i35Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i223Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i223Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i223Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
def padLog (e : Env) : Log := (e.base+addr 223,zeroStatus) :: (e.base+addr 225,i225) :: (e.base+addr 229,i229) :: (e.base+addr 233,i233) :: (e.base+addr 237,i237) :: (e.base+addr 241,i241) :: (e.base+addr 248,i248) :: (e.base+addr 255,i255) :: (e.base+addr 262,i262) :: (e.base+addr 269,i269) :: (e.base+addr 276,i276) :: (e.base+addr 283,i283) :: (e.base+addr 290,i290) :: (e.base+addr 297,returnInstr) :: []
def payLog (e : Env) : Log := (e.base+addr 211,i211) :: (e.base+addr 215,i215) :: padLog e
def copyLog (e : Env) : Log := (e.base+addr 133,i133) :: (e.base+addr 136,i136) :: (e.base+addr 139,i139) :: (e.base+addr 143,i143) :: (e.base+addr 147,i147) :: (e.base+addr 151,i151) :: (e.base+addr 155,i155) :: (e.base+addr 159,i159) :: (e.base+addr 163,i163) :: (e.base+addr 167,i167) :: (e.base+addr 171,i171) :: (e.base+addr 175,i175) :: (e.base+addr 179,i179) :: (e.base+addr 183,i183) :: (e.base+addr 187,i187) :: (e.base+addr 191,i191) :: (e.base+addr 195,i195) :: (e.base+addr 199,i199) :: (e.base+addr 203,i203) :: (e.base+addr 207,i207) :: payLog e
def setupLog (e : Env) (a : Args) : Log := (e.base+addr 110,i110) :: (e.base+addr 113,i113) :: (e.base+addr 120,(i120 (shape a))) :: (e.base+addr 127,i127) :: (e.base+addr 130,i130) :: copyLog e
def commitLog (e : Env) (a : Args) : Log := (e.base+addr 96,i96) :: (e.base+addr 100,(i100 (shape a))) :: (e.base+addr 107,i107) :: setupLog e a
def missLog (e : Env) : Log := (e.base+addr 90,i90) :: (e.base+addr 95,returnInstr) :: []
def roomLog (e : Env) (a : Args) : Log := (e.base+addr 68,i68) :: (e.base+addr 75,i75) :: (e.base+addr 78,i78) :: (e.base+addr 81,i81) :: (e.base+addr 88,i88) ::
  (if 192 ≤ room a then commitLog e a else missLog e)
def capLog (e : Env) (a : Args) : Log := (e.base+addr 38,(i38 (shape a))) :: (e.base+addr 45,(i45 (shape a))) :: (e.base+addr 52,(i52 (shape a))) :: (e.base+addr 59,i59) :: (e.base+addr 62,(i62 (shape a))) :: (e.base+addr 66,i66) ::
  (if a.count >>> (shape a).bits ≠ 0 then missLog e else roomLog e a)
def doneLog (e : Env) : Log := (e.base+addr 35,zeroStatus) :: (e.base+addr 37,returnInstr) :: []
def trace (e : Env) (_ : Memory) (a : Args) : Log := (e.base+addr 0,i0) :: (e.base+addr 3,(i3 (shape a))) :: (e.base+addr 10,i10) :: (e.base+addr 13,i13) :: (e.base+addr 17,i17) :: (e.base+addr 20,i20) :: (e.base+addr 30,i30) :: (e.base+addr 33,i33) ::
  (if threshold < a.balance then capLog e a else doneLog e)
def padData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (dst a+8*12),8⟩ :: ⟨true,addr (dst a+8*13),8⟩ :: ⟨true,addr (dst a+8*14),8⟩ :: ⟨true,addr (dst a+8*15),8⟩ :: ⟨true,addr (dst a+8*16),8⟩ :: ⟨true,addr (dst a+8*17),8⟩ :: ⟨true,addr (dst a+8*18),8⟩ :: ⟨true,addr (dst a+8*19),8⟩ :: ⟨true,addr (dst a+8*20),8⟩ :: ⟨true,addr (dst a+8*21),8⟩ :: ⟨true,addr (dst a+8*22),8⟩ :: ⟨true,addr (dst a+8*23),8⟩ :: returnData e
def payData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (dst a+8*10),8⟩ :: ⟨true,addr (dst a+8*11),8⟩ :: padData e a
def copyData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (src a+8*0),8⟩ :: ⟨true,addr (dst a+8*0),8⟩ :: ⟨false,addr (src a+8*1),8⟩ :: ⟨true,addr (dst a+8*1),8⟩ :: ⟨false,addr (src a+8*2),8⟩ :: ⟨true,addr (dst a+8*2),8⟩ :: ⟨false,addr (src a+8*3),8⟩ :: ⟨true,addr (dst a+8*3),8⟩ :: ⟨false,addr (src a+8*4),8⟩ :: ⟨true,addr (dst a+8*4),8⟩ :: ⟨false,addr (src a+8*5),8⟩ :: ⟨true,addr (dst a+8*5),8⟩ :: ⟨false,addr (src a+8*6),8⟩ :: ⟨true,addr (dst a+8*6),8⟩ :: ⟨false,addr (src a+8*7),8⟩ :: ⟨true,addr (dst a+8*7),8⟩ :: ⟨false,addr (src a+8*8),8⟩ :: ⟨true,addr (dst a+8*8),8⟩ :: ⟨false,addr (src a+8*9),8⟩ :: ⟨true,addr (dst a+8*9),8⟩ :: payData e a
def setupData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (valRef a),8⟩ :: copyData e a
def commitData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (base a+8),8⟩ :: ⟨true,addr (cell a),8⟩ :: setupData e a
def roomData (e : Env) (a : Args) := if 192 ≤ room a then commitData e a else returnData e
def capData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (base a),8⟩ :: ⟨false,addr (base a+8),8⟩ :: ⟨false,addr (base a+16),8⟩ ::
  (if a.count >>> (shape a).bits ≠ 0 then returnData e else roomData e a)
def accesses (e : Env) (_ : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.index,8⟩ :: ⟨false,addr (header a),8⟩ :: ⟨false,addr (cell a),8⟩ ::
  (if threshold < a.balance then capData e a else returnData e)

private theorem pad {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s223 : Cpu) (H223 : At e s223 223 s223.mem)
    (dest : s223.regs.get .rdi = addr (dst a))
    (ok : Good a) (img223 : bytesLoaded (imageBytes (shape a)) e.base s223.mem)
    (pref : Filled m a 12 s223.mem.read)
    : Runs e m a s223 (padLog e) (padData e a) := by
  have hb := he.bounds
  have hd := he.space ok
  obtain ⟨s225,eq223⟩ : ∃ t, t = step zeroStatus s223 := ⟨_,rfl⟩
  obtain ⟨H225,set223,keep223⟩ := i223Write H223 eq223
  have img225 : bytesLoaded (imageBytes (shape a)) e.base s225.mem := by rw [H225.memory];exact img223
  obtain ⟨s229,eq225⟩ : ∃ t, t = step i225 s225 := ⟨_,rfl⟩
  have loc225 : s225.regs.get .rdi + addr (96) = addr (dst a+8*12) := by rw [keep223 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs225 : accessOf i225 s225 = [⟨true,addr (dst a+8*12),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i225,Ea.addr,Ea.offset] <;> simpa [addr] using loc225
  have val225 : s225.regs.get .rax = addr (0) := by rw [set223] <;> rfl
  have regs225 : s229.regs = s225.regs := by rw [eq225,i225Step H225.live];rfl
  have H229 : At e s229 229 s229.mem := by
    rw [eq225,i225Step H225.live]
    exact ⟨H225.live,by rw [Cpu.setRip_rip,H225.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H225.regs,H225.direction,H225.fp⟩
  have mem225 : s229.mem = s225.mem.writeSize .q (addr (dst a+8*12)) (addr (0)) := by
    rw [eq225,i225Step H225.live,loc225,val225] <;> rfl
  obtain ⟨img229,w225⟩ := write ha img225 (dst a+8*12) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 12) (by decide) h)
  rw [← mem225] at img229 w225
  rw [H225.memory] at w225
  have p13 := pref.next he ok (by decide) w225
  obtain ⟨s233,eq229⟩ : ∃ t, t = step i229 s229 := ⟨_,rfl⟩
  have loc229 : s229.regs.get .rdi + addr (104) = addr (dst a+8*13) := by rw [regs225,keep223 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs229 : accessOf i229 s229 = [⟨true,addr (dst a+8*13),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i229,Ea.addr,Ea.offset] <;> simpa [addr] using loc229
  have val229 : s229.regs.get .rax = addr (0) := by rw [regs225,set223] <;> rfl
  have regs229 : s233.regs = s229.regs := by rw [eq229,i229Step H229.live];rfl
  have H233 : At e s233 233 s233.mem := by
    rw [eq229,i229Step H229.live]
    exact ⟨H229.live,by rw [Cpu.setRip_rip,H229.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H229.regs,H229.direction,H229.fp⟩
  have mem229 : s233.mem = s229.mem.writeSize .q (addr (dst a+8*13)) (addr (0)) := by
    rw [eq229,i229Step H229.live,loc229,val229] <;> rfl
  obtain ⟨img233,w229⟩ := write ha img229 (dst a+8*13) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 13) (by decide) h)
  rw [← mem229] at img233 w229
  have p14 := p13.next he ok (by decide) w229
  obtain ⟨s237,eq233⟩ : ∃ t, t = step i233 s233 := ⟨_,rfl⟩
  have loc233 : s233.regs.get .rdi + addr (112) = addr (dst a+8*14) := by rw [regs229,regs225,keep223 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs233 : accessOf i233 s233 = [⟨true,addr (dst a+8*14),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i233,Ea.addr,Ea.offset] <;> simpa [addr] using loc233
  have val233 : s233.regs.get .rax = addr (0) := by rw [regs229,regs225,set223] <;> rfl
  have regs233 : s237.regs = s233.regs := by rw [eq233,i233Step H233.live];rfl
  have H237 : At e s237 237 s237.mem := by
    rw [eq233,i233Step H233.live]
    exact ⟨H233.live,by rw [Cpu.setRip_rip,H233.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H233.regs,H233.direction,H233.fp⟩
  have mem233 : s237.mem = s233.mem.writeSize .q (addr (dst a+8*14)) (addr (0)) := by
    rw [eq233,i233Step H233.live,loc233,val233] <;> rfl
  obtain ⟨img237,w233⟩ := write ha img233 (dst a+8*14) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 14) (by decide) h)
  rw [← mem233] at img237 w233
  have p15 := p14.next he ok (by decide) w233
  obtain ⟨s241,eq237⟩ : ∃ t, t = step i237 s237 := ⟨_,rfl⟩
  have loc237 : s237.regs.get .rdi + addr (120) = addr (dst a+8*15) := by rw [regs233,regs229,regs225,keep223 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs237 : accessOf i237 s237 = [⟨true,addr (dst a+8*15),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i237,Ea.addr,Ea.offset] <;> simpa [addr] using loc237
  have val237 : s237.regs.get .rax = addr (0) := by rw [regs233,regs229,regs225,set223] <;> rfl
  have regs237 : s241.regs = s237.regs := by rw [eq237,i237Step H237.live];rfl
  have H241 : At e s241 241 s241.mem := by
    rw [eq237,i237Step H237.live]
    exact ⟨H237.live,by rw [Cpu.setRip_rip,H237.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H237.regs,H237.direction,H237.fp⟩
  have mem237 : s241.mem = s237.mem.writeSize .q (addr (dst a+8*15)) (addr (0)) := by
    rw [eq237,i237Step H237.live,loc237,val237] <;> rfl
  obtain ⟨img241,w237⟩ := write ha img237 (dst a+8*15) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 15) (by decide) h)
  rw [← mem237] at img241 w237
  have p16 := p15.next he ok (by decide) w237
  obtain ⟨s248,eq241⟩ : ∃ t, t = step i241 s241 := ⟨_,rfl⟩
  have loc241 : s241.regs.get .rdi + addr (128) = addr (dst a+8*16) := by rw [regs237,regs233,regs229,regs225,keep223 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs241 : accessOf i241 s241 = [⟨true,addr (dst a+8*16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i241,Ea.addr,Ea.offset] <;> simpa [addr] using loc241
  have val241 : s241.regs.get .rax = addr (0) := by rw [regs237,regs233,regs229,regs225,set223] <;> rfl
  have regs241 : s248.regs = s241.regs := by rw [eq241,i241Step H241.live];rfl
  have H248 : At e s248 248 s248.mem := by
    rw [eq241,i241Step H241.live]
    exact ⟨H241.live,by rw [Cpu.setRip_rip,H241.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H241.regs,H241.direction,H241.fp⟩
  have mem241 : s248.mem = s241.mem.writeSize .q (addr (dst a+8*16)) (addr (0)) := by
    rw [eq241,i241Step H241.live,loc241,val241] <;> rfl
  obtain ⟨img248,w241⟩ := write ha img241 (dst a+8*16) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 16) (by decide) h)
  rw [← mem241] at img248 w241
  have p17 := p16.next he ok (by decide) w241
  obtain ⟨s255,eq248⟩ : ∃ t, t = step i248 s248 := ⟨_,rfl⟩
  have loc248 : s248.regs.get .rdi + addr (136) = addr (dst a+8*17) := by rw [regs241,regs237,regs233,regs229,regs225,keep223 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs248 : accessOf i248 s248 = [⟨true,addr (dst a+8*17),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i248,Ea.addr,Ea.offset] <;> simpa [addr] using loc248
  have val248 : s248.regs.get .rax = addr (0) := by rw [regs241,regs237,regs233,regs229,regs225,set223] <;> rfl
  have regs248 : s255.regs = s248.regs := by rw [eq248,i248Step H248.live];rfl
  have H255 : At e s255 255 s255.mem := by
    rw [eq248,i248Step H248.live]
    exact ⟨H248.live,by rw [Cpu.setRip_rip,H248.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H248.regs,H248.direction,H248.fp⟩
  have mem248 : s255.mem = s248.mem.writeSize .q (addr (dst a+8*17)) (addr (0)) := by
    rw [eq248,i248Step H248.live,loc248,val248] <;> rfl
  obtain ⟨img255,w248⟩ := write ha img248 (dst a+8*17) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 17) (by decide) h)
  rw [← mem248] at img255 w248
  have p18 := p17.next he ok (by decide) w248
  obtain ⟨s262,eq255⟩ : ∃ t, t = step i255 s255 := ⟨_,rfl⟩
  have loc255 : s255.regs.get .rdi + addr (144) = addr (dst a+8*18) := by rw [regs248,regs241,regs237,regs233,regs229,regs225,keep223 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs255 : accessOf i255 s255 = [⟨true,addr (dst a+8*18),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i255,Ea.addr,Ea.offset] <;> simpa [addr] using loc255
  have val255 : s255.regs.get .rax = addr (0) := by rw [regs248,regs241,regs237,regs233,regs229,regs225,set223] <;> rfl
  have regs255 : s262.regs = s255.regs := by rw [eq255,i255Step H255.live];rfl
  have H262 : At e s262 262 s262.mem := by
    rw [eq255,i255Step H255.live]
    exact ⟨H255.live,by rw [Cpu.setRip_rip,H255.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H255.regs,H255.direction,H255.fp⟩
  have mem255 : s262.mem = s255.mem.writeSize .q (addr (dst a+8*18)) (addr (0)) := by
    rw [eq255,i255Step H255.live,loc255,val255] <;> rfl
  obtain ⟨img262,w255⟩ := write ha img255 (dst a+8*18) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 18) (by decide) h)
  rw [← mem255] at img262 w255
  have p19 := p18.next he ok (by decide) w255
  obtain ⟨s269,eq262⟩ : ∃ t, t = step i262 s262 := ⟨_,rfl⟩
  have loc262 : s262.regs.get .rdi + addr (152) = addr (dst a+8*19) := by rw [regs255,regs248,regs241,regs237,regs233,regs229,regs225,keep223 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs262 : accessOf i262 s262 = [⟨true,addr (dst a+8*19),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i262,Ea.addr,Ea.offset] <;> simpa [addr] using loc262
  have val262 : s262.regs.get .rax = addr (0) := by rw [regs255,regs248,regs241,regs237,regs233,regs229,regs225,set223] <;> rfl
  have regs262 : s269.regs = s262.regs := by rw [eq262,i262Step H262.live];rfl
  have H269 : At e s269 269 s269.mem := by
    rw [eq262,i262Step H262.live]
    exact ⟨H262.live,by rw [Cpu.setRip_rip,H262.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H262.regs,H262.direction,H262.fp⟩
  have mem262 : s269.mem = s262.mem.writeSize .q (addr (dst a+8*19)) (addr (0)) := by
    rw [eq262,i262Step H262.live,loc262,val262] <;> rfl
  obtain ⟨img269,w262⟩ := write ha img262 (dst a+8*19) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 19) (by decide) h)
  rw [← mem262] at img269 w262
  have p20 := p19.next he ok (by decide) w262
  obtain ⟨s276,eq269⟩ : ∃ t, t = step i269 s269 := ⟨_,rfl⟩
  have loc269 : s269.regs.get .rdi + addr (160) = addr (dst a+8*20) := by rw [regs262,regs255,regs248,regs241,regs237,regs233,regs229,regs225,keep223 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs269 : accessOf i269 s269 = [⟨true,addr (dst a+8*20),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i269,Ea.addr,Ea.offset] <;> simpa [addr] using loc269
  have val269 : s269.regs.get .rax = addr (0) := by rw [regs262,regs255,regs248,regs241,regs237,regs233,regs229,regs225,set223] <;> rfl
  have regs269 : s276.regs = s269.regs := by rw [eq269,i269Step H269.live];rfl
  have H276 : At e s276 276 s276.mem := by
    rw [eq269,i269Step H269.live]
    exact ⟨H269.live,by rw [Cpu.setRip_rip,H269.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H269.regs,H269.direction,H269.fp⟩
  have mem269 : s276.mem = s269.mem.writeSize .q (addr (dst a+8*20)) (addr (0)) := by
    rw [eq269,i269Step H269.live,loc269,val269] <;> rfl
  obtain ⟨img276,w269⟩ := write ha img269 (dst a+8*20) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 20) (by decide) h)
  rw [← mem269] at img276 w269
  have p21 := p20.next he ok (by decide) w269
  obtain ⟨s283,eq276⟩ : ∃ t, t = step i276 s276 := ⟨_,rfl⟩
  have loc276 : s276.regs.get .rdi + addr (168) = addr (dst a+8*21) := by rw [regs269,regs262,regs255,regs248,regs241,regs237,regs233,regs229,regs225,keep223 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs276 : accessOf i276 s276 = [⟨true,addr (dst a+8*21),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i276,Ea.addr,Ea.offset] <;> simpa [addr] using loc276
  have val276 : s276.regs.get .rax = addr (0) := by rw [regs269,regs262,regs255,regs248,regs241,regs237,regs233,regs229,regs225,set223] <;> rfl
  have regs276 : s283.regs = s276.regs := by rw [eq276,i276Step H276.live];rfl
  have H283 : At e s283 283 s283.mem := by
    rw [eq276,i276Step H276.live]
    exact ⟨H276.live,by rw [Cpu.setRip_rip,H276.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H276.regs,H276.direction,H276.fp⟩
  have mem276 : s283.mem = s276.mem.writeSize .q (addr (dst a+8*21)) (addr (0)) := by
    rw [eq276,i276Step H276.live,loc276,val276] <;> rfl
  obtain ⟨img283,w276⟩ := write ha img276 (dst a+8*21) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 21) (by decide) h)
  rw [← mem276] at img283 w276
  have p22 := p21.next he ok (by decide) w276
  obtain ⟨s290,eq283⟩ : ∃ t, t = step i283 s283 := ⟨_,rfl⟩
  have loc283 : s283.regs.get .rdi + addr (176) = addr (dst a+8*22) := by rw [regs276,regs269,regs262,regs255,regs248,regs241,regs237,regs233,regs229,regs225,keep223 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs283 : accessOf i283 s283 = [⟨true,addr (dst a+8*22),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i283,Ea.addr,Ea.offset] <;> simpa [addr] using loc283
  have val283 : s283.regs.get .rax = addr (0) := by rw [regs276,regs269,regs262,regs255,regs248,regs241,regs237,regs233,regs229,regs225,set223] <;> rfl
  have regs283 : s290.regs = s283.regs := by rw [eq283,i283Step H283.live];rfl
  have H290 : At e s290 290 s290.mem := by
    rw [eq283,i283Step H283.live]
    exact ⟨H283.live,by rw [Cpu.setRip_rip,H283.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H283.regs,H283.direction,H283.fp⟩
  have mem283 : s290.mem = s283.mem.writeSize .q (addr (dst a+8*22)) (addr (0)) := by
    rw [eq283,i283Step H283.live,loc283,val283] <;> rfl
  obtain ⟨img290,w283⟩ := write ha img283 (dst a+8*22) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 22) (by decide) h)
  rw [← mem283] at img290 w283
  have p23 := p22.next he ok (by decide) w283
  obtain ⟨s297,eq290⟩ : ∃ t, t = step i290 s290 := ⟨_,rfl⟩
  have loc290 : s290.regs.get .rdi + addr (184) = addr (dst a+8*23) := by rw [regs283,regs276,regs269,regs262,regs255,regs248,regs241,regs237,regs233,regs229,regs225,keep223 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs290 : accessOf i290 s290 = [⟨true,addr (dst a+8*23),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i290,Ea.addr,Ea.offset] <;> simpa [addr] using loc290
  have val290 : s290.regs.get .rax = addr (0) := by rw [regs283,regs276,regs269,regs262,regs255,regs248,regs241,regs237,regs233,regs229,regs225,set223] <;> rfl
  have regs290 : s297.regs = s290.regs := by rw [eq290,i290Step H290.live];rfl
  have H297 : At e s297 297 s297.mem := by
    rw [eq290,i290Step H290.live]
    exact ⟨H290.live,by rw [Cpu.setRip_rip,H290.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H290.regs,H290.direction,H290.fp⟩
  have mem290 : s297.mem = s290.mem.writeSize .q (addr (dst a+8*23)) (addr (0)) := by
    rw [eq290,i290Step H290.live,loc290,val290] <;> rfl
  obtain ⟨img297,w290⟩ := write ha img290 (dst a+8*23) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 23) (by decide) h)
  rw [← mem290] at img297 w290
  have p24 := p23.next he ok (by decide) w290
  have post : Post m a (s297.regs.get .rax).toNat s297.mem.read := by
    rw [regs290,regs283,regs276,regs269,regs262,regs255,regs248,regs241,regs237,regs233,regs229,regs225,set223]
    exact p24.finish he ok
  have rest := done he ha 297 (by cases shape a <;> rfl) (by cases shape a <;> decide) s297 H297 img297 post
  have run290 := prepend ha H290 img290 (op := i290) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq290 rfl rfl rfl obs290 rest
  have run283 := prepend ha H283 img283 (op := i283) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq283 rfl rfl rfl obs283 run290
  have run276 := prepend ha H276 img276 (op := i276) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq276 rfl rfl rfl obs276 run283
  have run269 := prepend ha H269 img269 (op := i269) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq269 rfl rfl rfl obs269 run276
  have run262 := prepend ha H262 img262 (op := i262) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq262 rfl rfl rfl obs262 run269
  have run255 := prepend ha H255 img255 (op := i255) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq255 rfl rfl rfl obs255 run262
  have run248 := prepend ha H248 img248 (op := i248) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq248 rfl rfl rfl obs248 run255
  have run241 := prepend ha H241 img241 (op := i241) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq241 rfl rfl rfl obs241 run248
  have run237 := prepend ha H237 img237 (op := i237) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq237 rfl rfl rfl obs237 run241
  have run233 := prepend ha H233 img233 (op := i233) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq233 rfl rfl rfl obs233 run237
  have run229 := prepend ha H229 img229 (op := i229) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq229 rfl rfl rfl obs229 run233
  have run225 := prepend ha H225 img225 (op := i225) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq225 rfl rfl rfl obs225 run229
  have run223 := prepend ha H223 img223 (op := zeroStatus) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq223 rfl rfl rfl (items := []) rfl run225
  exact run223

private theorem pay {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s211 : Cpu) (H211 : At e s211 211 s211.mem)
    (dest : s211.regs.get .rdi = addr (dst a))
    (excess : s211.regs.get .r9 = addr (a.balance-threshold))
    (ok : Good a) (img211 : bytesLoaded (imageBytes (shape a)) e.base s211.mem)
    (pref : Filled m a 10 s211.mem.read)
    : Runs e m a s211 (payLog e) (payData e a) := by
  have hb := he.bounds
  have hd := he.space ok
  obtain ⟨s215,eq211⟩ : ∃ t, t = step i211 s211 := ⟨_,rfl⟩
  have loc211 : s211.regs.get .rdi + addr (80) = addr (dst a+8*10) := by rw [dest,← BitVec.ofNat_add] <;> rfl
  have obs211 : accessOf i211 s211 = [⟨true,addr (dst a+8*10),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i211,Ea.addr,Ea.offset] <;> simpa [addr] using loc211
  have val211 : s211.regs.get .r9 = addr (a.balance-threshold) := by exact excess
  have regs211 : s215.regs = s211.regs := by rw [eq211,i211Step H211.live];rfl
  have H215 : At e s215 215 s215.mem := by
    rw [eq211,i211Step H211.live]
    exact ⟨H211.live,by rw [Cpu.setRip_rip,H211.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H211.regs,H211.direction,H211.fp⟩
  have mem211 : s215.mem = s211.mem.writeSize .q (addr (dst a+8*10)) (addr (a.balance-threshold)) := by
    rw [eq211,i211Step H211.live,loc211,val211] <;> rfl
  obtain ⟨img215,w211⟩ := write ha img211 (dst a+8*10) (a.balance-threshold) (by unfold Fits;omega)
    (by omega) (fun _ h => ok.data (i := 10) (by decide) h)
  rw [← mem211] at img215 w211
  have p11 : Filled m a 11 s215.mem.read := by apply pref.next he ok (by decide);rw [show word m a 10 = a.balance-threshold by simp [word]];exact w211
  obtain ⟨s223,eq215⟩ : ∃ t, t = step i215 s215 := ⟨_,rfl⟩
  have loc215 : s215.regs.get .rdi + addr (88) = addr (dst a+8*11) := by rw [regs211,dest,← BitVec.ofNat_add] <;> rfl
  have obs215 : accessOf i215 s215 = [⟨true,addr (dst a+8*11),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i215,Ea.addr,Ea.offset] <;> simpa [addr] using loc215

  have regs215 : s223.regs = s215.regs := by rw [eq215,i215Step H215.live];rfl
  have H223 : At e s223 223 s223.mem := by
    rw [eq215,i215Step H215.live]
    exact ⟨H215.live,by rw [Cpu.setRip_rip,H215.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H215.regs,H215.direction,H215.fp⟩
  have mem215 : s223.mem = s215.mem.writeSize .q (addr (dst a+8*11)) (addr (192)) := by
    rw [eq215,i215Step H215.live,loc215] <;> rfl
  obtain ⟨img223,w215⟩ := write ha img215 (dst a+8*11) (192) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.data (i := 11) (by decide) h)
  rw [← mem215] at img223 w215
  have p12 : Filled m a 12 s223.mem.read := by apply p11.next he ok (by decide);rw [show word m a 11 = 192 by simp [word]];exact w215
  have rest := pad he ha _ H223 (by rw [regs215,regs211,dest]) ok img223 p12
  have run215 := prepend ha H215 img215 (op := i215) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq215 rfl rfl rfl obs215 rest
  have run211 := prepend ha H211 img211 (op := i211) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq211 rfl rfl rfl obs211 run215
  exact run211

private theorem copy {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s133 : Cpu) (H133 : At e s133 133 s133.mem)
    (source : s133.regs.get .rsi = addr (src a))
    (dest : s133.regs.get .rdi = addr (dst a))
    (excess : s133.regs.get .r9 = addr (a.balance-threshold))
    (ok : Good a) (img133 : bytesLoaded (imageBytes (shape a)) e.base s133.mem)
    (pref : Filled m a 0 s133.mem.read)
    : Runs e m a s133 (copyLog e) (copyData e a) := by
  have hb := he.bounds
  have hd := he.space ok
  obtain ⟨s136,eq133⟩ : ∃ t, t = step i133 s133 := ⟨_,rfl⟩
  obtain ⟨H136,set133,keep133⟩ := i133Write H133 eq133
  have img136 : bytesLoaded (imageBytes (shape a)) e.base s136.mem := by rw [H136.memory];exact img133
  have loc133 : s133.regs.get .rsi + addr 0 = addr (src a+8*0) := by
    rw [source,← BitVec.ofNat_add] <;> rfl
  have obs133 : accessOf i133 s133 = [⟨false,addr (src a+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i133,Ea.addr,Ea.offset] <;> simpa [addr] using loc133
  obtain ⟨s139,eq136⟩ : ∃ t, t = step i136 s136 := ⟨_,rfl⟩
  have loc136 : s136.regs.get .rdi + addr (0) = addr (dst a+8*0) := by rw [keep133 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs136 : accessOf i136 s136 = [⟨true,addr (dst a+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i136,Ea.addr,Ea.offset] <;> simpa [addr] using loc136
  have val136 : s136.regs.get .rax = addr (u64At s133.mem.read (src a+8*0)) := by rw [set133,loc133,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs136 : s139.regs = s136.regs := by rw [eq136,i136Step H136.live];rfl
  have H139 : At e s139 139 s139.mem := by
    rw [eq136,i136Step H136.live]
    exact ⟨H136.live,by rw [Cpu.setRip_rip,H136.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H136.regs,H136.direction,H136.fp⟩
  have mem136 : s139.mem = s136.mem.writeSize .q (addr (dst a+8*0)) (addr (u64At s133.mem.read (src a+8*0))) := by
    rw [eq136,i136Step H136.live,loc136,val136] <;> rfl
  obtain ⟨img139,w136⟩ := write ha img136 (dst a+8*0) (u64At s133.mem.read (src a+8*0)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => ok.data (i := 0) (by decide) h)
  rw [← mem136] at img139 w136
  rw [H136.memory] at w136
  have p1 := pref.copy he ok (by decide) w136
  obtain ⟨s143,eq139⟩ : ∃ t, t = step i139 s139 := ⟨_,rfl⟩
  obtain ⟨H143,set139,keep139⟩ := i139Write H139 eq139
  have img143 : bytesLoaded (imageBytes (shape a)) e.base s143.mem := by rw [H143.memory];exact img139
  have loc139 : s139.regs.get .rsi + addr 8 = addr (src a+8*1) := by
    rw [regs136,keep133 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs139 : accessOf i139 s139 = [⟨false,addr (src a+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i139,Ea.addr,Ea.offset] <;> simpa [addr] using loc139
  obtain ⟨s147,eq143⟩ : ∃ t, t = step i143 s143 := ⟨_,rfl⟩
  have loc143 : s143.regs.get .rdi + addr (8) = addr (dst a+8*1) := by rw [keep139 .rdi (by decide),regs136,keep133 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs143 : accessOf i143 s143 = [⟨true,addr (dst a+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i143,Ea.addr,Ea.offset] <;> simpa [addr] using loc143
  have val143 : s143.regs.get .rax = addr (u64At s139.mem.read (src a+8*1)) := by rw [set139,loc139,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs143 : s147.regs = s143.regs := by rw [eq143,i143Step H143.live];rfl
  have H147 : At e s147 147 s147.mem := by
    rw [eq143,i143Step H143.live]
    exact ⟨H143.live,by rw [Cpu.setRip_rip,H143.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H143.regs,H143.direction,H143.fp⟩
  have mem143 : s147.mem = s143.mem.writeSize .q (addr (dst a+8*1)) (addr (u64At s139.mem.read (src a+8*1))) := by
    rw [eq143,i143Step H143.live,loc143,val143] <;> rfl
  obtain ⟨img147,w143⟩ := write ha img143 (dst a+8*1) (u64At s139.mem.read (src a+8*1)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => ok.data (i := 1) (by decide) h)
  rw [← mem143] at img147 w143
  rw [H143.memory] at w143
  have p2 := p1.copy he ok (by decide) w143
  obtain ⟨s151,eq147⟩ : ∃ t, t = step i147 s147 := ⟨_,rfl⟩
  obtain ⟨H151,set147,keep147⟩ := i147Write H147 eq147
  have img151 : bytesLoaded (imageBytes (shape a)) e.base s151.mem := by rw [H151.memory];exact img147
  have loc147 : s147.regs.get .rsi + addr 16 = addr (src a+8*2) := by
    rw [regs143,keep139 .rsi (by decide),regs136,keep133 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs147 : accessOf i147 s147 = [⟨false,addr (src a+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i147,Ea.addr,Ea.offset] <;> simpa [addr] using loc147
  obtain ⟨s155,eq151⟩ : ∃ t, t = step i151 s151 := ⟨_,rfl⟩
  have loc151 : s151.regs.get .rdi + addr (16) = addr (dst a+8*2) := by rw [keep147 .rdi (by decide),regs143,keep139 .rdi (by decide),regs136,keep133 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs151 : accessOf i151 s151 = [⟨true,addr (dst a+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i151,Ea.addr,Ea.offset] <;> simpa [addr] using loc151
  have val151 : s151.regs.get .rax = addr (u64At s147.mem.read (src a+8*2)) := by rw [set147,loc147,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs151 : s155.regs = s151.regs := by rw [eq151,i151Step H151.live];rfl
  have H155 : At e s155 155 s155.mem := by
    rw [eq151,i151Step H151.live]
    exact ⟨H151.live,by rw [Cpu.setRip_rip,H151.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H151.regs,H151.direction,H151.fp⟩
  have mem151 : s155.mem = s151.mem.writeSize .q (addr (dst a+8*2)) (addr (u64At s147.mem.read (src a+8*2))) := by
    rw [eq151,i151Step H151.live,loc151,val151] <;> rfl
  obtain ⟨img155,w151⟩ := write ha img151 (dst a+8*2) (u64At s147.mem.read (src a+8*2)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => ok.data (i := 2) (by decide) h)
  rw [← mem151] at img155 w151
  rw [H151.memory] at w151
  have p3 := p2.copy he ok (by decide) w151
  obtain ⟨s159,eq155⟩ : ∃ t, t = step i155 s155 := ⟨_,rfl⟩
  obtain ⟨H159,set155,keep155⟩ := i155Write H155 eq155
  have img159 : bytesLoaded (imageBytes (shape a)) e.base s159.mem := by rw [H159.memory];exact img155
  have loc155 : s155.regs.get .rsi + addr 24 = addr (src a+8*3) := by
    rw [regs151,keep147 .rsi (by decide),regs143,keep139 .rsi (by decide),regs136,keep133 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs155 : accessOf i155 s155 = [⟨false,addr (src a+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i155,Ea.addr,Ea.offset] <;> simpa [addr] using loc155
  obtain ⟨s163,eq159⟩ : ∃ t, t = step i159 s159 := ⟨_,rfl⟩
  have loc159 : s159.regs.get .rdi + addr (24) = addr (dst a+8*3) := by rw [keep155 .rdi (by decide),regs151,keep147 .rdi (by decide),regs143,keep139 .rdi (by decide),regs136,keep133 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs159 : accessOf i159 s159 = [⟨true,addr (dst a+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i159,Ea.addr,Ea.offset] <;> simpa [addr] using loc159
  have val159 : s159.regs.get .rax = addr (u64At s155.mem.read (src a+8*3)) := by rw [set155,loc155,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs159 : s163.regs = s159.regs := by rw [eq159,i159Step H159.live];rfl
  have H163 : At e s163 163 s163.mem := by
    rw [eq159,i159Step H159.live]
    exact ⟨H159.live,by rw [Cpu.setRip_rip,H159.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H159.regs,H159.direction,H159.fp⟩
  have mem159 : s163.mem = s159.mem.writeSize .q (addr (dst a+8*3)) (addr (u64At s155.mem.read (src a+8*3))) := by
    rw [eq159,i159Step H159.live,loc159,val159] <;> rfl
  obtain ⟨img163,w159⟩ := write ha img159 (dst a+8*3) (u64At s155.mem.read (src a+8*3)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => ok.data (i := 3) (by decide) h)
  rw [← mem159] at img163 w159
  rw [H159.memory] at w159
  have p4 := p3.copy he ok (by decide) w159
  obtain ⟨s167,eq163⟩ : ∃ t, t = step i163 s163 := ⟨_,rfl⟩
  obtain ⟨H167,set163,keep163⟩ := i163Write H163 eq163
  have img167 : bytesLoaded (imageBytes (shape a)) e.base s167.mem := by rw [H167.memory];exact img163
  have loc163 : s163.regs.get .rsi + addr 32 = addr (src a+8*4) := by
    rw [regs159,keep155 .rsi (by decide),regs151,keep147 .rsi (by decide),regs143,keep139 .rsi (by decide),regs136,keep133 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs163 : accessOf i163 s163 = [⟨false,addr (src a+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i163,Ea.addr,Ea.offset] <;> simpa [addr] using loc163
  obtain ⟨s171,eq167⟩ : ∃ t, t = step i167 s167 := ⟨_,rfl⟩
  have loc167 : s167.regs.get .rdi + addr (32) = addr (dst a+8*4) := by rw [keep163 .rdi (by decide),regs159,keep155 .rdi (by decide),regs151,keep147 .rdi (by decide),regs143,keep139 .rdi (by decide),regs136,keep133 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs167 : accessOf i167 s167 = [⟨true,addr (dst a+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i167,Ea.addr,Ea.offset] <;> simpa [addr] using loc167
  have val167 : s167.regs.get .rax = addr (u64At s163.mem.read (src a+8*4)) := by rw [set163,loc163,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs167 : s171.regs = s167.regs := by rw [eq167,i167Step H167.live];rfl
  have H171 : At e s171 171 s171.mem := by
    rw [eq167,i167Step H167.live]
    exact ⟨H167.live,by rw [Cpu.setRip_rip,H167.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H167.regs,H167.direction,H167.fp⟩
  have mem167 : s171.mem = s167.mem.writeSize .q (addr (dst a+8*4)) (addr (u64At s163.mem.read (src a+8*4))) := by
    rw [eq167,i167Step H167.live,loc167,val167] <;> rfl
  obtain ⟨img171,w167⟩ := write ha img167 (dst a+8*4) (u64At s163.mem.read (src a+8*4)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => ok.data (i := 4) (by decide) h)
  rw [← mem167] at img171 w167
  rw [H167.memory] at w167
  have p5 := p4.copy he ok (by decide) w167
  obtain ⟨s175,eq171⟩ : ∃ t, t = step i171 s171 := ⟨_,rfl⟩
  obtain ⟨H175,set171,keep171⟩ := i171Write H171 eq171
  have img175 : bytesLoaded (imageBytes (shape a)) e.base s175.mem := by rw [H175.memory];exact img171
  have loc171 : s171.regs.get .rsi + addr 40 = addr (src a+8*5) := by
    rw [regs167,keep163 .rsi (by decide),regs159,keep155 .rsi (by decide),regs151,keep147 .rsi (by decide),regs143,keep139 .rsi (by decide),regs136,keep133 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs171 : accessOf i171 s171 = [⟨false,addr (src a+8*5),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i171,Ea.addr,Ea.offset] <;> simpa [addr] using loc171
  obtain ⟨s179,eq175⟩ : ∃ t, t = step i175 s175 := ⟨_,rfl⟩
  have loc175 : s175.regs.get .rdi + addr (40) = addr (dst a+8*5) := by rw [keep171 .rdi (by decide),regs167,keep163 .rdi (by decide),regs159,keep155 .rdi (by decide),regs151,keep147 .rdi (by decide),regs143,keep139 .rdi (by decide),regs136,keep133 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs175 : accessOf i175 s175 = [⟨true,addr (dst a+8*5),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i175,Ea.addr,Ea.offset] <;> simpa [addr] using loc175
  have val175 : s175.regs.get .rax = addr (u64At s171.mem.read (src a+8*5)) := by rw [set171,loc171,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs175 : s179.regs = s175.regs := by rw [eq175,i175Step H175.live];rfl
  have H179 : At e s179 179 s179.mem := by
    rw [eq175,i175Step H175.live]
    exact ⟨H175.live,by rw [Cpu.setRip_rip,H175.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H175.regs,H175.direction,H175.fp⟩
  have mem175 : s179.mem = s175.mem.writeSize .q (addr (dst a+8*5)) (addr (u64At s171.mem.read (src a+8*5))) := by
    rw [eq175,i175Step H175.live,loc175,val175] <;> rfl
  obtain ⟨img179,w175⟩ := write ha img175 (dst a+8*5) (u64At s171.mem.read (src a+8*5)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => ok.data (i := 5) (by decide) h)
  rw [← mem175] at img179 w175
  rw [H175.memory] at w175
  have p6 := p5.copy he ok (by decide) w175
  obtain ⟨s183,eq179⟩ : ∃ t, t = step i179 s179 := ⟨_,rfl⟩
  obtain ⟨H183,set179,keep179⟩ := i179Write H179 eq179
  have img183 : bytesLoaded (imageBytes (shape a)) e.base s183.mem := by rw [H183.memory];exact img179
  have loc179 : s179.regs.get .rsi + addr 48 = addr (src a+8*6) := by
    rw [regs175,keep171 .rsi (by decide),regs167,keep163 .rsi (by decide),regs159,keep155 .rsi (by decide),regs151,keep147 .rsi (by decide),regs143,keep139 .rsi (by decide),regs136,keep133 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs179 : accessOf i179 s179 = [⟨false,addr (src a+8*6),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i179,Ea.addr,Ea.offset] <;> simpa [addr] using loc179
  obtain ⟨s187,eq183⟩ : ∃ t, t = step i183 s183 := ⟨_,rfl⟩
  have loc183 : s183.regs.get .rdi + addr (48) = addr (dst a+8*6) := by rw [keep179 .rdi (by decide),regs175,keep171 .rdi (by decide),regs167,keep163 .rdi (by decide),regs159,keep155 .rdi (by decide),regs151,keep147 .rdi (by decide),regs143,keep139 .rdi (by decide),regs136,keep133 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs183 : accessOf i183 s183 = [⟨true,addr (dst a+8*6),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i183,Ea.addr,Ea.offset] <;> simpa [addr] using loc183
  have val183 : s183.regs.get .rax = addr (u64At s179.mem.read (src a+8*6)) := by rw [set179,loc179,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs183 : s187.regs = s183.regs := by rw [eq183,i183Step H183.live];rfl
  have H187 : At e s187 187 s187.mem := by
    rw [eq183,i183Step H183.live]
    exact ⟨H183.live,by rw [Cpu.setRip_rip,H183.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H183.regs,H183.direction,H183.fp⟩
  have mem183 : s187.mem = s183.mem.writeSize .q (addr (dst a+8*6)) (addr (u64At s179.mem.read (src a+8*6))) := by
    rw [eq183,i183Step H183.live,loc183,val183] <;> rfl
  obtain ⟨img187,w183⟩ := write ha img183 (dst a+8*6) (u64At s179.mem.read (src a+8*6)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => ok.data (i := 6) (by decide) h)
  rw [← mem183] at img187 w183
  rw [H183.memory] at w183
  have p7 := p6.copy he ok (by decide) w183
  obtain ⟨s191,eq187⟩ : ∃ t, t = step i187 s187 := ⟨_,rfl⟩
  obtain ⟨H191,set187,keep187⟩ := i187Write H187 eq187
  have img191 : bytesLoaded (imageBytes (shape a)) e.base s191.mem := by rw [H191.memory];exact img187
  have loc187 : s187.regs.get .rsi + addr 56 = addr (src a+8*7) := by
    rw [regs183,keep179 .rsi (by decide),regs175,keep171 .rsi (by decide),regs167,keep163 .rsi (by decide),regs159,keep155 .rsi (by decide),regs151,keep147 .rsi (by decide),regs143,keep139 .rsi (by decide),regs136,keep133 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs187 : accessOf i187 s187 = [⟨false,addr (src a+8*7),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i187,Ea.addr,Ea.offset] <;> simpa [addr] using loc187
  obtain ⟨s195,eq191⟩ : ∃ t, t = step i191 s191 := ⟨_,rfl⟩
  have loc191 : s191.regs.get .rdi + addr (56) = addr (dst a+8*7) := by rw [keep187 .rdi (by decide),regs183,keep179 .rdi (by decide),regs175,keep171 .rdi (by decide),regs167,keep163 .rdi (by decide),regs159,keep155 .rdi (by decide),regs151,keep147 .rdi (by decide),regs143,keep139 .rdi (by decide),regs136,keep133 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs191 : accessOf i191 s191 = [⟨true,addr (dst a+8*7),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i191,Ea.addr,Ea.offset] <;> simpa [addr] using loc191
  have val191 : s191.regs.get .rax = addr (u64At s187.mem.read (src a+8*7)) := by rw [set187,loc187,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs191 : s195.regs = s191.regs := by rw [eq191,i191Step H191.live];rfl
  have H195 : At e s195 195 s195.mem := by
    rw [eq191,i191Step H191.live]
    exact ⟨H191.live,by rw [Cpu.setRip_rip,H191.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H191.regs,H191.direction,H191.fp⟩
  have mem191 : s195.mem = s191.mem.writeSize .q (addr (dst a+8*7)) (addr (u64At s187.mem.read (src a+8*7))) := by
    rw [eq191,i191Step H191.live,loc191,val191] <;> rfl
  obtain ⟨img195,w191⟩ := write ha img191 (dst a+8*7) (u64At s187.mem.read (src a+8*7)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => ok.data (i := 7) (by decide) h)
  rw [← mem191] at img195 w191
  rw [H191.memory] at w191
  have p8 := p7.copy he ok (by decide) w191
  obtain ⟨s199,eq195⟩ : ∃ t, t = step i195 s195 := ⟨_,rfl⟩
  obtain ⟨H199,set195,keep195⟩ := i195Write H195 eq195
  have img199 : bytesLoaded (imageBytes (shape a)) e.base s199.mem := by rw [H199.memory];exact img195
  have loc195 : s195.regs.get .rsi + addr 64 = addr (src a+8*8) := by
    rw [regs191,keep187 .rsi (by decide),regs183,keep179 .rsi (by decide),regs175,keep171 .rsi (by decide),regs167,keep163 .rsi (by decide),regs159,keep155 .rsi (by decide),regs151,keep147 .rsi (by decide),regs143,keep139 .rsi (by decide),regs136,keep133 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs195 : accessOf i195 s195 = [⟨false,addr (src a+8*8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i195,Ea.addr,Ea.offset] <;> simpa [addr] using loc195
  obtain ⟨s203,eq199⟩ : ∃ t, t = step i199 s199 := ⟨_,rfl⟩
  have loc199 : s199.regs.get .rdi + addr (64) = addr (dst a+8*8) := by rw [keep195 .rdi (by decide),regs191,keep187 .rdi (by decide),regs183,keep179 .rdi (by decide),regs175,keep171 .rdi (by decide),regs167,keep163 .rdi (by decide),regs159,keep155 .rdi (by decide),regs151,keep147 .rdi (by decide),regs143,keep139 .rdi (by decide),regs136,keep133 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs199 : accessOf i199 s199 = [⟨true,addr (dst a+8*8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i199,Ea.addr,Ea.offset] <;> simpa [addr] using loc199
  have val199 : s199.regs.get .rax = addr (u64At s195.mem.read (src a+8*8)) := by rw [set195,loc195,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs199 : s203.regs = s199.regs := by rw [eq199,i199Step H199.live];rfl
  have H203 : At e s203 203 s203.mem := by
    rw [eq199,i199Step H199.live]
    exact ⟨H199.live,by rw [Cpu.setRip_rip,H199.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H199.regs,H199.direction,H199.fp⟩
  have mem199 : s203.mem = s199.mem.writeSize .q (addr (dst a+8*8)) (addr (u64At s195.mem.read (src a+8*8))) := by
    rw [eq199,i199Step H199.live,loc199,val199] <;> rfl
  obtain ⟨img203,w199⟩ := write ha img199 (dst a+8*8) (u64At s195.mem.read (src a+8*8)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => ok.data (i := 8) (by decide) h)
  rw [← mem199] at img203 w199
  rw [H199.memory] at w199
  have p9 := p8.copy he ok (by decide) w199
  obtain ⟨s207,eq203⟩ : ∃ t, t = step i203 s203 := ⟨_,rfl⟩
  obtain ⟨H207,set203,keep203⟩ := i203Write H203 eq203
  have img207 : bytesLoaded (imageBytes (shape a)) e.base s207.mem := by rw [H207.memory];exact img203
  have loc203 : s203.regs.get .rsi + addr 72 = addr (src a+8*9) := by
    rw [regs199,keep195 .rsi (by decide),regs191,keep187 .rsi (by decide),regs183,keep179 .rsi (by decide),regs175,keep171 .rsi (by decide),regs167,keep163 .rsi (by decide),regs159,keep155 .rsi (by decide),regs151,keep147 .rsi (by decide),regs143,keep139 .rsi (by decide),regs136,keep133 .rsi (by decide),source,← BitVec.ofNat_add] <;> rfl
  have obs203 : accessOf i203 s203 = [⟨false,addr (src a+8*9),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i203,Ea.addr,Ea.offset] <;> simpa [addr] using loc203
  obtain ⟨s211,eq207⟩ : ∃ t, t = step i207 s207 := ⟨_,rfl⟩
  have loc207 : s207.regs.get .rdi + addr (72) = addr (dst a+8*9) := by rw [keep203 .rdi (by decide),regs199,keep195 .rdi (by decide),regs191,keep187 .rdi (by decide),regs183,keep179 .rdi (by decide),regs175,keep171 .rdi (by decide),regs167,keep163 .rdi (by decide),regs159,keep155 .rdi (by decide),regs151,keep147 .rdi (by decide),regs143,keep139 .rdi (by decide),regs136,keep133 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs207 : accessOf i207 s207 = [⟨true,addr (dst a+8*9),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i207,Ea.addr,Ea.offset] <;> simpa [addr] using loc207
  have val207 : s207.regs.get .rax = addr (u64At s203.mem.read (src a+8*9)) := by rw [set203,loc203,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
  have regs207 : s211.regs = s207.regs := by rw [eq207,i207Step H207.live];rfl
  have H211 : At e s211 211 s211.mem := by
    rw [eq207,i207Step H207.live]
    exact ⟨H207.live,by rw [Cpu.setRip_rip,H207.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H207.regs,H207.direction,H207.fp⟩
  have mem207 : s211.mem = s207.mem.writeSize .q (addr (dst a+8*9)) (addr (u64At s203.mem.read (src a+8*9))) := by
    rw [eq207,i207Step H207.live,loc207,val207] <;> rfl
  obtain ⟨img211,w207⟩ := write ha img207 (dst a+8*9) (u64At s203.mem.read (src a+8*9)) (by unfold Fits;omega)
    (QueueExcessActiveBalance.u64At_lt ..) (fun _ h => ok.data (i := 9) (by decide) h)
  rw [← mem207] at img211 w207
  rw [H207.memory] at w207
  have p10 := p9.copy he ok (by decide) w207
  have tail : Runs e m a s211 (payLog e) (payData e a) := by
    apply pay he ha _ H211 _ _ ok img211 p10
    · rw [regs207,keep203 .rdi (by decide),regs199,keep195 .rdi (by decide),regs191,keep187 .rdi (by decide),regs183,keep179 .rdi (by decide),regs175,keep171 .rdi (by decide),regs167,keep163 .rdi (by decide),regs159,keep155 .rdi (by decide),regs151,keep147 .rdi (by decide),regs143,keep139 .rdi (by decide),regs136,keep133 .rdi (by decide),dest]
    · rw [regs207,keep203 .r9 (by decide),regs199,keep195 .r9 (by decide),regs191,keep187 .r9 (by decide),regs183,keep179 .r9 (by decide),regs175,keep171 .r9 (by decide),regs167,keep163 .r9 (by decide),regs159,keep155 .r9 (by decide),regs151,keep147 .r9 (by decide),regs143,keep139 .r9 (by decide),regs136,keep133 .r9 (by decide),excess]
  have rest := tail
  have run207 := prepend ha H207 img207 (op := i207) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq207 rfl rfl rfl obs207 rest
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
  have run139 := prepend ha H139 img139 (op := i139) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq139 rfl rfl rfl obs139 run143
  have run136 := prepend ha H136 img136 (op := i136) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq136 rfl rfl rfl obs136 run139
  have run133 := prepend ha H133 img133 (op := i133) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq133 rfl rfl rfl obs133 run136
  exact run133

private theorem setup {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s110 : Cpu) (H110 : At e s110 110 s110.mem)
    (state : s110.regs.get .rdi = addr (a.state))
    (pos : s110.regs.get .rsi = addr (a.pos))
    (bal : s110.regs.get .r9 = addr (a.balance))
    (th : s110.regs.get .r11 = addr (threshold))
    (off : s110.regs.get .rax = addr (offset a))
    (ok : Good a) (img110 : bytesLoaded (imageBytes (shape a)) e.base s110.mem)
    (pref : Filled m a 0 s110.mem.read)
    : Runs e m a s110 (setupLog e a) (setupData e a) := by
  have hb := he.bounds
  have hd := he.space ok
  obtain ⟨s113,eq110⟩ : ∃ t, t = step i110 s110 := ⟨_,rfl⟩
  obtain ⟨H113,set110,keep110⟩ := i110Write H110 eq110
  have img113 : bytesLoaded (imageBytes (shape a)) e.base s113.mem := by rw [H113.memory];exact img110
  obtain ⟨s120,eq113⟩ : ∃ t, t = step i113 s113 := ⟨_,rfl⟩
  obtain ⟨H120,set113,keep113⟩ := i113Write H113 eq113
  have img120 : bytesLoaded (imageBytes (shape a)) e.base s120.mem := by rw [H120.memory];exact img110
  obtain ⟨s127,eq120⟩ : ∃ t, t = step (i120 (shape a)) s120 := ⟨_,rfl⟩
  obtain ⟨H127,set120,keep120⟩ := i120Write (shape a) H120 eq120
  have img127 : bytesLoaded (imageBytes (shape a)) e.base s127.mem := by rw [H127.memory];exact img110
  obtain ⟨s130,eq127⟩ : ∃ t, t = step i127 s127 := ⟨_,rfl⟩
  obtain ⟨H130,set127,keep127⟩ := i127Write H127 eq127
  have img130 : bytesLoaded (imageBytes (shape a)) e.base s130.mem := by rw [H130.memory];exact img110
  obtain ⟨s133,eq130⟩ : ∃ t, t = step i130 s130 := ⟨_,rfl⟩
  obtain ⟨H133,set130,keep130⟩ := i130Write H130 eq130
  have loc120 : s120.regs.get .rdi + addr (balRef (shape a)-16) = addr (valRef a) := by
    rw [keep113 .rdi (by decide),keep110 .rdi (by decide),state,← BitVec.ofNat_add];rfl
  have obs120 : accessOf (i120 (shape a)) s120 = [⟨false,addr (valRef a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i120,Ea.addr,Ea.offset] <;> simpa [addr] using loc120
  have vals : s127.regs.get .rsi = addr (a.pos*128 + a.vals) := by
    rw [set120,loc120,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),
      H120.memory,pref.valEq he,set113,keep110 _ (by decide),pos,← BitVec.ofNat_mul,← BitVec.ofNat_add]
  have tail : Runs e m a s133 (copyLog e) (copyData e a) := by
    refine copy he ha _ (by rw [H133.memory];exact H133) ?_ ?_ ?_ ok ?_ ?_
    · rw [keep130 _ (by decide),set127,vals,keep120 .rdi (by decide),keep113 .rdi (by decide),keep110 .rdi (by decide),state,← BitVec.ofNat_add]
      unfold src;rw [Nat.add_comm (a.pos*128),Nat.add_comm _ a.state,Nat.add_assoc]
    · rw [set130,keep127 .rdi (by decide),keep120 .rdi (by decide),keep113 .rdi (by decide),keep110 .rdi (by decide),state,keep127 .rax (by decide),keep120 .rax (by decide),keep113 .rax (by decide),keep110 .rax (by decide),off,← BitVec.ofNat_add];rfl
    · have hz : a.balance - threshold + threshold = a.balance := Nat.sub_add_cancel (Nat.le_of_lt ok.excess)
      rw [keep130 .r9 (by decide),keep127 .r9 (by decide),keep120 .r9 (by decide),keep113 .r9 (by decide),set110,bal,th]
      rw [← hz];unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel, Nat.add_sub_cancel]
    · rw [H133.memory];exact img110
    · rw [H133.memory];exact pref
  have rest := tail
  have run130 := prepend ha H130 img130 (op := i130) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq130 rfl rfl rfl (items := []) rfl rest
  have run127 := prepend ha H127 img127 (op := i127) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq127 rfl rfl rfl (items := []) rfl run130
  have run120 := prepend ha H120 img120 (op := (i120 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq120 rfl rfl rfl obs120 run127
  have run113 := prepend ha H113 img113 (op := i113) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq113 rfl rfl rfl (items := []) rfl run120
  have run110 := prepend ha H110 img110 (op := i110) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq110 rfl rfl rfl (items := []) rfl run113
  exact run110

private theorem commit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s96 : Cpu) (H96 : At e s96 96 e.cpu.mem)
    (state : s96.regs.get .rdi = addr (a.state))
    (pos : s96.regs.get .rsi = addr (a.pos))
    (bal : s96.regs.get .r9 = addr (a.balance))
    (th : s96.regs.get .r11 = addr (threshold))
    (off : s96.regs.get .rax = addr (offset a))
    (ptr : s96.regs.get .r8 = addr (cell a))
    (cnt : s96.regs.get .rcx = addr (a.count))
    (ok : Good a)
    : Runs e m a s96 (commitLog e a) (commitData e a) := by
  have hb := he.bounds
  obtain ⟨s100,eq96⟩ : ∃ t, t = step i96 s96 := ⟨_,rfl⟩
  obtain ⟨H100,set96,keep96⟩ := i96Write H96 eq96
  have img100 := loaded ha H100
  obtain ⟨s107,eq100⟩ : ∃ t, t = step (i100 (shape a)) s100 := ⟨_,rfl⟩
  have loc100 : s100.regs.get .rdi + addr (head (shape a)+8) = addr (base a+8) := by rw [keep96 _ (by decide),state,← BitVec.ofNat_add];unfold base;rw [Nat.add_assoc]
  have obs100 : accessOf (i100 (shape a)) s100 = [⟨true,addr (base a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i100,Ea.addr,Ea.offset] <;> simpa [addr] using loc100
  have val100 : s100.regs.get .rcx = addr (a.count+1) := by rw [set96,cnt];unfold addr;rw [BitVec.ofNat_add] <;> rfl
  have regs100 : s107.regs = s100.regs := by rw [eq100,i100Step _ H100.live];rfl
  have H107 : At e s107 107 s107.mem := by
    rw [eq100,i100Step _ H100.live]
    exact ⟨H100.live,by rw [Cpu.setRip_rip,H100.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H100.regs,H100.direction,H100.fp⟩
  have mem100 : s107.mem = s100.mem.writeSize .q (addr (base a+8)) (addr (a.count+1)) := by
    rw [eq100,i100Step _ H100.live,loc100,val100] <;> rfl
  obtain ⟨img107,w100⟩ := write ha img100 (base a+8) (a.count+1) (by unfold Fits;omega)
    (by omega) (fun _ h => ok.count h)
  rw [← mem100] at img107 w100
  obtain ⟨s110,eq107⟩ : ∃ t, t = step i107 s107 := ⟨_,rfl⟩
  have loc107 : s107.regs.get .r8 + addr (0) = addr (cell a) := by rw [regs100,keep96 _ (by decide),ptr,← BitVec.ofNat_add];rfl
  have obs107 : accessOf i107 s107 = [⟨true,addr (cell a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i107,Ea.addr,Ea.offset] <;> simpa [addr] using loc107
  have val107 : s107.regs.get .r11 = addr (threshold) := by rw [regs100,keep96 _ (by decide),th]
  have regs107 : s110.regs = s107.regs := by rw [eq107,i107Step H107.live];rfl
  have H110 : At e s110 110 s110.mem := by
    rw [eq107,i107Step H107.live]
    exact ⟨H107.live,by rw [Cpu.setRip_rip,H107.pc,BitVec.add_assoc];cases (shape a) <;> rfl,rfl,H107.regs,H107.direction,H107.fp⟩
  have mem107 : s110.mem = s107.mem.writeSize .q (addr (cell a)) (addr (threshold)) := by
    rw [eq107,i107Step H107.live,loc107,val107] <;> rfl
  obtain ⟨img110,w107⟩ := write ha img107 (cell a) (threshold) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.balance h)
  rw [← mem107] at img110 w107
  rw [H100.memory,show e.cpu.mem.read = m from funext ha.2.memory] at w100
  have pref := start he ok w100 w107
  have tail : Runs e m a s110 (setupLog e a) (setupData e a) := by
    apply setup he ha _ H110 _ _ _ _ _ ok img110 pref
    · rw [regs107,regs100,keep96 .rdi (by decide),state]
    · rw [regs107,regs100,keep96 .rsi (by decide),pos]
    · rw [regs107,regs100,keep96 .r9 (by decide),bal]
    · rw [regs107,regs100,keep96 .r11 (by decide),th]
    · rw [regs107,regs100,keep96 .rax (by decide),off]
  have rest := tail
  have run107 := prepend ha H107 img107 (op := i107) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq107 rfl rfl rfl obs107 rest
  have run100 := prepend ha H100 (loaded ha H100) (op := (i100 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq100 rfl rfl rfl obs100 run107
  have run96 := prepend ha H96 (loaded ha H96) (op := i96) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq96 rfl rfl rfl (items := []) rfl run100
  exact run96

private theorem skipLow {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s35 : Cpu) (H35 : At e s35 35 e.cpu.mem)
    (no : ¬threshold < a.balance)
    : Runs e m a s35 (doneLog e) (returnData e) := by
  obtain ⟨s37,eq35⟩ : ∃ t, t = step zeroStatus s35 := ⟨_,rfl⟩
  obtain ⟨H37,set35,keep35⟩ := i35Write H35 eq35
  have post : Post m a (s37.regs.get .rax).toNat e.cpu.mem.read := by
    rw [set35,show e.cpu.mem.read = m from funext ha.2.memory]
    exact unchanged he no
  have rest := done he ha 37 (by cases shape a <;> rfl) (by cases shape a <;> decide) s37 H37 (by rw [← ha.1.loaded];exact ha.2.loaded) post
  have run35 := prepend ha H35 (loaded ha H35) (op := zeroStatus) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq35 rfl rfl rfl (items := []) rfl rest
  exact run35

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s90 : Cpu) (H90 : At e s90 90 e.cpu.mem)
    (nz : threshold < a.balance) (no : ¬space a)
    : Runs e m a s90 (missLog e) (returnData e) := by
  obtain ⟨s95,eq90⟩ : ∃ t, t = step i90 s90 := ⟨_,rfl⟩
  obtain ⟨H95,set90,keep90⟩ := i90Write H90 eq90
  have post : Post m a (s95.regs.get .rax).toNat e.cpu.mem.read := by
    rw [set90,show e.cpu.mem.read = m from funext ha.2.memory]
    exact postError nz no
  have rest := done he ha 95 (by cases shape a <;> rfl) (by cases shape a <;> decide) s95 H95 (by rw [← ha.1.loaded];exact ha.2.loaded) post
  have run90 := prepend ha H90 (loaded ha H90) (op := i90) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq90 rfl rfl rfl (items := []) rfl rest
  exact run90

private theorem checkRoom {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s68 : Cpu) (H68 : At e s68 68 e.cpu.mem)
    (state : s68.regs.get .rdi = addr (a.state))
    (pos : s68.regs.get .rsi = addr (a.pos))
    (bal : s68.regs.get .r9 = addr (a.balance))
    (th : s68.regs.get .r11 = addr (threshold))
    (ptr : s68.regs.get .r8 = addr (cell a))
    (cnt : s68.regs.get .rcx = addr (a.count))
    (first : s68.regs.get .rax = addr (a.start))
    (nxt : s68.regs.get .rdx = addr (a.next))
    (nz : threshold < a.balance) (cap : a.count >>> (shape a).bits = 0)
    : Runs e m a s68 (roomLog e a) (roomData e a) := by
  have hb := he.bounds
  unfold roomLog roomData
  obtain ⟨s75,eq68⟩ : ∃ t, t = step i68 s68 := ⟨_,rfl⟩
  obtain ⟨H75,set68,keep68⟩ := i68Write H68 eq68
  obtain ⟨s78,eq75⟩ : ∃ t, t = step i75 s75 := ⟨_,rfl⟩
  obtain ⟨H78,set75,keep75⟩ := i75Write H75 eq75
  obtain ⟨s81,eq78⟩ : ∃ t, t = step i78 s78 := ⟨_,rfl⟩
  obtain ⟨H81,set78,keep78⟩ := i78Write H78 eq78
  obtain ⟨s88,eq81⟩ : ∃ t, t = step i81 s81 := ⟨_,rfl⟩
  obtain ⟨H88,regs81,flags81⟩ := i81Write H81 eq81
  obtain ⟨s90,eq88⟩ : ∃ t, t = step i88 s88 := ⟨_,rfl⟩
  have off : s78.regs.get .rax = addr (offset a) := by
    rw [set75,keep68 _ (by decide),first,set68,cnt,← BitVec.ofNat_mul,← BitVec.ofNat_add];rfl
  have left : s81.regs.get .rdx = addr (room a) := by
    rw [set78,off,keep75 _ (by decide),keep68 _ (by decide),nxt,he.roomEq]
  have test : Cc.eval .ae s88.flags = decide (192 ≤ room a) := by
    rw [flags81]
    have ub : room a < 2^64 := by unfold room;omega
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,left,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ub,show (192#64).toNat = 192 from rfl]
    by_cases h : 192 ≤ room a
    · simp [h,Nat.not_lt.mpr h]
    · simp [h,Nat.lt_of_not_ge h]
  obtain ⟨H90,regs88⟩ := jump88 ha H88 eq88 _ test
  have tail : Runs e m a s90 (if 192 ≤ room a then commitLog e a else missLog e)
      (if 192 ≤ room a then commitData e a else returnData e) := by
    by_cases fit : 192 ≤ room a
    · rw [ite_eq_left fit] at H90 ⊢
      rw [ite_eq_left fit]
      apply commit he ha _ H90
      · rw [regs88,regs81,keep78 .rdi (by decide),keep75 .rdi (by decide),keep68 .rdi (by decide),state]
      · rw [regs88,regs81,keep78 .rsi (by decide),keep75 .rsi (by decide),keep68 .rsi (by decide),pos]
      · rw [regs88,regs81,keep78 .r9 (by decide),keep75 .r9 (by decide),keep68 .r9 (by decide),bal]
      · rw [regs88,regs81,keep78 .r11 (by decide),keep75 .r11 (by decide),keep68 .r11 (by decide),th]
      · rw [regs88,regs81,keep78 .rax (by decide),off]
      · rw [regs88,regs81,keep78 .r8 (by decide),keep75 .r8 (by decide),keep68 .r8 (by decide),ptr]
      · rw [regs88,regs81,keep78 .rcx (by decide),keep75 .rcx (by decide),keep68 .rcx (by decide),cnt]
      · exact ⟨nz,(enough he).mpr ⟨cap,fit⟩⟩
    rw [ite_eq_right fit] at H90 ⊢
    rw [ite_eq_right fit]
    exact miss he ha _ H90 nz (fun h => fit h.2)
  have rest := tail
  have run88 := prepend ha H88 (loaded ha H88) (op := i88) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq88 rfl rfl rfl (items := []) rfl rest
  have run81 := prepend ha H81 (loaded ha H81) (op := i81) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq81 rfl rfl rfl (items := []) rfl run88
  have run78 := prepend ha H78 (loaded ha H78) (op := i78) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq78 rfl rfl rfl (items := []) rfl run81
  have run75 := prepend ha H75 (loaded ha H75) (op := i75) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq75 rfl rfl rfl (items := []) rfl run78
  have run68 := prepend ha H68 (loaded ha H68) (op := i68) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq68 rfl rfl rfl (items := []) rfl run75
  exact run68

private theorem capacityCheck {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s38 : Cpu) (H38 : At e s38 38 e.cpu.mem)
    (state : s38.regs.get .rdi = addr (a.state))
    (pos : s38.regs.get .rsi = addr (a.pos))
    (bal : s38.regs.get .r9 = addr (a.balance))
    (th : s38.regs.get .r11 = addr (threshold))
    (ptr : s38.regs.get .r8 = addr (cell a))
    (nz : threshold < a.balance)
    : Runs e m a s38 (capLog e a) (capData e a) := by
  have hb := he.bounds
  unfold capLog capData
  obtain ⟨s45,eq38⟩ : ∃ t, t = step (i38 (shape a)) s38 := ⟨_,rfl⟩
  obtain ⟨H45,set38,keep38⟩ := i38Write (shape a) H38 eq38
  have loc38 : s38.regs.get .rdi + addr (head (shape a)) = addr (base a) := by rw [state,← BitVec.ofNat_add] <;> rfl
  have obs38 : accessOf (i38 (shape a)) s38 = [⟨false,addr (base a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i38,Ea.addr,Ea.offset] <;> simpa [addr] using loc38
  have rd38 : s45.regs.get .rax = addr (a.start) := by
    rw [set38,loc38,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H38.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.startEq)
  obtain ⟨s52,eq45⟩ : ∃ t, t = step (i45 (shape a)) s45 := ⟨_,rfl⟩
  obtain ⟨H52,set45,keep45⟩ := i45Write (shape a) H45 eq45
  have loc45 : s45.regs.get .rdi + addr (head (shape a)+8) = addr (base a+8) := by rw [keep38 _ (by decide),state,← BitVec.ofNat_add];unfold base;rw [Nat.add_assoc] <;> rfl
  have obs45 : accessOf (i45 (shape a)) s45 = [⟨false,addr (base a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i45,Ea.addr,Ea.offset] <;> simpa [addr] using loc45
  have rd45 : s52.regs.get .rcx = addr (a.count) := by
    rw [set45,loc45,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H45.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.countEq)
  obtain ⟨s59,eq52⟩ : ∃ t, t = step (i52 (shape a)) s52 := ⟨_,rfl⟩
  obtain ⟨H59,set52,keep52⟩ := i52Write (shape a) H52 eq52
  have loc52 : s52.regs.get .rdi + addr (head (shape a)+16) = addr (base a+16) := by rw [keep45 _ (by decide),keep38 _ (by decide),state,← BitVec.ofNat_add];unfold base;rw [Nat.add_assoc] <;> rfl
  have obs52 : accessOf (i52 (shape a)) s52 = [⟨false,addr (base a+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i52,Ea.addr,Ea.offset] <;> simpa [addr] using loc52
  have rd52 : s59.regs.get .rdx = addr (a.next) := by
    rw [set52,loc52,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H52.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.nextEq)
  obtain ⟨s62,eq59⟩ : ∃ t, t = step i59 s59 := ⟨_,rfl⟩
  obtain ⟨H62,set59,keep59⟩ := i59Write H59 eq59
  obtain ⟨s66,eq62⟩ : ∃ t, t = step (i62 (shape a)) s62 := ⟨_,rfl⟩
  obtain ⟨H66,set62,keep62⟩ := i62Write (shape a) H62 eq62
  obtain ⟨s68,eq66⟩ : ∃ t, t = step i66 s66 := ⟨_,rfl⟩
  have test : Cc.eval .ne s66.flags = decide (a.count >>> (shape a).bits ≠ 0) := by
    rw [eq62,limitStep _ _ H62.live]
    change (! (shiftReg _ _ _ _ _).flags.zf) = _
    rw [limitZF,set59,keep52 _ (by decide),rd45,shiftNat he]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
    exact not_congr (QueueExcessActiveBalance.shifted he)
  obtain ⟨H68,regs66⟩ := jump66 ha H66 eq66 _ test
  have tail : Runs e m a s68 (if a.count >>> (shape a).bits ≠ 0 then missLog e else roomLog e a)
      (if a.count >>> (shape a).bits ≠ 0 then returnData e else roomData e a) := by
    by_cases big : a.count >>> (shape a).bits ≠ 0
    · rw [ite_eq_left big] at H68 ⊢
      rw [ite_eq_left big]
      exact miss he ha _ H68 nz (fun h => big ((enough he).mp h).1)
    rw [ite_eq_right big] at H68 ⊢
    rw [ite_eq_right big]
    apply checkRoom he ha _ H68
    · rw [regs66,keep62 .rdi (by decide),keep59 .rdi (by decide),keep52 .rdi (by decide),keep45 .rdi (by decide),keep38 .rdi (by decide),state]
    · rw [regs66,keep62 .rsi (by decide),keep59 .rsi (by decide),keep52 .rsi (by decide),keep45 .rsi (by decide),keep38 .rsi (by decide),pos]
    · rw [regs66,keep62 .r9 (by decide),keep59 .r9 (by decide),keep52 .r9 (by decide),keep45 .r9 (by decide),keep38 .r9 (by decide),bal]
    · rw [regs66,keep62 .r11 (by decide),keep59 .r11 (by decide),keep52 .r11 (by decide),keep45 .r11 (by decide),keep38 .r11 (by decide),th]
    · rw [regs66,keep62 .r8 (by decide),keep59 .r8 (by decide),keep52 .r8 (by decide),keep45 .r8 (by decide),keep38 .r8 (by decide),ptr]
    · rw [regs66,keep62 .rcx (by decide),keep59 .rcx (by decide),keep52 .rcx (by decide),rd45]
    · rw [regs66,keep62 .rax (by decide),keep59 .rax (by decide),keep52 .rax (by decide),keep45 .rax (by decide),rd38]
    · rw [regs66,keep62 .rdx (by decide),keep59 .rdx (by decide),rd52]
    · exact nz
    · exact Classical.byContradiction big
  have rest := tail
  have run66 := prepend ha H66 (loaded ha H66) (op := i66) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq66 rfl rfl rfl (items := []) rfl rest
  have run62 := prepend ha H62 (loaded ha H62) (op := (i62 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq62 rfl rfl rfl (items := []) rfl run66
  have run59 := prepend ha H59 (loaded ha H59) (op := i59) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq59 rfl rfl rfl (items := []) rfl run62
  have run52 := prepend ha H52 (loaded ha H52) (op := (i52 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq52 rfl rfl rfl obs52 run59
  have run45 := prepend ha H45 (loaded ha H45) (op := (i45 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq45 rfl rfl rfl obs45 run52
  have run38 := prepend ha H38 (loaded ha H38) (op := (i38 (shape a))) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq38 rfl rfl rfl obs38 run45
  exact run38
private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega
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
  obtain ⟨s33,eq30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  obtain ⟨H33,regs30,flags30⟩ := i30Write H30 eq30
  obtain ⟨s35,eq33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  have test : Cc.eval .a s33.flags = decide (threshold < a.balance) := by
    rw [flags30]
    have bal := (keep20 .r9 (by decide)).trans rd17
    have zf := cc_eq (s30.regs.get .r9) (s30.regs.get .r11) s30.flags
    change (Flags.sub .q _ _ _).zf = _ at zf
    simp only [Cpu.setFlags,Cc.eval,zf]
    simp only [Flags.sub,Flags.subCF,uval_q,bal,set20,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb.2.2.1,Nat.mod_eq_of_lt (by decide : threshold < 2^64)]
    have eq : addr a.balance = addr threshold ↔ a.balance = threshold := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb.2.2.1,
        Nat.mod_eq_of_lt (by decide : threshold < 2^64)]
    apply Bool.eq_iff_iff.mpr
    simp [eq] <;> omega
  obtain ⟨H35,regs33⟩ := jump33 ha H33 eq33 _ test
  have tail : Runs e m a s35 (if threshold < a.balance then capLog e a else doneLog e)
      (if threshold < a.balance then capData e a else returnData e) := by
    by_cases nz : threshold < a.balance
    · rw [ite_eq_left nz] at H35 ⊢
      rw [ite_eq_left nz]
      apply capacityCheck he ha _ H35
      · rw [regs33,regs30,keep20 .rdi (by decide),keep17 .rdi (by decide),keep13 .rdi (by decide),keep10 .rdi (by decide),keep3 .rdi (by decide),keep0 .rdi (by decide),state]
      · rw [regs33,regs30,keep20 .rsi (by decide),keep17 .rsi (by decide),keep13 .rsi (by decide),keep10 .rsi (by decide),keep3 .rsi (by decide),rd0]
      · rw [regs33,regs30,keep20 .r9 (by decide),rd17]
      · rw [regs33,regs30,set20]
      · rw [regs33,regs30,keep20 .r8 (by decide),keep17 .r8 (by decide),ptr]
      · exact nz
    rw [ite_eq_right nz] at H35 ⊢
    rw [ite_eq_right nz]
    exact skipLow he ha _ H35 nz
  have rest := tail
  have run33 := prepend ha H33 (loaded ha H33) (op := i33) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq33 rfl rfl rfl (items := []) rfl rest
  have run30 := prepend ha H30 (loaded ha H30) (op := i30) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq30 rfl rfl rfl (items := []) rfl run33
  have run20 := prepend ha H20 (loaded ha H20) (op := i20) (by cases (shape a) <;> rfl) (by cases (shape a) <;> decide) eq20 rfl rfl rfl (items := []) rfl run30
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
  split
  · next nz =>
    simp only [capData,List.forall_mem_cons]
    refine ⟨state _ (by omega) (by omega),state _ (by omega) (by omega),state _ (by omega) (by omega),?_⟩
    split
    · exact ret
    · next cap =>
      unfold roomData
      split
      · next fit =>
        have ok : Good a := ⟨nz,(enough he).mpr ⟨Classical.byContradiction cap,fit⟩⟩
        have hd := he.space ok
        have wd (i : Nat) (h : i < 24) : okAccess e a ⟨true,addr (dst a+8*i),8⟩ :=
          .inr (.inr ⟨_,_,by unfold Fits;omega,fun _ hq => ok.data h hq,rfl⟩)
        have rd (i : Nat) (h : i < 10) : okAccess e a ⟨false,addr (src a+8*i),8⟩ :=
          state _ (by omega) (by omega)
        simp only [commitData,setupData,copyData,payData,padData,List.forall_mem_cons]
        exact ⟨.inr (.inr ⟨_,_,by unfold Fits;omega,fun _ h => ok.count h,rfl⟩),
          .inr (.inr ⟨_,_,by unfold Fits;omega,fun _ h => ok.balance h,rfl⟩),
          state _ (by omega) (by omega),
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
  · simp only [trace,capLog,roomLog,commitLog,setupLog,copyLog,payLog,padLog,missLog,doneLog,stepBound]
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
  simp only [trace,accesses,capLog,roomLog,commitLog,setupLog,copyLog,payLog,padLog,missLog,doneLog,
    capData,roomData,commitData,setupData,copyData,payData,padData,returnData,hp.1,hp.2.2.2.2.2.1] <;> constructor <;> first | rfl | trivial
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

abbrev ControlTrace : Prop := Lantern.Reference.QueueExcessActiveBalance.ControlTrace machine controlExecution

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
        rw [bodySize,show lengthOf .minimalE = 298 by decide]; bv_omega
      · change ¬(Within 0x20000 0x8000 p ∨ Within 0x30000 8 p)
        unfold Within
        omega
      · intro w;have hw := ent.written w; change Within 0x20000 0x8000 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := ent.written hp
      change Within 0x20000 0x8000 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimalE).size)
      rw [bodySize,show lengthOf .minimalE = 298 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_queue_excess_active_balance

namespace Lantern.X86_64.lantern_queue_excess_active_balance

abbrev machine := Lantern.Proofs.X86_64.lantern_queue_excess_active_balance.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_queue_excess_active_balance.stepBound

theorem equal : Lantern.Reference.QueueExcessActiveBalance.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_queue_excess_active_balance.equal

theorem publicTrace : Lantern.Reference.QueueExcessActiveBalance.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_queue_excess_active_balance.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.QueueExcessActiveBalance.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_queue_excess_active_balance.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_queue_excess_active_balance.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_queue_excess_active_balance.controlTrace

end Lantern.X86_64.lantern_queue_excess_active_balance
