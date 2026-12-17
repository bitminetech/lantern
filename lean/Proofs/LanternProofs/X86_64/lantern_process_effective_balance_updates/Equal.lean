import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.ProcessEffectiveBalanceUpdates
import LanternModels.X86_64.lantern_process_effective_balance_updatesImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_process_effective_balance_updates

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProcessEffectiveBalanceUpdates Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def imageBytes (p : Shape) := match p with
  | .mainnetPre => lantern_process_effective_balance_updates.bytes0
  | .mainnetPost => lantern_process_effective_balance_updates.bytes1
  | .minimalPre => lantern_process_effective_balance_updates.bytes2
  | .minimalPost => lantern_process_effective_balance_updates.bytes3

def lengthOf (p : Shape) := if p.late then 244 else 227
abbrev stepBound (_ : Memory) (a : Args) : Nat := 32+44*a.count

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

namespace PreFork
private def i0 (p : Shape) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr (valRef p+0)}), 7⟩
private def i7 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i10 (p : Shape) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := addr (valRef p+16)}), 7⟩
private def i17 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i20 (p : Shape) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := addr (valRef p+8)}), 7⟩
private def i27 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
private def i30 : Instr := ⟨.jcc .e 54, 2⟩
private def i32 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := addr 0}), 3⟩
private def i35 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r8, disp := addr 80}), 4⟩
private def i39 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 250000000), 6⟩
private def i45 : Instr := ⟨.jcc .b 166, 6⟩
private def i51 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩
private def i54 : Instr := ⟨.jcc .b 13, 2⟩
private def i56 : Instr := ⟨.bin .add .q (.reg .r11) (.imm 1250000000), 7⟩
private def i63 : Instr := ⟨.jcc .b 148, 6⟩
private def i69 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 128), 7⟩
private def i76 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 8), 4⟩
private def i80 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩
private def i84 : Instr := ⟨.jmp (.rel (-59)), 2⟩
private def i86 (p : Shape) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr (valRef p+0)}), 7⟩
private def i93 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i96 (p : Shape) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := addr (valRef p+16)}), 7⟩
private def i103 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i106 (p : Shape) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := addr (valRef p+8)}), 7⟩
private def i113 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
private def i116 : Instr := ⟨.jcc .e 89, 2⟩
private def i118 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := addr 0}), 3⟩
private def i121 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r8, disp := addr 80}), 4⟩
private def i125 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩
private def i128 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 250000000), 7⟩
private def i135 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r11), 3⟩
private def i138 : Instr := ⟨.jcc .b 12, 2⟩
private def i140 : Instr := ⟨.bin .add .q (.reg .r11) (.imm 1250000000), 7⟩
private def i147 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .rax), 3⟩
private def i150 : Instr := ⟨.jcc .ae 38, 2⟩
private def i152 : Instr := ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩
private def i155 : Instr := ⟨.mov .d (.reg .rsi) (.imm 1000000000), 5⟩
private def i160 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i162 : Instr := ⟨.muldiv .div .q (.reg .rsi), 3⟩
private def i165 : Instr := ⟨.bin .sub .q (.reg .r11) (.reg .rdx), 3⟩
private def i168 : Instr := ⟨.mov .q (.reg .rax) (.imm 32000000000), 10⟩
private def i178 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩
private def i181 : Instr := ⟨.jcc .ae 3, 2⟩
private def i183 : Instr := ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩
private def i186 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := addr 80}) (.reg .r11), 4⟩
private def i190 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 128), 7⟩
private def i197 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 8), 4⟩
private def i201 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩
private def i205 : Instr := ⟨.jmp (.rel (-94)), 2⟩
private def i207 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 0}) (.imm 0), 7⟩
private def i217 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 0}) (.imm 4), 7⟩
end PreFork
namespace PostFork
private def i0 (p : Shape) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr (valRef p+0)}), 7⟩
private def i7 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i10 (p : Shape) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := addr (valRef p+16)}), 7⟩
private def i17 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i20 (p : Shape) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := addr (valRef p+8)}), 7⟩
private def i27 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
private def i30 : Instr := ⟨.jcc .e 54, 2⟩
private def i32 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := addr 0}), 3⟩
private def i35 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r8, disp := addr 80}), 4⟩
private def i39 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 250000000), 6⟩
private def i45 : Instr := ⟨.jcc .b 183, 6⟩
private def i51 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩
private def i54 : Instr := ⟨.jcc .b 13, 2⟩
private def i56 : Instr := ⟨.bin .add .q (.reg .r11) (.imm 1250000000), 7⟩
private def i63 : Instr := ⟨.jcc .b 165, 6⟩
private def i69 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 128), 7⟩
private def i76 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 8), 4⟩
private def i80 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩
private def i84 : Instr := ⟨.jmp (.rel (-59)), 2⟩
private def i86 (p : Shape) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr (valRef p+0)}), 7⟩
private def i93 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i96 (p : Shape) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := addr (valRef p+16)}), 7⟩
private def i103 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i106 (p : Shape) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := addr (valRef p+8)}), 7⟩
private def i113 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
private def i116 : Instr := ⟨.jcc .e 106, 2⟩
private def i118 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := addr 0}), 3⟩
private def i121 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r8, disp := addr 80}), 4⟩
private def i125 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩
private def i128 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 250000000), 7⟩
private def i135 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r11), 3⟩
private def i138 : Instr := ⟨.jcc .b 12, 2⟩
private def i140 : Instr := ⟨.bin .add .q (.reg .r11) (.imm 1250000000), 7⟩
private def i147 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .rax), 3⟩
private def i150 : Instr := ⟨.jcc .ae 55, 2⟩
private def i152 : Instr := ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩
private def i155 : Instr := ⟨.mov .d (.reg .rsi) (.imm 1000000000), 5⟩
private def i160 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i162 : Instr := ⟨.muldiv .div .q (.reg .rsi), 3⟩
private def i165 : Instr := ⟨.bin .sub .q (.reg .r11) (.reg .rdx), 3⟩
private def i168 : Instr := ⟨.mov .q (.reg .rax) (.imm 32000000000), 10⟩
private def i178 : Instr := ⟨.bin .cmp .b (.mem {base := some .r8, disp := addr 48}) (.imm 2), 5⟩
private def i183 : Instr := ⟨.jcc .ne 10, 2⟩
private def i185 : Instr := ⟨.mov .q (.reg .rax) (.imm 2048000000000), 10⟩
private def i195 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩
private def i198 : Instr := ⟨.jcc .ae 3, 2⟩
private def i200 : Instr := ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩
private def i203 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := addr 80}) (.reg .r11), 4⟩
private def i207 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 128), 7⟩
private def i214 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 8), 4⟩
private def i218 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩
private def i222 : Instr := ⟨.jmp (.rel (-111)), 2⟩
private def i224 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 0}) (.imm 0), 7⟩
private def i234 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 0}) (.imm 4), 7⟩
end PostFork
def program (p : Shape) : List (Nat × Instr × List UInt8) := match p with
  | .mainnetPre =>
    [(0, (PreFork.i0 p), [0x4c, 0x8b, 0x87, 0x28, 0x01, 0x08, 0x00]),
     (7, PreFork.i7, [0x49, 0x01, 0xf8]),
     (10, (PreFork.i10 p), [0x4c, 0x8b, 0x8f, 0x38, 0x01, 0x08, 0x00]),
     (17, PreFork.i17, [0x49, 0x01, 0xf9]),
     (20, (PreFork.i20 p), [0x4c, 0x8b, 0x97, 0x30, 0x01, 0x08, 0x00]),
     (27, PreFork.i27, [0x4d, 0x85, 0xd2]),
     (30, PreFork.i30, [0x74, 0x36]),
     (32, PreFork.i32, [0x49, 0x8b, 0x01]),
     (35, PreFork.i35, [0x4d, 0x8b, 0x58, 0x50]),
     (39, PreFork.i39, [0x48, 0x05, 0x80, 0xb2, 0xe6, 0x0e]),
     (45, PreFork.i45, [0x0f, 0x82, 0xa6, 0x00, 0x00, 0x00]),
     (51, PreFork.i51, [0x4c, 0x39, 0xd8]),
     (54, PreFork.i54, [0x72, 0x0d]),
     (56, PreFork.i56, [0x49, 0x81, 0xc3, 0x80, 0x7c, 0x81, 0x4a]),
     (63, PreFork.i63, [0x0f, 0x82, 0x94, 0x00, 0x00, 0x00]),
     (69, PreFork.i69, [0x49, 0x81, 0xc0, 0x80, 0x00, 0x00, 0x00]),
     (76, PreFork.i76, [0x49, 0x83, 0xc1, 0x08]),
     (80, PreFork.i80, [0x49, 0x83, 0xea, 0x01]),
     (84, PreFork.i84, [0xeb, 0xc5]),
     (86, (PreFork.i86 p), [0x4c, 0x8b, 0x87, 0x28, 0x01, 0x08, 0x00]),
     (93, PreFork.i93, [0x49, 0x01, 0xf8]),
     (96, (PreFork.i96 p), [0x4c, 0x8b, 0x8f, 0x38, 0x01, 0x08, 0x00]),
     (103, PreFork.i103, [0x49, 0x01, 0xf9]),
     (106, (PreFork.i106 p), [0x4c, 0x8b, 0x97, 0x30, 0x01, 0x08, 0x00]),
     (113, PreFork.i113, [0x4d, 0x85, 0xd2]),
     (116, PreFork.i116, [0x74, 0x59]),
     (118, PreFork.i118, [0x49, 0x8b, 0x01]),
     (121, PreFork.i121, [0x4d, 0x8b, 0x58, 0x50]),
     (125, PreFork.i125, [0x48, 0x89, 0xc2]),
     (128, PreFork.i128, [0x48, 0x81, 0xc2, 0x80, 0xb2, 0xe6, 0x0e]),
     (135, PreFork.i135, [0x4c, 0x39, 0xda]),
     (138, PreFork.i138, [0x72, 0x0c]),
     (140, PreFork.i140, [0x49, 0x81, 0xc3, 0x80, 0x7c, 0x81, 0x4a]),
     (147, PreFork.i147, [0x49, 0x39, 0xc3]),
     (150, PreFork.i150, [0x73, 0x26]),
     (152, PreFork.i152, [0x49, 0x89, 0xc3]),
     (155, PreFork.i155, [0xbe, 0x00, 0xca, 0x9a, 0x3b]),
     (160, PreFork.i160, [0x31, 0xd2]),
     (162, PreFork.i162, [0x48, 0xf7, 0xf6]),
     (165, PreFork.i165, [0x49, 0x29, 0xd3]),
     (168, PreFork.i168, [0x48, 0xb8, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
     (178, PreFork.i178, [0x4c, 0x39, 0xd8]),
     (181, PreFork.i181, [0x73, 0x03]),
     (183, PreFork.i183, [0x49, 0x89, 0xc3]),
     (186, PreFork.i186, [0x4d, 0x89, 0x58, 0x50]),
     (190, PreFork.i190, [0x49, 0x81, 0xc0, 0x80, 0x00, 0x00, 0x00]),
     (197, PreFork.i197, [0x49, 0x83, 0xc1, 0x08]),
     (201, PreFork.i201, [0x49, 0x83, 0xea, 0x01]),
     (205, PreFork.i205, [0xeb, 0xa2]),
     (207, PreFork.i207, [0x48, 0xc7, 0x01, 0x00, 0x00, 0x00, 0x00]),
     (214, zeroStatus, [0x31, 0xc0]),
     (216, returnInstr, [0xc3]),
     (217, PreFork.i217, [0x48, 0xc7, 0x01, 0x04, 0x00, 0x00, 0x00]),
     (224, zeroStatus, [0x31, 0xc0]),
     (226, returnInstr, [0xc3])]
  | .mainnetPost =>
    [(0, (PostFork.i0 p), [0x4c, 0x8b, 0x87, 0x28, 0x01, 0x08, 0x00]),
     (7, PostFork.i7, [0x49, 0x01, 0xf8]),
     (10, (PostFork.i10 p), [0x4c, 0x8b, 0x8f, 0x38, 0x01, 0x08, 0x00]),
     (17, PostFork.i17, [0x49, 0x01, 0xf9]),
     (20, (PostFork.i20 p), [0x4c, 0x8b, 0x97, 0x30, 0x01, 0x08, 0x00]),
     (27, PostFork.i27, [0x4d, 0x85, 0xd2]),
     (30, PostFork.i30, [0x74, 0x36]),
     (32, PostFork.i32, [0x49, 0x8b, 0x01]),
     (35, PostFork.i35, [0x4d, 0x8b, 0x58, 0x50]),
     (39, PostFork.i39, [0x48, 0x05, 0x80, 0xb2, 0xe6, 0x0e]),
     (45, PostFork.i45, [0x0f, 0x82, 0xb7, 0x00, 0x00, 0x00]),
     (51, PostFork.i51, [0x4c, 0x39, 0xd8]),
     (54, PostFork.i54, [0x72, 0x0d]),
     (56, PostFork.i56, [0x49, 0x81, 0xc3, 0x80, 0x7c, 0x81, 0x4a]),
     (63, PostFork.i63, [0x0f, 0x82, 0xa5, 0x00, 0x00, 0x00]),
     (69, PostFork.i69, [0x49, 0x81, 0xc0, 0x80, 0x00, 0x00, 0x00]),
     (76, PostFork.i76, [0x49, 0x83, 0xc1, 0x08]),
     (80, PostFork.i80, [0x49, 0x83, 0xea, 0x01]),
     (84, PostFork.i84, [0xeb, 0xc5]),
     (86, (PostFork.i86 p), [0x4c, 0x8b, 0x87, 0x28, 0x01, 0x08, 0x00]),
     (93, PostFork.i93, [0x49, 0x01, 0xf8]),
     (96, (PostFork.i96 p), [0x4c, 0x8b, 0x8f, 0x38, 0x01, 0x08, 0x00]),
     (103, PostFork.i103, [0x49, 0x01, 0xf9]),
     (106, (PostFork.i106 p), [0x4c, 0x8b, 0x97, 0x30, 0x01, 0x08, 0x00]),
     (113, PostFork.i113, [0x4d, 0x85, 0xd2]),
     (116, PostFork.i116, [0x74, 0x6a]),
     (118, PostFork.i118, [0x49, 0x8b, 0x01]),
     (121, PostFork.i121, [0x4d, 0x8b, 0x58, 0x50]),
     (125, PostFork.i125, [0x48, 0x89, 0xc2]),
     (128, PostFork.i128, [0x48, 0x81, 0xc2, 0x80, 0xb2, 0xe6, 0x0e]),
     (135, PostFork.i135, [0x4c, 0x39, 0xda]),
     (138, PostFork.i138, [0x72, 0x0c]),
     (140, PostFork.i140, [0x49, 0x81, 0xc3, 0x80, 0x7c, 0x81, 0x4a]),
     (147, PostFork.i147, [0x49, 0x39, 0xc3]),
     (150, PostFork.i150, [0x73, 0x37]),
     (152, PostFork.i152, [0x49, 0x89, 0xc3]),
     (155, PostFork.i155, [0xbe, 0x00, 0xca, 0x9a, 0x3b]),
     (160, PostFork.i160, [0x31, 0xd2]),
     (162, PostFork.i162, [0x48, 0xf7, 0xf6]),
     (165, PostFork.i165, [0x49, 0x29, 0xd3]),
     (168, PostFork.i168, [0x48, 0xb8, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
     (178, PostFork.i178, [0x41, 0x80, 0x78, 0x30, 0x02]),
     (183, PostFork.i183, [0x75, 0x0a]),
     (185, PostFork.i185, [0x48, 0xb8, 0x00, 0x00, 0x50, 0xd6, 0xdc, 0x01, 0x00, 0x00]),
     (195, PostFork.i195, [0x4c, 0x39, 0xd8]),
     (198, PostFork.i198, [0x73, 0x03]),
     (200, PostFork.i200, [0x49, 0x89, 0xc3]),
     (203, PostFork.i203, [0x4d, 0x89, 0x58, 0x50]),
     (207, PostFork.i207, [0x49, 0x81, 0xc0, 0x80, 0x00, 0x00, 0x00]),
     (214, PostFork.i214, [0x49, 0x83, 0xc1, 0x08]),
     (218, PostFork.i218, [0x49, 0x83, 0xea, 0x01]),
     (222, PostFork.i222, [0xeb, 0x91]),
     (224, PostFork.i224, [0x48, 0xc7, 0x01, 0x00, 0x00, 0x00, 0x00]),
     (231, zeroStatus, [0x31, 0xc0]),
     (233, returnInstr, [0xc3]),
     (234, PostFork.i234, [0x48, 0xc7, 0x01, 0x04, 0x00, 0x00, 0x00]),
     (241, zeroStatus, [0x31, 0xc0]),
     (243, returnInstr, [0xc3])]
  | .minimalPre =>
    [(0, (PreFork.i0 p), [0x4c, 0x8b, 0x87, 0x28, 0x11, 0x00, 0x00]),
     (7, PreFork.i7, [0x49, 0x01, 0xf8]),
     (10, (PreFork.i10 p), [0x4c, 0x8b, 0x8f, 0x38, 0x11, 0x00, 0x00]),
     (17, PreFork.i17, [0x49, 0x01, 0xf9]),
     (20, (PreFork.i20 p), [0x4c, 0x8b, 0x97, 0x30, 0x11, 0x00, 0x00]),
     (27, PreFork.i27, [0x4d, 0x85, 0xd2]),
     (30, PreFork.i30, [0x74, 0x36]),
     (32, PreFork.i32, [0x49, 0x8b, 0x01]),
     (35, PreFork.i35, [0x4d, 0x8b, 0x58, 0x50]),
     (39, PreFork.i39, [0x48, 0x05, 0x80, 0xb2, 0xe6, 0x0e]),
     (45, PreFork.i45, [0x0f, 0x82, 0xa6, 0x00, 0x00, 0x00]),
     (51, PreFork.i51, [0x4c, 0x39, 0xd8]),
     (54, PreFork.i54, [0x72, 0x0d]),
     (56, PreFork.i56, [0x49, 0x81, 0xc3, 0x80, 0x7c, 0x81, 0x4a]),
     (63, PreFork.i63, [0x0f, 0x82, 0x94, 0x00, 0x00, 0x00]),
     (69, PreFork.i69, [0x49, 0x81, 0xc0, 0x80, 0x00, 0x00, 0x00]),
     (76, PreFork.i76, [0x49, 0x83, 0xc1, 0x08]),
     (80, PreFork.i80, [0x49, 0x83, 0xea, 0x01]),
     (84, PreFork.i84, [0xeb, 0xc5]),
     (86, (PreFork.i86 p), [0x4c, 0x8b, 0x87, 0x28, 0x11, 0x00, 0x00]),
     (93, PreFork.i93, [0x49, 0x01, 0xf8]),
     (96, (PreFork.i96 p), [0x4c, 0x8b, 0x8f, 0x38, 0x11, 0x00, 0x00]),
     (103, PreFork.i103, [0x49, 0x01, 0xf9]),
     (106, (PreFork.i106 p), [0x4c, 0x8b, 0x97, 0x30, 0x11, 0x00, 0x00]),
     (113, PreFork.i113, [0x4d, 0x85, 0xd2]),
     (116, PreFork.i116, [0x74, 0x59]),
     (118, PreFork.i118, [0x49, 0x8b, 0x01]),
     (121, PreFork.i121, [0x4d, 0x8b, 0x58, 0x50]),
     (125, PreFork.i125, [0x48, 0x89, 0xc2]),
     (128, PreFork.i128, [0x48, 0x81, 0xc2, 0x80, 0xb2, 0xe6, 0x0e]),
     (135, PreFork.i135, [0x4c, 0x39, 0xda]),
     (138, PreFork.i138, [0x72, 0x0c]),
     (140, PreFork.i140, [0x49, 0x81, 0xc3, 0x80, 0x7c, 0x81, 0x4a]),
     (147, PreFork.i147, [0x49, 0x39, 0xc3]),
     (150, PreFork.i150, [0x73, 0x26]),
     (152, PreFork.i152, [0x49, 0x89, 0xc3]),
     (155, PreFork.i155, [0xbe, 0x00, 0xca, 0x9a, 0x3b]),
     (160, PreFork.i160, [0x31, 0xd2]),
     (162, PreFork.i162, [0x48, 0xf7, 0xf6]),
     (165, PreFork.i165, [0x49, 0x29, 0xd3]),
     (168, PreFork.i168, [0x48, 0xb8, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
     (178, PreFork.i178, [0x4c, 0x39, 0xd8]),
     (181, PreFork.i181, [0x73, 0x03]),
     (183, PreFork.i183, [0x49, 0x89, 0xc3]),
     (186, PreFork.i186, [0x4d, 0x89, 0x58, 0x50]),
     (190, PreFork.i190, [0x49, 0x81, 0xc0, 0x80, 0x00, 0x00, 0x00]),
     (197, PreFork.i197, [0x49, 0x83, 0xc1, 0x08]),
     (201, PreFork.i201, [0x49, 0x83, 0xea, 0x01]),
     (205, PreFork.i205, [0xeb, 0xa2]),
     (207, PreFork.i207, [0x48, 0xc7, 0x01, 0x00, 0x00, 0x00, 0x00]),
     (214, zeroStatus, [0x31, 0xc0]),
     (216, returnInstr, [0xc3]),
     (217, PreFork.i217, [0x48, 0xc7, 0x01, 0x04, 0x00, 0x00, 0x00]),
     (224, zeroStatus, [0x31, 0xc0]),
     (226, returnInstr, [0xc3])]
  | .minimalPost =>
    [(0, (PostFork.i0 p), [0x4c, 0x8b, 0x87, 0x28, 0x11, 0x00, 0x00]),
     (7, PostFork.i7, [0x49, 0x01, 0xf8]),
     (10, (PostFork.i10 p), [0x4c, 0x8b, 0x8f, 0x38, 0x11, 0x00, 0x00]),
     (17, PostFork.i17, [0x49, 0x01, 0xf9]),
     (20, (PostFork.i20 p), [0x4c, 0x8b, 0x97, 0x30, 0x11, 0x00, 0x00]),
     (27, PostFork.i27, [0x4d, 0x85, 0xd2]),
     (30, PostFork.i30, [0x74, 0x36]),
     (32, PostFork.i32, [0x49, 0x8b, 0x01]),
     (35, PostFork.i35, [0x4d, 0x8b, 0x58, 0x50]),
     (39, PostFork.i39, [0x48, 0x05, 0x80, 0xb2, 0xe6, 0x0e]),
     (45, PostFork.i45, [0x0f, 0x82, 0xb7, 0x00, 0x00, 0x00]),
     (51, PostFork.i51, [0x4c, 0x39, 0xd8]),
     (54, PostFork.i54, [0x72, 0x0d]),
     (56, PostFork.i56, [0x49, 0x81, 0xc3, 0x80, 0x7c, 0x81, 0x4a]),
     (63, PostFork.i63, [0x0f, 0x82, 0xa5, 0x00, 0x00, 0x00]),
     (69, PostFork.i69, [0x49, 0x81, 0xc0, 0x80, 0x00, 0x00, 0x00]),
     (76, PostFork.i76, [0x49, 0x83, 0xc1, 0x08]),
     (80, PostFork.i80, [0x49, 0x83, 0xea, 0x01]),
     (84, PostFork.i84, [0xeb, 0xc5]),
     (86, (PostFork.i86 p), [0x4c, 0x8b, 0x87, 0x28, 0x11, 0x00, 0x00]),
     (93, PostFork.i93, [0x49, 0x01, 0xf8]),
     (96, (PostFork.i96 p), [0x4c, 0x8b, 0x8f, 0x38, 0x11, 0x00, 0x00]),
     (103, PostFork.i103, [0x49, 0x01, 0xf9]),
     (106, (PostFork.i106 p), [0x4c, 0x8b, 0x97, 0x30, 0x11, 0x00, 0x00]),
     (113, PostFork.i113, [0x4d, 0x85, 0xd2]),
     (116, PostFork.i116, [0x74, 0x6a]),
     (118, PostFork.i118, [0x49, 0x8b, 0x01]),
     (121, PostFork.i121, [0x4d, 0x8b, 0x58, 0x50]),
     (125, PostFork.i125, [0x48, 0x89, 0xc2]),
     (128, PostFork.i128, [0x48, 0x81, 0xc2, 0x80, 0xb2, 0xe6, 0x0e]),
     (135, PostFork.i135, [0x4c, 0x39, 0xda]),
     (138, PostFork.i138, [0x72, 0x0c]),
     (140, PostFork.i140, [0x49, 0x81, 0xc3, 0x80, 0x7c, 0x81, 0x4a]),
     (147, PostFork.i147, [0x49, 0x39, 0xc3]),
     (150, PostFork.i150, [0x73, 0x37]),
     (152, PostFork.i152, [0x49, 0x89, 0xc3]),
     (155, PostFork.i155, [0xbe, 0x00, 0xca, 0x9a, 0x3b]),
     (160, PostFork.i160, [0x31, 0xd2]),
     (162, PostFork.i162, [0x48, 0xf7, 0xf6]),
     (165, PostFork.i165, [0x49, 0x29, 0xd3]),
     (168, PostFork.i168, [0x48, 0xb8, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
     (178, PostFork.i178, [0x41, 0x80, 0x78, 0x30, 0x02]),
     (183, PostFork.i183, [0x75, 0x0a]),
     (185, PostFork.i185, [0x48, 0xb8, 0x00, 0x00, 0x50, 0xd6, 0xdc, 0x01, 0x00, 0x00]),
     (195, PostFork.i195, [0x4c, 0x39, 0xd8]),
     (198, PostFork.i198, [0x73, 0x03]),
     (200, PostFork.i200, [0x49, 0x89, 0xc3]),
     (203, PostFork.i203, [0x4d, 0x89, 0x58, 0x50]),
     (207, PostFork.i207, [0x49, 0x81, 0xc0, 0x80, 0x00, 0x00, 0x00]),
     (214, PostFork.i214, [0x49, 0x83, 0xc1, 0x08]),
     (218, PostFork.i218, [0x49, 0x83, 0xea, 0x01]),
     (222, PostFork.i222, [0xeb, 0x91]),
     (224, PostFork.i224, [0x48, 0xc7, 0x01, 0x00, 0x00, 0x00, 0x00]),
     (231, zeroStatus, [0x31, 0xc0]),
     (233, returnInstr, [0xc3]),
     (234, PostFork.i234, [0x48, 0xc7, 0x01, 0x04, 0x00, 0x00, 0x00]),
     (241, zeroStatus, [0x31, 0xc0]),
     (243, returnInstr, [0xc3])]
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
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p;unfold lengthOf at *;split at * <;> omega)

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
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes (shape a)).size := j.isLt; have := bodySize (shape a);unfold lengthOf at *;split at * <;> omega)]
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

private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega
private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
private theorem neFlag (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = !decide (x = y) := by rw [← cc_eq];rfl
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

theorem truncB (x : Val) : (Value.trunc .b x).toNat = x.toNat % 2^8 := by
  unfold Value.trunc
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8

theorem flagB (x : Nat) (f : Flags) (hx : x < 2^8)  :
    Cc.eval .ne (Flags.sub .b (addr x) (addr 2) f) = decide (x ≠ 2) := by
  change (!(Value.isZero .b (Value.trunc .b ((addr x) - addr 2)))) = _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',Value.isZero,beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq,
    ← BitVec.toNat_inj,truncB,BitVec.toNat_sub,BitVec.toNat_ofNat,show (0 : Val).toNat = 0 from rfl]
  omega



private theorem carry (x y : Val) (f : Flags) :
    Cc.eval .b (Flags.add .q x y f) = decide (¬ x.toNat + y.toNat < 2^64) := by
  simp only [Cc.eval,Flags.add,Flags.addCF,uval_q,Nat.not_lt];rfl
private theorem below (x y : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q]
private theorem above (x y : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q x y f) = decide (¬ x.toNat < y.toNat) := by
  change (!Cc.eval .b _) = _
  rw [below,decide_not]
private theorem valNat {x : Nat} (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h


structure Path where
  log : Log
  data : List DataAccess
def prefixPath (l : Log) (d : List DataAccess) (t : Path) : Path := ⟨l ++ t.log,d ++ t.data⟩
def Tracks (e : Env) (m : Memory) (a : Args) (s : Cpu) (p : Path) := Runs e m a s p.log p.data
private theorem choose {e : Env} {m : Memory} {a : Args} {s : Cpu} {mem : Mem} {j k : Nat}
    {p q : Path} {P : Prop} [Decidable P] (ht : At e s (if P then j else k) mem)
    (yes : P → At e s j mem → Tracks e m a s p)
    (no : ¬P → At e s k mem → Tracks e m a s q) :
    Tracks e m a s (if P then p else q) := by
  by_cases h : P
  · rw [ite_eq_left h] at ht ⊢
    exact yes h ht
  · rw [ite_eq_right h] at ht ⊢
    exact no h ht

theorem byteRead (mem : Mem) (m : Memory) (x : Nat) (hm : ∀ p, mem.read p = m p)
    (fit : Fits x 1) : mem.readSize .b (addr x) = addr (u8At m x) := by
  apply BitVec.eq_of_toNat_eq
  have h : u8At m x < 256 := (byteAt m x).toBitVec.isLt
  have v := readN_toNat_eq_readLE mem m x 1 hm fit (by omega)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : u8At m x < 2^64)]
  simpa [Mem.readSize,Size.bytes,readLE,u8At] using v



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

namespace PreFork

private theorem i0Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i0 p) s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+0)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i0 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+0))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i10Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i10 p) s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+16)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i10Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i10 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+16))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i10Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i20Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i20 p) s = (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+8)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i20Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i20 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+8))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i20Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i32Step {s : Cpu} (h : s.ms = none) :
    X86.step i32 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .r9 + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i32Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i32 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .r9 + addr 0)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i32Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i35Step {s : Cpu} (h : s.ms = none) :
    X86.step i35 s = (s.setReg .q .r11 (s.mem.readSize .q (s.regs.get .r8 + addr 80))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i35,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i35Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i35 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .r8 + addr 80)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i35Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i86Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i86 p) s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+0)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i86,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i86Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i86 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+0))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i86Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i96Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i96 p) s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+16)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i96,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i96Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i96 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+16))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i96Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i106Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i106 p) s = (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+8)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i106,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i106Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i106 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+8))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i106Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i118Step {s : Cpu} (h : s.ms = none) :
    X86.step i118 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .r9 + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i118,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i118Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i118 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .r9 + addr 0)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i118Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i121Step {s : Cpu} (h : s.ms = none) :
    X86.step i121 s = (s.setReg .q .r11 (s.mem.readSize .q (s.regs.get .r8 + addr 80))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i121,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i121Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i121 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .r8 + addr 80)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i121Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i186Step {s : Cpu} (h : s.ms = none) :
    X86.step i186 s = (s.writeMem .q (s.regs.get .r8 + addr 80) (s.regs.get .r11)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i186,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i207Step {s : Cpu} (h : s.ms = none) :
    X86.step i207 s = (s.writeMem .q (s.regs.get .rcx + addr 0) (0)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i207,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i217Step {s : Cpu} (h : s.ms = none) :
    X86.step i217 s = (s.writeMem .q (s.regs.get .rcx + addr 0) (4)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i217,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i7Step {s : Cpu} (h : s.ms = none) :
    X86.step i7 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdi) s.flags)).setReg .q .r8 (s.regs.get .r8 + (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i7Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i7 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i7Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i17Step {s : Cpu} (h : s.ms = none) :
    X86.step i17 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9 (s.regs.get .r9 + (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i17Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i17 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i17Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i39Step {s : Cpu} (h : s.ms = none) :
    X86.step i39 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (250000000) s.flags)).setReg .q .rax (s.regs.get .rax + (250000000))).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i39Add {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (v : Val) (hb : b = ((s.setFlags (Flags.add .q (s.regs.get .rax) (v) s.flags)).setReg .q .rax (s.regs.get .rax + (v))).setRip (s.rip + 6)) :
    At e b (i+6) mem ∧ b.regs.get .rax = (s.regs.get .rax + (v)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem i39Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i39 s) :
    At e b (i+6) mem ∧ b.regs.get .rax = (s.regs.get .rax + (250000000)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  exact i39Add h 250000000 (hb.trans (i39Step h.live))

private theorem i56Step {s : Cpu} (h : s.ms = none) :
    X86.step i56 s = ((s.setFlags (Flags.add .q (s.regs.get .r11) (1250000000) s.flags)).setReg .q .r11 (s.regs.get .r11 + (1250000000))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i56,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i56Add {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (v : Val) (hb : b = ((s.setFlags (Flags.add .q (s.regs.get .r11) (v) s.flags)).setReg .q .r11 (s.regs.get .r11 + (v))).setRip (s.rip + 7)) :
    At e b (i+7) mem ∧ b.regs.get .r11 = (s.regs.get .r11 + (v)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem i56Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i56 s) :
    At e b (i+7) mem ∧ b.regs.get .r11 = (s.regs.get .r11 + (1250000000)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  exact i56Add h 1250000000 (hb.trans (i56Step h.live))

private theorem i69Step {s : Cpu} (h : s.ms = none) :
    X86.step i69 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (128) s.flags)).setReg .q .r8 (s.regs.get .r8 + (128))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i69,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i69Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i69 s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (128)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i69Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i76Step {s : Cpu} (h : s.ms = none) :
    X86.step i76 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (8) s.flags)).setReg .q .r9 (s.regs.get .r9 + (8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i76,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i76Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i76 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (8)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i76Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i80Step {s : Cpu} (h : s.ms = none) :
    X86.step i80 s = ((s.setFlags (Flags.sub .q (s.regs.get .r10) (1) s.flags)).setReg .q .r10 (s.regs.get .r10 - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i80Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i80 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 - (1)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i80Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i93Step {s : Cpu} (h : s.ms = none) :
    X86.step i93 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdi) s.flags)).setReg .q .r8 (s.regs.get .r8 + (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i93Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i93 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i93Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i103Step {s : Cpu} (h : s.ms = none) :
    X86.step i103 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9 (s.regs.get .r9 + (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i103,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i103Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i103 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i103Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i128Step {s : Cpu} (h : s.ms = none) :
    X86.step i128 s = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (250000000) s.flags)).setReg .q .rdx (s.regs.get .rdx + (250000000))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i128,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i128Add {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (v : Val) (hb : b = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (v) s.flags)).setReg .q .rdx (s.regs.get .rdx + (v))).setRip (s.rip + 7)) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + (v)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem i128Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i128 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + (250000000)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  exact i128Add h 250000000 (hb.trans (i128Step h.live))

private theorem i140Step {s : Cpu} (h : s.ms = none) :
    X86.step i140 s = ((s.setFlags (Flags.add .q (s.regs.get .r11) (1250000000) s.flags)).setReg .q .r11 (s.regs.get .r11 + (1250000000))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i140,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i140Add {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (v : Val) (hb : b = ((s.setFlags (Flags.add .q (s.regs.get .r11) (v) s.flags)).setReg .q .r11 (s.regs.get .r11 + (v))).setRip (s.rip + 7)) :
    At e b (i+7) mem ∧ b.regs.get .r11 = (s.regs.get .r11 + (v)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem i140Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i140 s) :
    At e b (i+7) mem ∧ b.regs.get .r11 = (s.regs.get .r11 + (1250000000)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  exact i140Add h 1250000000 (hb.trans (i140Step h.live))

private theorem i165Step {s : Cpu} (h : s.ms = none) :
    X86.step i165 s = ((s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .rdx) s.flags)).setReg .q .r11 (s.regs.get .r11 - (s.regs.get .rdx))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i165,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i165Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i165 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.regs.get .r11 - (s.regs.get .rdx)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i165Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i190Step {s : Cpu} (h : s.ms = none) :
    X86.step i190 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (128) s.flags)).setReg .q .r8 (s.regs.get .r8 + (128))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i190,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i190Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i190 s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (128)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i190Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i197Step {s : Cpu} (h : s.ms = none) :
    X86.step i197 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (8) s.flags)).setReg .q .r9 (s.regs.get .r9 + (8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i197,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i197Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i197 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (8)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i197Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i201Step {s : Cpu} (h : s.ms = none) :
    X86.step i201 s = ((s.setFlags (Flags.sub .q (s.regs.get .r10) (1) s.flags)).setReg .q .r10 (s.regs.get .r10 - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i201,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i201Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i201 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 - (1)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i201Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i125Step {s : Cpu} (h : s.ms = none) :
    X86.step i125 s = (s.setReg .q .rdx (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i125,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i125Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i125 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rax) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i125Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i152Step {s : Cpu} (h : s.ms = none) :
    X86.step i152 s = (s.setReg .q .r11 (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i152,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i152Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i152 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.regs.get .rax) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i152Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i155Step {s : Cpu} (h : s.ms = none) :
    X86.step i155 s = (s.setReg .q .rsi (1000000000)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i155,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i155Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i155 s) :
    At e b (i+5) mem ∧ b.regs.get .rsi = (1000000000) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i155Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i168Step {s : Cpu} (h : s.ms = none) :
    X86.step i168 s = (s.setReg .q .rax (32000000000)).setRip (s.rip + 10) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i168,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i168Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i168 s) :
    At e b (i+10) mem ∧ b.regs.get .rax = (32000000000) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i168Step h.live]
  refine ⟨h.same (len := 10) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i183Step {s : Cpu} (h : s.ms = none) :
    X86.step i183 s = (s.setReg .q .r11 (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i183,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i183Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i183 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.regs.get .rax) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i183Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem i27Step {s : Cpu} (h : s.ms = none) :
    X86.step i27 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& s.regs.get .r10) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i27Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i27 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& s.regs.get .r10) s.undefBit.1 s.flags)).flags := by
  rw [hb,i27Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i113Step {s : Cpu} (h : s.ms = none) :
    X86.step i113 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& s.regs.get .r10) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i113,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i113Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i113 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& s.regs.get .r10) s.undefBit.1 s.flags)).flags := by
  rw [hb,i113Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i51Step {s : Cpu} (h : s.ms = none) :
    X86.step i51 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i51,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i51Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i51 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i51Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i135Step {s : Cpu} (h : s.ms = none) :
    X86.step i135 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i135,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i135Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i135 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i135Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i147Step {s : Cpu} (h : s.ms = none) :
    X86.step i147 s = (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i147,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i147Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i147 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .rax) s.flags)).flags := by
  rw [hb,i147Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i178Step {s : Cpu} (h : s.ms = none) :
    X86.step i178 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i178,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i178Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i178 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i178Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump30 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 30 mem) (ht : t = step i30 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 86 else 32) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 32 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (54) = e.base + addr 86 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (54)) = true := by
    rw [jump]
    exact (img.2 ⟨86,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 86 else e.base+addr 32} := by
    rw [ht,i30,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump45 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 45 mem) (ht : t = step i45 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 217 else 51) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 51 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (166) = e.base + addr 217 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (166)) = true := by
    rw [jump]
    exact (img.2 ⟨217,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 217 else e.base+addr 51} := by
    rw [ht,i45,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump54 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 54 mem) (ht : t = step i54 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 69 else 56) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 56 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (13) = e.base + addr 69 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (13)) = true := by
    rw [jump]
    exact (img.2 ⟨69,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 69 else e.base+addr 56} := by
    rw [ht,i54,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump63 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 63 mem) (ht : t = step i63 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 217 else 69) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 69 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (148) = e.base + addr 217 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (148)) = true := by
    rw [jump]
    exact (img.2 ⟨217,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 217 else e.base+addr 69} := by
    rw [ht,i63,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump116 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 116 mem) (ht : t = step i116 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 207 else 118) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 118 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (89) = e.base + addr 207 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (89)) = true := by
    rw [jump]
    exact (img.2 ⟨207,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 207 else e.base+addr 118} := by
    rw [ht,i116,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump138 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 138 mem) (ht : t = step i138 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 152 else 140) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 140 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (12) = e.base + addr 152 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (12)) = true := by
    rw [jump]
    exact (img.2 ⟨152,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 152 else e.base+addr 140} := by
    rw [ht,i138,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump150 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 150 mem) (ht : t = step i150 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 190 else 152) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 152 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (38) = e.base + addr 190 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (38)) = true := by
    rw [jump]
    exact (img.2 ⟨190,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 190 else e.base+addr 152} := by
    rw [ht,i150,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump181 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 181 mem) (ht : t = step i181 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 186 else 183) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 183 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (3) = e.base + addr 186 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (3)) = true := by
    rw [jump]
    exact (img.2 ⟨186,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 186 else e.base+addr 183} := by
    rw [ht,i181,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump84 {e : Env} {s t : Cpu} {a : Args} (hg : (shape a).late = false) {mem : Mem}
    (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 84 mem)
    (ht : t = step i84 s) : At e t 27 mem ∧ t.regs = s.regs := by
  have loc : s.rip + addr 2 + (-59) = e.base + addr 27 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 2 + (-59)) = true := by
    rw [loc];exact (img.2 ⟨27,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  rw [ht,i84,step_jmp_rel (-59) h.live canon,loc]
  exact ⟨⟨h.live,rfl,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩
private theorem jump205 {e : Env} {s t : Cpu} {a : Args} (hg : (shape a).late = false) {mem : Mem}
    (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 205 mem)
    (ht : t = step i205 s) : At e t 113 mem ∧ t.regs = s.regs := by
  have loc : s.rip + addr 2 + (-94) = e.base + addr 113 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 2 + (-94)) = true := by
    rw [loc];exact (img.2 ⟨113,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  rw [ht,i205,step_jmp_rel (-94) h.live canon,loc]
  exact ⟨⟨h.live,rfl,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩
private theorem i224Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i224Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i224Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i214Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i214Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i214Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i160Step {s : Cpu} (h : s.ms = none) :
    X86.step i160 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i160,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i160Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i160 s) :
    At e b (i+2) mem ∧ b.regs.get .rdx = (0) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i160Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem divide {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 162 mem) (hb : b = step i162 s) (hrdx : s.regs.get .rdx = 0#64)
    (hdnz : s.regs.get .rsi ≠ 0#64) :
    At e b 165 mem ∧ b.regs.get .rdx = addr ((s.regs.get .rax).toNat % (s.regs.get .rsi).toNat) ∧
    ∀ g, g ≠ .rax → g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb]
  have hlive := h.live
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 3#64) (.reg .rsi) =
      s.regs.get .rsi := by
    exact getReg_q ..
  have hcnz : (s.regs.get .rsi).toNat ≠ 0 := by
    intro h0
    apply hdnz
    apply BitVec.eq_of_toNat_eq
    simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rsi)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rsi).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rsi).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rsi).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .rsi).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i162 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rsi)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, hstop, i162, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  have keep : ∀ g, g ≠ .rax → g ≠ .rdx → (step i162 s).regs.get g = s.regs.get g := by
    rw [heq,hdiv]
    intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]
  rw [heq,hdiv] at keep
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,keep⟩
  · intro g a _ _ _ _ _ _ d _
    exact keep g a d
  · rfl

def success (e : Env) (a : Args) : Path := ⟨(e.base+addr 207,i207) :: (e.base+addr 214,zeroStatus) :: (e.base+addr 216,returnInstr) :: [],⟨true,addr a.out,8⟩ :: returnData e⟩
def stop (e : Env) (a : Args) : Path := ⟨(e.base+addr 217,i217) :: (e.base+addr 224,zeroStatus) :: (e.base+addr 226,returnInstr) :: [],⟨true,addr a.out,8⟩ :: returnData e⟩
def clampPath (e : Env) (a : Args) (i : Nat) (tail : Path) :=
  prefixPath ((e.base+addr 178,i178) :: (e.base+addr 181,i181) :: []) []
    (if ¬cap a i < a.bal i - a.bal i % 1000000000 then prefixPath ((e.base+addr 186,i186) :: []) [⟨true,addr (cell a i),8⟩] tail else prefixPath ((e.base+addr 183,i183) :: (e.base+addr 186,i186) :: []) [⟨true,addr (cell a i),8⟩] tail)
def changePath (e : Env) (a : Args) (i : Nat) (tail : Path) :=
  prefixPath ((e.base+addr 152,i152) :: (e.base+addr 155,i155) :: (e.base+addr 160,i160) :: (e.base+addr 162,i162) :: (e.base+addr 165,i165) :: (e.base+addr 168,i168) :: []) []
     (clampPath e a i tail)
def payLog (e : Env) (a : Args) (i : Nat) : Nat → Path
  | 0 => prefixPath ((e.base+addr 113,i113) :: (e.base+addr 116,i116) :: []) [] (success e a)
  | n+1 =>
    let tail := prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n)
    prefixPath ((e.base+addr 113,i113) :: (e.base+addr 116,i116) :: (e.base+addr 118,i118) :: (e.base+addr 121,i121) :: (e.base+addr 125,i125) :: (e.base+addr 128,i128) :: (e.base+addr 135,i135) :: (e.base+addr 138,i138) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩]
      (if 250000000 + a.bal i < a.eff i then changePath e a i tail else
        prefixPath ((e.base+addr 140,i140) :: (e.base+addr 147,i147) :: (e.base+addr 150,i150) :: []) [] (if ¬1250000000 + a.eff i < a.bal i then tail else changePath e a i tail))
def checkLog (e : Env) (a : Args) (i : Nat) : Nat → Path
  | 0 => prefixPath ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 86,(i86 (shape a))) :: (e.base+addr 93,i93) :: (e.base+addr 96,(i96 (shape a))) :: (e.base+addr 103,i103) :: (e.base+addr 106,(i106 (shape a))) :: []) [⟨false,addr (headAt a),8⟩,⟨false,addr (headAt a+16),8⟩,⟨false,addr (headAt a+8),8⟩] (payLog e a 0 a.count)
  | n+1 =>
    let tail := prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)
    prefixPath ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 32,i32) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 45,i45) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] (if ¬250000000 + a.bal i < 2^64 then stop e a else
      prefixPath ((e.base+addr 51,i51) :: (e.base+addr 54,i54) :: []) [] (if 250000000 + a.bal i < a.eff i then tail else
        prefixPath ((e.base+addr 56,i56) :: (e.base+addr 63,i63) :: []) [] (if ¬1250000000 + a.eff i < 2^64 then stop e a else tail)))
def path (e : Env) (a : Args) := prefixPath ((e.base+addr 0,(i0 (shape a))) :: (e.base+addr 7,i7) :: (e.base+addr 10,(i10 (shape a))) :: (e.base+addr 17,i17) :: (e.base+addr 20,(i20 (shape a))) :: []) [⟨false,addr (headAt a),8⟩,⟨false,addr (headAt a+16),8⟩,⟨false,addr (headAt a+8),8⟩] (checkLog e a 0 a.count)
private structure Paying (a : Args) (i n : Nat) (s : Cpu) : Prop where
  cur : s.regs.get .r8 = addr (cursor a i)
  bal : s.regs.get .r9 = addr (funds a i)
  cnt : s.regs.get .r10 = addr (n)
  dst : s.regs.get .rcx = addr (a.out)
private structure Checking (a : Args) (i n : Nat) (s : Cpu) : Prop where
  cur : s.regs.get .r8 = addr (cursor a i)
  bal : s.regs.get .r9 = addr (funds a i)
  cnt : s.regs.get .r10 = addr (n)
  dst : s.regs.get .rcx = addr (a.out)
  st : s.regs.get .rdi = addr (a.state)

private theorem finish207 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (s207 : Cpu) (H207 : At e s207 207 mem) (dst : s207.regs.get .rcx = addr a.out)
    (ok : allValid a) (paid : Applied m a a.count mem.read) :
    Tracks e m a s207 (success e a) := by
  obtain ⟨s214,eq207⟩ : ∃ t, t = step i207 s207 := ⟨_,rfl⟩
  have loc207 : s207.regs.get .rcx + addr 0 = addr (a.out) := by
    rw [dst,← BitVec.ofNat_add] <;> rfl
  have obs207 : accessOf i207 s207 = [⟨true,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i207,Ea.addr,Ea.offset] <;> simpa [addr] using loc207

  have H214 : At e s214 214 s214.mem := by
    rw [eq207,i207Step H207.live]
    exact ⟨H207.live,by rw [Cpu.setRip_rip,H207.pc,BitVec.add_assoc];rfl,rfl,H207.regs,H207.direction,H207.fp⟩
  have mem207 : s214.mem = s207.mem.writeSize .q (addr (a.out)) (addr (0)) := by
    rw [eq207,i207Step H207.live,loc207] <;> rfl
  obtain ⟨img214,wr⟩ := write ha (old := s207.mem) (by rw [H207.memory];exact img) (a.out) (0)
    he.outFit (by decide) (fun _ h => .inl h)
  rw [← mem207] at img214 wr
  rw [H207.memory] at wr
  obtain ⟨s216,eq214⟩ : ∃ t, t = step zeroStatus s214 := ⟨_,rfl⟩
  obtain ⟨H216,set214,keep214⟩ := i214Write H214 eq214
  have post : Post m a (s216.regs.get .rax).toNat s214.mem.read := by
    rw [set214]
    exact paid.finish he ok wr
  have rest := done he ha 216 (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by unfold lengthOf;rw [hg];decide) s216 H216 img214 post
  have run214 := prepend ha H214 img214 (op := zeroStatus) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq214 rfl rfl rfl (items := []) rfl rest
  have run207 := prepend ha H207 (by rw [H207.memory];exact img) (op := i207) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq207 rfl rfl rfl obs207 run214
  exact run207

private theorem finish217 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (s217 : Cpu) (H217 : At e s217 217 mem) (dst : s217.regs.get .rcx = addr a.out)
    (no : ¬allValid a) (orig : mem.read = m) :
    Tracks e m a s217 (stop e a) := by
  obtain ⟨s224,eq217⟩ : ∃ t, t = step i217 s217 := ⟨_,rfl⟩
  have loc217 : s217.regs.get .rcx + addr 0 = addr (a.out) := by
    rw [dst,← BitVec.ofNat_add] <;> rfl
  have obs217 : accessOf i217 s217 = [⟨true,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i217,Ea.addr,Ea.offset] <;> simpa [addr] using loc217

  have H224 : At e s224 224 s224.mem := by
    rw [eq217,i217Step H217.live]
    exact ⟨H217.live,by rw [Cpu.setRip_rip,H217.pc,BitVec.add_assoc];rfl,rfl,H217.regs,H217.direction,H217.fp⟩
  have mem217 : s224.mem = s217.mem.writeSize .q (addr (a.out)) (addr (4)) := by
    rw [eq217,i217Step H217.live,loc217] <;> rfl
  obtain ⟨img224,wr⟩ := write ha (old := s217.mem) (by rw [H217.memory];exact img) (a.out) (4)
    he.outFit (by decide) (fun _ h => .inl h)
  rw [← mem217] at img224 wr
  rw [H217.memory] at wr
  obtain ⟨s226,eq224⟩ : ∃ t, t = step zeroStatus s224 := ⟨_,rfl⟩
  obtain ⟨H226,set224,keep224⟩ := i224Write H224 eq224
  rw [orig] at wr
  unfold allValid validThrough at no
  obtain ⟨i,bad⟩ := Classical.not_forall.mp no
  have hi : i < a.count := Classical.byContradiction (fun n => bad (fun h => False.elim (n h)))
  have post : Post m a (s226.regs.get .rax).toNat s224.mem.read := by
    rw [set224]
    exact finishError hi (fun hs => bad (fun _ => hs)) wr
  have rest := done he ha 226 (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by unfold lengthOf;rw [hg];decide) s226 H226 img224 post
  have run224 := prepend ha H224 img224 (op := zeroStatus) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq224 rfl rfl rfl (items := []) rfl rest
  have run217 := prepend ha H217 (by rw [H217.memory];exact img) (op := i217) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq217 rfl rfl rfl obs217 run224
  exact run217
private theorem advance {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (hg : (shape a).late = false) {i n : Nat} {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (next : Applied m a (i+1) mem.read)
    (s190 : Cpu) (H190 : At e s190 190 mem) (l : Paying a i (n+1) s190) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Applied m a (i+1) mem.read →
      ∀ s, At e s 113 mem → Paying a (i+1) n s → Tracks e m a s (payLog e a (i+1) n)) :
    Tracks e m a s190 (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n)) := by
  obtain ⟨s197,eq190⟩ : ∃ t, t = step i190 s190 := ⟨_,rfl⟩
  obtain ⟨H197,set190,keep190⟩ := i190Write H190 eq190
  obtain ⟨s201,eq197⟩ : ∃ t, t = step i197 s197 := ⟨_,rfl⟩
  obtain ⟨H201,set197,keep197⟩ := i197Write H197 eq197
  obtain ⟨s205,eq201⟩ : ∃ t, t = step i201 s201 := ⟨_,rfl⟩
  obtain ⟨H205,set201,keep201⟩ := i201Write H201 eq201
  obtain ⟨s207,eq205⟩ : ∃ t, t = step i205 s205 := ⟨_,rfl⟩
  obtain ⟨H207,regs205⟩ := jump205 hg img H205 eq205
  have cur : s207.regs.get .r8 = addr (cursor a (i+1)) := by
    rw [regs205,keep201 .r8 (by decide),keep197 .r8 (by decide),set190,l.cur,show cursor a (i+1) = cursor a i+128 by unfold cursor;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have bal : s207.regs.get .r9 = addr (funds a (i+1)) := by
    rw [regs205,keep201 .r9 (by decide),set197,keep190 _ (by decide),l.bal,show funds a (i+1) = funds a i+8 by unfold funds;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have cnt : s207.regs.get .r10 = addr n := by
    rw [regs205,set201,keep197 .r10 (by decide),keep190 .r10 (by decide),l.cnt]
    unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
  have rest := cont _ img next _ H207 ⟨cur,bal,cnt,by rw [regs205,keep201 .rcx (by decide),keep197 .rcx (by decide),keep190 .rcx (by decide),l.dst]⟩
  have run205 := prepend ha H205 (by rw [H205.memory];exact img) (op := i205) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq205 rfl rfl rfl (items := []) rfl rest
  have run201 := prepend ha H201 (by rw [H201.memory];exact img) (op := i201) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq201 rfl rfl rfl (items := []) rfl run205
  have run197 := prepend ha H197 (by rw [H197.memory];exact img) (op := i197) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq197 rfl rfl rfl (items := []) rfl run201
  have run190 := prepend ha H190 (by rw [H190.memory];exact img) (op := i190) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq190 rfl rfl rfl (items := []) rfl run197
  exact run190
private theorem advanceCheck {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (hg : (shape a).late = false) {i n : Nat} (next : validThrough a (i+1))
    (s69 : Cpu) (H69 : At e s69 69 e.cpu.mem) (l : Checking a i (n+1) s69) (cont : validThrough a (i+1) → ∀ s, At e s 27 e.cpu.mem → Checking a (i+1) n s →
      Tracks e m a s (checkLog e a (i+1) n)) :
    Tracks e m a s69 (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)) := by
  obtain ⟨s76,eq69⟩ : ∃ t, t = step i69 s69 := ⟨_,rfl⟩
  obtain ⟨H76,set69,keep69⟩ := i69Write H69 eq69
  obtain ⟨s80,eq76⟩ : ∃ t, t = step i76 s76 := ⟨_,rfl⟩
  obtain ⟨H80,set76,keep76⟩ := i76Write H76 eq76
  obtain ⟨s84,eq80⟩ : ∃ t, t = step i80 s80 := ⟨_,rfl⟩
  obtain ⟨H84,set80,keep80⟩ := i80Write H80 eq80
  obtain ⟨s86,eq84⟩ : ∃ t, t = step i84 s84 := ⟨_,rfl⟩
  obtain ⟨H86,regs84⟩ := jump84 hg (by rw [← ha.1.loaded];exact ha.2.loaded) H84 eq84
  have cur : s86.regs.get .r8 = addr (cursor a (i+1)) := by
    rw [regs84,keep80 .r8 (by decide),keep76 .r8 (by decide),set69,l.cur,show cursor a (i+1) = cursor a i+128 by unfold cursor;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have bal : s86.regs.get .r9 = addr (funds a (i+1)) := by
    rw [regs84,keep80 .r9 (by decide),set76,keep69 _ (by decide),l.bal,show funds a (i+1) = funds a i+8 by unfold funds;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have cnt : s86.regs.get .r10 = addr n := by
    rw [regs84,set80,keep76 .r10 (by decide),keep69 .r10 (by decide),l.cnt]
    unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
  have rest := cont next _ H86 ⟨cur,bal,cnt,by rw [regs84,keep80 .rcx (by decide),keep76 .rcx (by decide),keep69 .rcx (by decide),l.dst],by rw [regs84,keep80 .rdi (by decide),keep76 .rdi (by decide),keep69 .rdi (by decide),l.st]⟩
  have run84 := prepend ha H84 (loaded ha H84) (op := i84) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq84 rfl rfl rfl (items := []) rfl rest
  have run80 := prepend ha H80 (loaded ha H80) (op := i80) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq80 rfl rfl rfl (items := []) rfl run84
  have run76 := prepend ha H76 (loaded ha H76) (op := i76) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq76 rfl rfl rfl (items := []) rfl run80
  have run69 := prepend ha H69 (loaded ha H69) (op := i69) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq69 rfl rfl rfl (items := []) rfl run76
  exact run69

private theorem storeTarget {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = false) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Applied m a i mem.read)
    (s186 : Cpu) (H186 : At e s186 186 mem) (l : Paying a i (n+1) s186)
    (outside : leaves (a.bal i) (a.eff i)) (val186 : s186.regs.get .r11 = addr (target a i)) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Applied m a (i+1) mem.read →
      ∀ s, At e s 113 mem → Paying a (i+1) n s → Tracks e m a s (payLog e a (i+1) n)) :
    Tracks e m a s186 (prefixPath ((e.base+addr 186,i186) :: []) [⟨true,addr (cell a i),8⟩] (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n))) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hr := he.row hi
  obtain ⟨s190,eq186⟩ : ∃ t, t = step i186 s186 := ⟨_,rfl⟩
  have loc186 : s186.regs.get .r8 + addr 80 = addr (cell a i) := by
    rw [l.cur,← BitVec.ofNat_add] <;> rfl
  have obs186 : accessOf i186 s186 = [⟨true,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i186,Ea.addr,Ea.offset] <;> simpa [addr] using loc186
  have regs186 : s190.regs = s186.regs := by rw [eq186,i186Step H186.live];rfl
  have H190 : At e s190 190 s190.mem := by
    rw [eq186,i186Step H186.live]
    exact ⟨H186.live,by rw [Cpu.setRip_rip,H186.pc,BitVec.add_assoc];rfl,rfl,H186.regs,H186.direction,H186.fp⟩
  have mem186 : s190.mem = s186.mem.writeSize .q (addr (cell a i)) (addr (target a i)) := by
    rw [eq186,i186Step H186.live,loc186,val186] <;> rfl
  obtain ⟨img190,wr⟩ := write ha (old := s186.mem) (by rw [H186.memory];exact img) (cell a i) (target a i)
    (by unfold Fits cell;omega) (by rw [rounded outside];omega) (fun _ h => .inr ⟨i,hi,h⟩)
  rw [← mem186] at img190 wr
  rw [H186.memory] at wr
  have rest := advance ha hg img190 (paid.step he hi wr)
    _ H190 ⟨by rw [regs186,l.cur],by rw [regs186,l.bal],by rw [regs186,l.cnt],by rw [regs186,l.dst]⟩ cont
  have run186 := prepend ha H186 (by rw [H186.memory];exact img) (op := i186) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq186 rfl rfl rfl obs186 rest
  exact run186

private theorem clamp {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = false) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Applied m a i mem.read)
    (s178 : Cpu) (H178 : At e s178 178 mem) (l : Paying a i (n+1) s178)
    (outside : leaves (a.bal i) (a.eff i))
    (amount : s178.regs.get .r11 = addr (a.bal i - a.bal i % 1000000000)) (limit : s178.regs.get .rax = addr (cap a i)) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Applied m a (i+1) mem.read →
      ∀ s, At e s 113 mem → Paying a (i+1) n s → Tracks e m a s (payLog e a (i+1) n)) :
    Tracks e m a s178 (clampPath e a i (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n))) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hr := he.row hi
  have hc : cap a i < 2^64 := by unfold cap;split <;> decide
  obtain ⟨s181,eq178⟩ : ∃ t, t = step i178 s178 := ⟨_,rfl⟩
  obtain ⟨H181,regs178,flags178⟩ := i178Write H178 eq178
  obtain ⟨s183,eq181⟩ : ∃ t, t = step i181 s181 := ⟨_,rfl⟩
  obtain ⟨H183,regs181⟩ := jump181 ha hg img H181 eq181 (¬cap a i < a.bal i - a.bal i % 1000000000) (by
    rw [flags178]
    change Cc.eval .ae (Flags.sub .q _ _ _) = _
    rw [above,amount,limit,valNat hc,valNat (by omega)])
  have rest : Tracks e m a s183
      (if ¬cap a i < a.bal i - a.bal i % 1000000000 then prefixPath ((e.base+addr 186,i186) :: []) [⟨true,addr (cell a i),8⟩] (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n)) else prefixPath ((e.base+addr 183,i183) :: (e.base+addr 186,i186) :: []) [⟨true,addr (cell a i),8⟩] (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n))) := by
    refine choose H183 ?_ ?_
    · intro enough hx
      exact storeTarget he ha hg count img paid _ hx ⟨by rw [regs181,regs178,l.cur],by rw [regs181,regs178,l.bal],by rw [regs181,regs178,l.cnt],by rw [regs181,regs178,l.dst]⟩ outside
        (by rw [regs181,regs178,amount,rounded outside,Nat.min_eq_left (by omega)]) cont
    · intro little H183
      obtain ⟨s186,eq183⟩ : ∃ t, t = step i183 s183 := ⟨_,rfl⟩
      obtain ⟨H186,set183,keep183⟩ := i183Write H183 eq183
      have rest := storeTarget he ha hg count img paid _ H186 ⟨by rw [keep183 .r8 (by decide),regs181,regs178,l.cur],by rw [keep183 .r9 (by decide),regs181,regs178,l.bal],by rw [keep183 .r10 (by decide),regs181,regs178,l.cnt],by rw [keep183 .rcx (by decide),regs181,regs178,l.dst]⟩ outside
        (by rw [set183,regs181,regs178,limit,rounded outside,Nat.min_eq_right (by omega)]) cont
      have run183 := prepend ha H183 (by rw [H183.memory];exact img) (op := i183) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq183 rfl rfl rfl (items := []) rfl rest
      exact run183
  have run181 := prepend ha H181 (by rw [H181.memory];exact img) (op := i181) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq181 rfl rfl rfl (items := []) rfl rest
  have run178 := prepend ha H178 (by rw [H178.memory];exact img) (op := i178) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq178 rfl rfl rfl (items := []) rfl run181
  exact run178

private theorem adjustRow {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = false) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Applied m a i mem.read)
    (s152 : Cpu) (H152 : At e s152 152 mem) (l : Paying a i (n+1) s152)
    (outside : leaves (a.bal i) (a.eff i)) (balance : s152.regs.get .rax = addr (a.bal i)) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Applied m a (i+1) mem.read →
      ∀ s, At e s 113 mem → Paying a (i+1) n s → Tracks e m a s (payLog e a (i+1) n)) :
    Tracks e m a s152 (changePath e a i (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n))) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hr := he.row hi
  obtain ⟨s155,eq152⟩ : ∃ t, t = step i152 s152 := ⟨_,rfl⟩
  obtain ⟨H155,set152,keep152⟩ := i152Write H152 eq152
  obtain ⟨s160,eq155⟩ : ∃ t, t = step i155 s155 := ⟨_,rfl⟩
  obtain ⟨H160,set155,keep155⟩ := i155Write H155 eq155
  obtain ⟨s162,eq160⟩ : ∃ t, t = step i160 s160 := ⟨_,rfl⟩
  obtain ⟨H162,set160,keep160⟩ := i160Write H160 eq160
  obtain ⟨s165,eq162⟩ : ∃ t, t = step i162 s162 := ⟨_,rfl⟩
  have divisor : s162.regs.get .rsi = addr 1000000000 := by rw [keep160 _ (by decide),set155];rfl
  obtain ⟨H165,set162,keep162⟩ := divide H162 eq162 set160 (by rw [divisor];decide)
  have rem : s165.regs.get .rdx = addr (a.bal i % 1000000000) := by
    rw [set162,divisor,keep160 _ (by decide),keep155 _ (by decide),keep152 _ (by decide),balance,
      valNat (by omega),valNat (by decide)]
  obtain ⟨s168,eq165⟩ : ∃ t, t = step i165 s165 := ⟨_,rfl⟩
  obtain ⟨H168,set165,keep165⟩ := i165Write H165 eq165
  obtain ⟨s178,eq168⟩ : ∃ t, t = step i168 s168 := ⟨_,rfl⟩
  obtain ⟨H178,set168,keep168⟩ := i168Write H168 eq168
  have price : s178.regs.get .r11 = addr (a.bal i - a.bal i % 1000000000) := by
    rw [keep168 _ (by decide),set165,rem,keep162 .r11 (by decide) (by decide),keep160 .r11 (by decide),keep155 .r11 (by decide),set152,balance]
    have := Nat.mod_le (a.bal i) 1000000000
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub,valNat (by omega),valNat (by omega),valNat (by omega)]
    omega
  have rest := clamp he ha hg count img paid _ H178 ⟨by rw [keep168 .r8 (by decide),keep165 .r8 (by decide),keep162 .r8 (by decide) (by decide),keep160 .r8 (by decide),keep155 .r8 (by decide),keep152 .r8 (by decide),l.cur],by rw [keep168 .r9 (by decide),keep165 .r9 (by decide),keep162 .r9 (by decide) (by decide),keep160 .r9 (by decide),keep155 .r9 (by decide),keep152 .r9 (by decide),l.bal],by rw [keep168 .r10 (by decide),keep165 .r10 (by decide),keep162 .r10 (by decide) (by decide),keep160 .r10 (by decide),keep155 .r10 (by decide),keep152 .r10 (by decide),l.cnt],by rw [keep168 .rcx (by decide),keep165 .rcx (by decide),keep162 .rcx (by decide) (by decide),keep160 .rcx (by decide),keep155 .rcx (by decide),keep152 .rcx (by decide),l.dst]⟩ outside price
    (by rw [set168,show cap a i = 32000000000 from ite_eq_right (fun h => Bool.noConfusion (hg.symm.trans h.1))];rfl) cont
  have run168 := prepend ha H168 (by rw [H168.memory];exact img) (op := i168) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq168 rfl rfl rfl (items := []) rfl rest
  have run165 := prepend ha H165 (by rw [H165.memory];exact img) (op := i165) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq165 rfl rfl rfl (items := []) rfl run168
  have run162 := prepend ha H162 (by rw [H162.memory];exact img) (op := i162) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq162 rfl rfl rfl (items := []) rfl run165
  have run160 := prepend ha H160 (by rw [H160.memory];exact img) (op := i160) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq160 rfl rfl rfl (items := []) rfl run162
  have run155 := prepend ha H155 (by rw [H155.memory];exact img) (op := i155) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq155 rfl rfl rfl (items := []) rfl run160
  have run152 := prepend ha H152 (by rw [H152.memory];exact img) (op := i152) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq152 rfl rfl rfl (items := []) rfl run155
  exact run152

private theorem applyRow {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = false) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Applied m a i mem.read)
    (s118 : Cpu) (H118 : At e s118 118 mem) (l : Paying a i (n+1) s118)
    (ok : allValid a) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Applied m a (i+1) mem.read →
      ∀ s, At e s 113 mem → Paying a (i+1) n s → Tracks e m a s (payLog e a (i+1) n)) :
    Tracks e m a s118 (prefixPath ((e.base+addr 118,i118) :: (e.base+addr 121,i121) :: (e.base+addr 125,i125) :: (e.base+addr 128,i128) :: (e.base+addr 135,i135) :: (e.base+addr 138,i138) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] (if 250000000 + a.bal i < a.eff i then changePath e a i (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n)) else (prefixPath ((e.base+addr 140,i140) :: (e.base+addr 147,i147) :: (e.base+addr 150,i150) :: []) [] (if ¬1250000000 + a.eff i < a.bal i then (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n)) else changePath e a i (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n)))))) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hr := he.row hi
  have sums := ok i hi
  unfold safe at sums
  obtain ⟨s121,eq118⟩ : ∃ t, t = step i118 s118 := ⟨_,rfl⟩
  obtain ⟨H121,set118,keep118⟩ := i118Write H118 eq118
  obtain ⟨s125,eq121⟩ : ∃ t, t = step i121 s121 := ⟨_,rfl⟩
  obtain ⟨H125,set121,keep121⟩ := i121Write H121 eq121
  have loc118 : s118.regs.get .r9 + addr 0 = addr (funds a i) := by rw [l.bal,← BitVec.ofNat_add,Nat.add_zero]
  have obs118 : accessOf i118 s118 = [⟨false,addr (funds a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i118,Ea.addr,Ea.offset] <;> simpa [addr] using loc118
  have val118 : s121.regs.get .rax = addr (a.bal i) := by
    rw [set118,loc118,H118.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),(paid.reads he hi).1]
  have loc121 : s121.regs.get .r8 + addr 80 = addr (cell a i) := by rw [keep118 _ (by decide),l.cur,← BitVec.ofNat_add];rfl
  have obs121 : accessOf i121 s121 = [⟨false,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i121,Ea.addr,Ea.offset] <;> simpa [addr] using loc121
  have val121 : s125.regs.get .r11 = addr (a.eff i) := by
    rw [set121,loc121,H121.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;unfold cell;omega),(paid.reads he hi).2.1]
  obtain ⟨s128,eq125⟩ : ∃ t, t = step i125 s125 := ⟨_,rfl⟩
  obtain ⟨H128,set125,keep125⟩ := i125Write H125 eq125
  obtain ⟨s135,eq128⟩ : ∃ t, t = step i128 s128 := ⟨_,rfl⟩
  obtain ⟨H135,set128,keep128⟩ := i128Write H128 eq128
  have seed128 : s128.regs.get .rdx = addr (a.bal i) := by rw [set125,keep121 _ (by decide),val118]
  have sum128 : s135.regs.get .rdx = addr (250000000 + a.bal i) := by
    rw [set128,seed128,Nat.add_comm 250000000]
    unfold addr;rw [BitVec.ofNat_add];rfl
  obtain ⟨s138,eq135⟩ : ∃ t, t = step i135 s135 := ⟨_,rfl⟩
  obtain ⟨H138,regs135,flags135⟩ := i135Write H135 eq135
  obtain ⟨s140,eq138⟩ : ∃ t, t = step i138 s138 := ⟨_,rfl⟩
  obtain ⟨H140,regs138⟩ := jump138 ha hg img H138 eq138 (250000000 + a.bal i < a.eff i) (by
    rw [flags135];change Cc.eval .b (Flags.sub .q _ _ _) = _
    rw [below,sum128,keep128 _ (by decide),keep125 _ (by decide),val121,valNat (by omega),valNat (by omega)])
  have rest : Tracks e m a s140 (if 250000000 + a.bal i < a.eff i then changePath e a i (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n)) else (prefixPath ((e.base+addr 140,i140) :: (e.base+addr 147,i147) :: (e.base+addr 150,i150) :: []) [] (if ¬1250000000 + a.eff i < a.bal i then (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n)) else changePath e a i (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n))))) := by
    refine choose H140 ?_ ?_
    · intro down hx
      exact adjustRow he ha hg count img paid _ hx ⟨by rw [regs138,regs135,keep128 .r8 (by decide),keep125 .r8 (by decide),keep121 .r8 (by decide),keep118 .r8 (by decide),l.cur],by rw [regs138,regs135,keep128 .r9 (by decide),keep125 .r9 (by decide),keep121 .r9 (by decide),keep118 .r9 (by decide),l.bal],by rw [regs138,regs135,keep128 .r10 (by decide),keep125 .r10 (by decide),keep121 .r10 (by decide),keep118 .r10 (by decide),l.cnt],by rw [regs138,regs135,keep128 .rcx (by decide),keep125 .rcx (by decide),keep121 .rcx (by decide),keep118 .rcx (by decide),l.dst]⟩ (Or.inl (by omega))
        (by rw [regs138,regs135,keep128 .rax (by decide),keep125 .rax (by decide),keep121 .rax (by decide),val118]) cont
    · intro down H140
      obtain ⟨s147,eq140⟩ : ∃ t, t = step i140 s140 := ⟨_,rfl⟩
      obtain ⟨H147,set140,keep140⟩ := i140Write H140 eq140
      have seed140 : s140.regs.get .r11 = addr (a.eff i) := by rw [regs138,regs135,keep128 .r11 (by decide),keep125 .r11 (by decide),val121]
      have sum140 : s147.regs.get .r11 = addr (1250000000 + a.eff i) := by
        rw [set140,seed140,Nat.add_comm 1250000000]
        unfold addr;rw [BitVec.ofNat_add];rfl
      obtain ⟨s150,eq147⟩ : ∃ t, t = step i147 s147 := ⟨_,rfl⟩
      obtain ⟨H150,regs147,flags147⟩ := i147Write H147 eq147
      obtain ⟨s152,eq150⟩ : ∃ t, t = step i150 s150 := ⟨_,rfl⟩
      obtain ⟨H152,regs150⟩ := jump150 ha hg img H150 eq150 (¬1250000000 + a.eff i < a.bal i) (by
        rw [flags147];change Cc.eval .ae (Flags.sub .q _ _ _) = _
        rw [above,sum140,keep140 .rax (by decide),regs138,regs135,keep128 .rax (by decide),keep125 .rax (by decide),keep121 .rax (by decide),val118,valNat (by omega),valNat (by omega)])
      have rest : Tracks e m a s152 (if ¬1250000000 + a.eff i < a.bal i then (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n)) else changePath e a i (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n))) := by
        refine choose H152 ?_ ?_
        · intro no hx
          exact advance ha hg img (paid.stay he hi (by unfold leaves;omega)) _ hx ⟨by rw [regs150,regs147,keep140 .r8 (by decide),regs138,regs135,keep128 .r8 (by decide),keep125 .r8 (by decide),keep121 .r8 (by decide),keep118 .r8 (by decide),l.cur],by rw [regs150,regs147,keep140 .r9 (by decide),regs138,regs135,keep128 .r9 (by decide),keep125 .r9 (by decide),keep121 .r9 (by decide),keep118 .r9 (by decide),l.bal],by rw [regs150,regs147,keep140 .r10 (by decide),regs138,regs135,keep128 .r10 (by decide),keep125 .r10 (by decide),keep121 .r10 (by decide),keep118 .r10 (by decide),l.cnt],by rw [regs150,regs147,keep140 .rcx (by decide),regs138,regs135,keep128 .rcx (by decide),keep125 .rcx (by decide),keep121 .rcx (by decide),keep118 .rcx (by decide),l.dst]⟩ cont
        · intro yes hx
          exact adjustRow he ha hg count img paid _ hx ⟨by rw [regs150,regs147,keep140 .r8 (by decide),regs138,regs135,keep128 .r8 (by decide),keep125 .r8 (by decide),keep121 .r8 (by decide),keep118 .r8 (by decide),l.cur],by rw [regs150,regs147,keep140 .r9 (by decide),regs138,regs135,keep128 .r9 (by decide),keep125 .r9 (by decide),keep121 .r9 (by decide),keep118 .r9 (by decide),l.bal],by rw [regs150,regs147,keep140 .r10 (by decide),regs138,regs135,keep128 .r10 (by decide),keep125 .r10 (by decide),keep121 .r10 (by decide),keep118 .r10 (by decide),l.cnt],by rw [regs150,regs147,keep140 .rcx (by decide),regs138,regs135,keep128 .rcx (by decide),keep125 .rcx (by decide),keep121 .rcx (by decide),keep118 .rcx (by decide),l.dst]⟩ (Or.inr (by omega))
            (by rw [regs150,regs147,keep140 .rax (by decide),regs138,regs135,keep128 .rax (by decide),keep125 .rax (by decide),keep121 .rax (by decide),val118]) cont
      have run150 := prepend ha H150 (by rw [H150.memory];exact img) (op := i150) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq150 rfl rfl rfl (items := []) rfl rest
      have run147 := prepend ha H147 (by rw [H147.memory];exact img) (op := i147) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq147 rfl rfl rfl (items := []) rfl run150
      have run140 := prepend ha H140 (by rw [H140.memory];exact img) (op := i140) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq140 rfl rfl rfl (items := []) rfl run147
      exact run140
  have run138 := prepend ha H138 (by rw [H138.memory];exact img) (op := i138) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq138 rfl rfl rfl (items := []) rfl rest
  have run135 := prepend ha H135 (by rw [H135.memory];exact img) (op := i135) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq135 rfl rfl rfl (items := []) rfl run138
  have run128 := prepend ha H128 (by rw [H128.memory];exact img) (op := i128) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq128 rfl rfl rfl (items := []) rfl run135
  have run125 := prepend ha H125 (by rw [H125.memory];exact img) (op := i125) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq125 rfl rfl rfl (items := []) rfl run128
  have run121 := prepend ha H121 (by rw [H121.memory];exact img) (op := i121) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq121 rfl rfl rfl obs121 run125
  have run118 := prepend ha H118 (by rw [H118.memory];exact img) (op := i118) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq118 rfl rfl rfl obs118 run121
  exact run118

private theorem checkRow {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = false) {i n : Nat} (count : i+(n+1) = a.count)
    (s32 : Cpu) (H32 : At e s32 32 e.cpu.mem) (l : Checking a i (n+1) s32)
    (past : validThrough a i) (cont : validThrough a (i+1) → ∀ s, At e s 27 e.cpu.mem → Checking a (i+1) n s →
      Tracks e m a s (checkLog e a (i+1) n)) :
    Tracks e m a s32 (prefixPath ((e.base+addr 32,i32) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 45,i45) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] (if ¬250000000 + a.bal i < 2^64 then stop e a else prefixPath ((e.base+addr 51,i51) :: (e.base+addr 54,i54) :: []) [] (if 250000000 + a.bal i < a.eff i then (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)) else (prefixPath ((e.base+addr 56,i56) :: (e.base+addr 63,i63) :: []) [] (if ¬1250000000 + a.eff i < 2^64 then stop e a else (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n))))))) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hr := he.row hi
  obtain ⟨s35,eq32⟩ : ∃ t, t = step i32 s32 := ⟨_,rfl⟩
  obtain ⟨H35,set32,keep32⟩ := i32Write H32 eq32
  obtain ⟨s39,eq35⟩ : ∃ t, t = step i35 s35 := ⟨_,rfl⟩
  obtain ⟨H39,set35,keep35⟩ := i35Write H35 eq35
  have loc32 : s32.regs.get .r9 + addr 0 = addr (funds a i) := by rw [l.bal,← BitVec.ofNat_add,Nat.add_zero]
  have obs32 : accessOf i32 s32 = [⟨false,addr (funds a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i32,Ea.addr,Ea.offset] <;> simpa [addr] using loc32
  have val32 : s35.regs.get .rax = addr (a.bal i) := by
    rw [set32,loc32,H32.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.balance i hi]
  have loc35 : s35.regs.get .r8 + addr 80 = addr (cell a i) := by rw [keep32 _ (by decide),l.cur,← BitVec.ofNat_add];rfl
  have obs35 : accessOf i35 s35 = [⟨false,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i35,Ea.addr,Ea.offset] <;> simpa [addr] using loc35
  have val35 : s39.regs.get .r11 = addr (a.eff i) := by
    rw [set35,loc35,H35.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;unfold cell;omega),he.effective i hi]
  obtain ⟨s45,eq39⟩ : ∃ t, t = step i39 s39 := ⟨_,rfl⟩
  obtain ⟨H45,set39,keep39⟩ := i39Write H39 eq39
  have seed39 : s39.regs.get .rax = addr (a.bal i) := by rw [keep35 _ (by decide),val32]
  have sum39 : s45.regs.get .rax = addr (250000000 + a.bal i) := by
    rw [set39,seed39,Nat.add_comm 250000000]
    unfold addr;rw [BitVec.ofNat_add];rfl
  obtain ⟨s51,eq45⟩ : ∃ t, t = step i45 s45 := ⟨_,rfl⟩
  obtain ⟨H51,regs45⟩ := jump45 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H45 eq45 (¬250000000 + a.bal i < 2^64) (by
    rw [eq39,i39Step H39.live]
    change Cc.eval .b (Flags.add .q (s39.regs.get .rax) (addr 250000000) s39.flags) = _
    rw [carry,seed39,valNat (by omega),valNat (by decide),Nat.add_comm 250000000])
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  have rest : Tracks e m a s51 (if ¬250000000 + a.bal i < 2^64 then stop e a else prefixPath ((e.base+addr 51,i51) :: (e.base+addr 54,i54) :: []) [] (if 250000000 + a.bal i < a.eff i then (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)) else (prefixPath ((e.base+addr 56,i56) :: (e.base+addr 63,i63) :: []) [] (if ¬1250000000 + a.eff i < 2^64 then stop e a else (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)))))) := by
    refine choose H51 ?_ ?_
    · intro over hx
      exact finish217 he ha hg img _ hx (by rw [regs45,keep39 .rcx (by decide),keep35 .rcx (by decide),keep32 .rcx (by decide),l.dst])
        (fun h => by have := (h i hi).1;omega) (funext ha.2.memory)
    · intro ok H51
      obtain ⟨s54,eq51⟩ : ∃ t, t = step i51 s51 := ⟨_,rfl⟩
      obtain ⟨H54,regs51,flags51⟩ := i51Write H51 eq51
      obtain ⟨s56,eq54⟩ : ∃ t, t = step i54 s54 := ⟨_,rfl⟩
      obtain ⟨H56,regs54⟩ := jump54 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H54 eq54 (250000000 + a.bal i < a.eff i) (by
        rw [flags51];change Cc.eval .b (Flags.sub .q _ _ _) = _
        rw [below,regs45,sum39,keep39 _ (by decide),val35,valNat (by omega),valNat (by omega)])
      have rest : Tracks e m a s56 (if 250000000 + a.bal i < a.eff i then (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)) else (prefixPath ((e.base+addr 56,i56) :: (e.base+addr 63,i63) :: []) [] (if ¬1250000000 + a.eff i < 2^64 then stop e a else (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n))))) := by
        refine choose H56 ?_ ?_
        · intro down hx
          exact advanceCheck ha hg (checkedNext past (by unfold safe;omega)) _ hx ⟨by rw [regs54,regs51,regs45,keep39 .r8 (by decide),keep35 .r8 (by decide),keep32 .r8 (by decide),l.cur],by rw [regs54,regs51,regs45,keep39 .r9 (by decide),keep35 .r9 (by decide),keep32 .r9 (by decide),l.bal],by rw [regs54,regs51,regs45,keep39 .r10 (by decide),keep35 .r10 (by decide),keep32 .r10 (by decide),l.cnt],by rw [regs54,regs51,regs45,keep39 .rcx (by decide),keep35 .rcx (by decide),keep32 .rcx (by decide),l.dst],by rw [regs54,regs51,regs45,keep39 .rdi (by decide),keep35 .rdi (by decide),keep32 .rdi (by decide),l.st]⟩ cont
        · intro down H56
          obtain ⟨s63,eq56⟩ : ∃ t, t = step i56 s56 := ⟨_,rfl⟩
          obtain ⟨H63,set56,keep56⟩ := i56Write H56 eq56
          have seed56 : s56.regs.get .r11 = addr (a.eff i) := by rw [regs54,regs51,regs45,keep39 .r11 (by decide),val35]
          have sum56 : s63.regs.get .r11 = addr (1250000000 + a.eff i) := by
            rw [set56,seed56,Nat.add_comm 1250000000]
            unfold addr;rw [BitVec.ofNat_add];rfl
          obtain ⟨s69,eq63⟩ : ∃ t, t = step i63 s63 := ⟨_,rfl⟩
          obtain ⟨H69,regs63⟩ := jump63 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H63 eq63 (¬1250000000 + a.eff i < 2^64) (by
            rw [eq56,i56Step H56.live]
            change Cc.eval .b (Flags.add .q (s56.regs.get .r11) (addr 1250000000) s56.flags) = _
            rw [carry,seed56,valNat (by omega),valNat (by decide),Nat.add_comm 1250000000])
          have rest : Tracks e m a s69 (if ¬1250000000 + a.eff i < 2^64 then stop e a else (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n))) := by
            refine choose H69 ?_ ?_
            · intro over hx
              exact finish217 he ha hg img _ hx (by rw [regs63,keep56 .rcx (by decide),regs54,regs51,regs45,keep39 .rcx (by decide),keep35 .rcx (by decide),keep32 .rcx (by decide),l.dst])
                (fun h => by have hh := h i hi;unfold safe at hh;omega) (funext ha.2.memory)
            · intro upper hx
              exact advanceCheck ha hg (checkedNext past (by unfold safe;omega)) _ hx ⟨by rw [regs63,keep56 .r8 (by decide),regs54,regs51,regs45,keep39 .r8 (by decide),keep35 .r8 (by decide),keep32 .r8 (by decide),l.cur],by rw [regs63,keep56 .r9 (by decide),regs54,regs51,regs45,keep39 .r9 (by decide),keep35 .r9 (by decide),keep32 .r9 (by decide),l.bal],by rw [regs63,keep56 .r10 (by decide),regs54,regs51,regs45,keep39 .r10 (by decide),keep35 .r10 (by decide),keep32 .r10 (by decide),l.cnt],by rw [regs63,keep56 .rcx (by decide),regs54,regs51,regs45,keep39 .rcx (by decide),keep35 .rcx (by decide),keep32 .rcx (by decide),l.dst],by rw [regs63,keep56 .rdi (by decide),regs54,regs51,regs45,keep39 .rdi (by decide),keep35 .rdi (by decide),keep32 .rdi (by decide),l.st]⟩ cont
          have run63 := prepend ha H63 (loaded ha H63) (op := i63) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq63 rfl rfl rfl (items := []) rfl rest
          have run56 := prepend ha H56 (loaded ha H56) (op := i56) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq56 rfl rfl rfl (items := []) rfl run63
          exact run56
      have run54 := prepend ha H54 (loaded ha H54) (op := i54) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq54 rfl rfl rfl (items := []) rfl rest
      have run51 := prepend ha H51 (loaded ha H51) (op := i51) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq51 rfl rfl rfl (items := []) rfl run54
      exact run51
  have run45 := prepend ha H45 (loaded ha H45) (op := i45) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq45 rfl rfl rfl (items := []) rfl rest
  have run39 := prepend ha H39 (loaded ha H39) (op := i39) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq39 rfl rfl rfl (items := []) rfl run45
  have run35 := prepend ha H35 (loaded ha H35) (op := i35) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq35 rfl rfl rfl obs35 run39
  have run32 := prepend ha H32 (loaded ha H32) (op := i32) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq32 rfl rfl rfl obs32 run35
  exact run32

private theorem payLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = false) (n i : Nat) (count : i+n = a.count) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Applied m a i mem.read)
    (s113 : Cpu) (H113 : At e s113 113 mem) (l : Paying a i n s113)
    (ok : allValid a) :
    Tracks e m a s113 (payLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i mem s113 with
  | zero =>
    obtain ⟨s116,eq113⟩ : ∃ t, t = step i113 s113 := ⟨_,rfl⟩
    obtain ⟨H116,regs113,flags113⟩ := i113Write H113 eq113
    obtain ⟨s118,eq116⟩ : ∃ t, t = step i116 s116 := ⟨_,rfl⟩
    obtain ⟨H118,regs116⟩ := jump116 ha hg img H116 eq116 (0 = 0) (by
      rw [flags113]
      have zero : addr (0) = 0 ↔ 0 = 0 := natEq (0) 0 (by omega) (by decide)
      simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,l.cnt,BitVec.and_self]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq]
      exact iff_true_intro (zero.mpr rfl))
    rw [ite_eq_left rfl] at H118
    have eq : i = a.count := by omega
    subst i
    have rest := finish207 he ha hg img _ H118 (by rw [regs116,regs113,l.dst]) ok paid
    have run116 := prepend ha H116 (by rw [H116.memory];exact img) (op := i116) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq116 rfl rfl rfl (items := []) rfl rest
    have run113 := prepend ha H113 (by rw [H113.memory];exact img) (op := i113) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq113 rfl rfl rfl (items := []) rfl run116
    exact run113
  | succ n ih =>
    obtain ⟨s116,eq113⟩ : ∃ t, t = step i113 s113 := ⟨_,rfl⟩
    obtain ⟨H116,regs113,flags113⟩ := i113Write H113 eq113
    obtain ⟨s118,eq116⟩ : ∃ t, t = step i116 s116 := ⟨_,rfl⟩
    obtain ⟨H118,regs116⟩ := jump116 ha hg img H116 eq116 (n+1 = 0) (by
      rw [flags113]
      have zero : addr (n+1) = 0 ↔ n+1 = 0 := natEq (n+1) 0 (by omega) (by decide)
      simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,l.cnt,BitVec.and_self]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq]
      exact zero)
    rw [ite_eq_right (Nat.succ_ne_zero n)] at H118
    have rest := applyRow he ha hg count img paid _ H118 ⟨by rw [regs116,regs113,l.cur],by rw [regs116,regs113,l.bal],by rw [regs116,regs113,l.cnt],by rw [regs116,regs113,l.dst]⟩ ok (fun _ code post _ ht link => ih (i+1) (by omega) code post _ ht link)
    have run116 := prepend ha H116 (by rw [H116.memory];exact img) (op := i116) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq116 rfl rfl rfl (items := []) rfl rest
    have run113 := prepend ha H113 (by rw [H113.memory];exact img) (op := i113) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq113 rfl rfl rfl (items := []) rfl run116
    exact run113
private theorem prepare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = false) (s86 : Cpu) (H86 : At e s86 86 e.cpu.mem)
    (state : s86.regs.get .rdi = addr a.state) (dst : s86.regs.get .rcx = addr a.out) (ok : allValid a) :
    Tracks e m a s86 (prefixPath ((e.base+addr 86,(i86 (shape a))) :: (e.base+addr 93,i93) :: (e.base+addr 96,(i96 (shape a))) :: (e.base+addr 103,i103) :: (e.base+addr 106,(i106 (shape a))) :: []) [⟨false,addr (headAt a),8⟩,⟨false,addr (headAt a+16),8⟩,⟨false,addr (headAt a+8),8⟩] (payLog e a 0 a.count)) := by
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  obtain ⟨s93,eq86⟩ : ∃ t, t = step (i86 (shape a)) s86 := ⟨_,rfl⟩
  obtain ⟨H93,set86,keep86⟩ := i86Write (shape a) H86 eq86
  have loc86 : s86.regs.get .rdi + addr (valRef (shape a)+0) = addr (headAt a) := by rw [state,← BitVec.ofNat_add];unfold headAt;simp only [Nat.add_assoc,Nat.add_zero]
  have obs86 : accessOf (i86 (shape a)) s86 = [⟨false,addr (headAt a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i86,Ea.addr,Ea.offset] <;> simpa [addr] using loc86
  have val86 : s93.regs.get .r8 = addr (a.vals) := by
    rw [set86,loc86,H86.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.valsEq]
  obtain ⟨s96,eq93⟩ : ∃ t, t = step i93 s93 := ⟨_,rfl⟩
  obtain ⟨H96,set93,keep93⟩ := i93Write H93 eq93
  obtain ⟨s103,eq96⟩ : ∃ t, t = step (i96 (shape a)) s96 := ⟨_,rfl⟩
  obtain ⟨H103,set96,keep96⟩ := i96Write (shape a) H96 eq96
  have loc96 : s96.regs.get .rdi + addr (valRef (shape a)+16) = addr (headAt a+16) := by rw [keep93 .rdi (by decide),keep86 .rdi (by decide),state,← BitVec.ofNat_add];unfold headAt;simp only [Nat.add_assoc,Nat.add_zero]
  have obs96 : accessOf (i96 (shape a)) s96 = [⟨false,addr (headAt a+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i96,Ea.addr,Ea.offset] <;> simpa [addr] using loc96
  have val96 : s103.regs.get .r9 = addr (a.bals) := by
    rw [set96,loc96,H96.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.balsEq]
  obtain ⟨s106,eq103⟩ : ∃ t, t = step i103 s103 := ⟨_,rfl⟩
  obtain ⟨H106,set103,keep103⟩ := i103Write H103 eq103
  obtain ⟨s113,eq106⟩ : ∃ t, t = step (i106 (shape a)) s106 := ⟨_,rfl⟩
  obtain ⟨H113,set106,keep106⟩ := i106Write (shape a) H106 eq106
  have loc106 : s106.regs.get .rdi + addr (valRef (shape a)+8) = addr (headAt a+8) := by rw [keep103 .rdi (by decide),keep96 .rdi (by decide),keep93 .rdi (by decide),keep86 .rdi (by decide),state,← BitVec.ofNat_add];unfold headAt;simp only [Nat.add_assoc,Nat.add_zero]
  have obs106 : accessOf (i106 (shape a)) s106 = [⟨false,addr (headAt a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i106,Ea.addr,Ea.offset] <;> simpa [addr] using loc106
  have val106 : s113.regs.get .r10 = addr (a.count) := by
    rw [set106,loc106,H106.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.countEq]
  have cur : s113.regs.get .r8 = addr (cursor a 0) := by
    rw [keep106 .r8 (by decide),keep103 .r8 (by decide),keep96 .r8 (by decide),set93,val86,keep86 .rdi (by decide),state,← BitVec.ofNat_add,Nat.add_comm];rfl
  have bal : s113.regs.get .r9 = addr (funds a 0) := by
    rw [keep106 .r9 (by decide),set103,val96,keep96 .rdi (by decide),keep93 .rdi (by decide),keep86 .rdi (by decide),state,← BitVec.ofNat_add,Nat.add_comm];rfl
  have rest := payLoop he ha hg a.count 0 (by omega) (by rw [← ha.1.loaded];exact ha.2.loaded)
    (by rw [show e.cpu.mem.read = m from funext ha.2.memory];exact start m a) _ H113 ⟨cur,bal,val106,by rw [keep106 .rcx (by decide),keep103 .rcx (by decide),keep96 .rcx (by decide),keep93 .rcx (by decide),keep86 .rcx (by decide),dst]⟩ ok
  have run106 := prepend ha H106 (loaded ha H106) (op := (i106 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq106 rfl rfl rfl obs106 rest
  have run103 := prepend ha H103 (loaded ha H103) (op := i103) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq103 rfl rfl rfl (items := []) rfl run106
  have run96 := prepend ha H96 (loaded ha H96) (op := (i96 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq96 rfl rfl rfl obs96 run103
  have run93 := prepend ha H93 (loaded ha H93) (op := i93) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq93 rfl rfl rfl (items := []) rfl run96
  have run86 := prepend ha H86 (loaded ha H86) (op := (i86 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq86 rfl rfl rfl obs86 run93
  exact run86

private theorem checkLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = false) (n i : Nat) (count : i+n = a.count)
    (s27 : Cpu) (H27 : At e s27 27 e.cpu.mem) (l : Checking a i n s27)
    (past : validThrough a i) :
    Tracks e m a s27 (checkLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i s27 with
  | zero =>
    obtain ⟨s30,eq27⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
    obtain ⟨H30,regs27,flags27⟩ := i27Write H27 eq27
    obtain ⟨s32,eq30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
    obtain ⟨H32,regs30⟩ := jump30 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H30 eq30 (0 = 0) (by
      rw [flags27]
      have zero : addr (0) = 0 ↔ 0 = 0 := natEq (0) 0 (by omega) (by decide)
      simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,l.cnt,BitVec.and_self]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq]
      exact iff_true_intro (zero.mpr rfl))
    rw [ite_eq_left rfl] at H32
    have eq : i = a.count := by omega
    subst i
    have rest := prepare he ha hg _ H32 (by rw [regs30,regs27,l.st]) (by rw [regs30,regs27,l.dst]) past
    have run30 := prepend ha H30 (loaded ha H30) (op := i30) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq30 rfl rfl rfl (items := []) rfl rest
    have run27 := prepend ha H27 (loaded ha H27) (op := i27) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq27 rfl rfl rfl (items := []) rfl run30
    exact run27
  | succ n ih =>
    obtain ⟨s30,eq27⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
    obtain ⟨H30,regs27,flags27⟩ := i27Write H27 eq27
    obtain ⟨s32,eq30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
    obtain ⟨H32,regs30⟩ := jump30 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H30 eq30 (n+1 = 0) (by
      rw [flags27]
      have zero : addr (n+1) = 0 ↔ n+1 = 0 := natEq (n+1) 0 (by omega) (by decide)
      simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,l.cnt,BitVec.and_self]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq]
      exact zero)
    rw [ite_eq_right (Nat.succ_ne_zero n)] at H32
    have rest := checkRow he ha hg count _ H32 ⟨by rw [regs30,regs27,l.cur],by rw [regs30,regs27,l.bal],by rw [regs30,regs27,l.cnt],by rw [regs30,regs27,l.dst],by rw [regs30,regs27,l.st]⟩ past (fun through _ ht link => ih (i+1) (by omega) _ ht link through)
    have run30 := prepend ha H30 (loaded ha H30) (op := i30) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq30 rfl rfl rfl (items := []) rfl rest
    have run27 := prepend ha H27 (loaded ha H27) (op := i27) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq27 rfl rfl rfl (items := []) rfl run30
    exact run27
theorem run (e : Env) (m : Memory) (a : Args) (hg : (shape a).late = false) (he : Entry m a) (ha : admitted e m a) :
    Tracks e m a e.cpu (path e a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have dst : s0.regs.get .rcx = addr a.out := ha.2.argValues 3 (by simp [argsList])
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  obtain ⟨s7,eq0⟩ : ∃ t, t = step (i0 (shape a)) s0 := ⟨_,rfl⟩
  obtain ⟨H7,set0,keep0⟩ := i0Write (shape a) H0 eq0
  have loc0 : s0.regs.get .rdi + addr (valRef (shape a)+0) = addr (headAt a) := by rw [state,← BitVec.ofNat_add];unfold headAt;simp only [Nat.add_assoc,Nat.add_zero]
  have obs0 : accessOf (i0 (shape a)) s0 = [⟨false,addr (headAt a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  have val0 : s7.regs.get .r8 = addr (a.vals) := by
    rw [set0,loc0,H0.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.valsEq]
  obtain ⟨s10,eq7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  obtain ⟨H10,set7,keep7⟩ := i7Write H7 eq7
  obtain ⟨s17,eq10⟩ : ∃ t, t = step (i10 (shape a)) s10 := ⟨_,rfl⟩
  obtain ⟨H17,set10,keep10⟩ := i10Write (shape a) H10 eq10
  have loc10 : s10.regs.get .rdi + addr (valRef (shape a)+16) = addr (headAt a+16) := by rw [keep7 .rdi (by decide),keep0 .rdi (by decide),state,← BitVec.ofNat_add];unfold headAt;simp only [Nat.add_assoc,Nat.add_zero]
  have obs10 : accessOf (i10 (shape a)) s10 = [⟨false,addr (headAt a+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset] <;> simpa [addr] using loc10
  have val10 : s17.regs.get .r9 = addr (a.bals) := by
    rw [set10,loc10,H10.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.balsEq]
  obtain ⟨s20,eq17⟩ : ∃ t, t = step i17 s17 := ⟨_,rfl⟩
  obtain ⟨H20,set17,keep17⟩ := i17Write H17 eq17
  obtain ⟨s27,eq20⟩ : ∃ t, t = step (i20 (shape a)) s20 := ⟨_,rfl⟩
  obtain ⟨H27,set20,keep20⟩ := i20Write (shape a) H20 eq20
  have loc20 : s20.regs.get .rdi + addr (valRef (shape a)+8) = addr (headAt a+8) := by rw [keep17 .rdi (by decide),keep10 .rdi (by decide),keep7 .rdi (by decide),keep0 .rdi (by decide),state,← BitVec.ofNat_add];unfold headAt;simp only [Nat.add_assoc,Nat.add_zero]
  have obs20 : accessOf (i20 (shape a)) s20 = [⟨false,addr (headAt a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i20,Ea.addr,Ea.offset] <;> simpa [addr] using loc20
  have val20 : s27.regs.get .r10 = addr (a.count) := by
    rw [set20,loc20,H20.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.countEq]
  have cur : s27.regs.get .r8 = addr (cursor a 0) := by
    rw [keep20 .r8 (by decide),keep17 .r8 (by decide),keep10 .r8 (by decide),set7,val0,keep0 .rdi (by decide),state,← BitVec.ofNat_add,Nat.add_comm];rfl
  have bal : s27.regs.get .r9 = addr (funds a 0) := by
    rw [keep20 .r9 (by decide),set17,val10,keep10 .rdi (by decide),keep7 .rdi (by decide),keep0 .rdi (by decide),state,← BitVec.ofNat_add,Nat.add_comm];rfl
  have rest := checkLoop he ha hg a.count 0 (by omega) _ H27 ⟨cur,bal,val20,by rw [keep20 .rcx (by decide),keep17 .rcx (by decide),keep10 .rcx (by decide),keep7 .rcx (by decide),keep0 .rcx (by decide),dst],by rw [keep20 .rdi (by decide),keep17 .rdi (by decide),keep10 .rdi (by decide),keep7 .rdi (by decide),keep0 .rdi (by decide),state]⟩ (by intro i hi;omega)
  have run20 := prepend ha H20 (loaded ha H20) (op := (i20 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq20 rfl rfl rfl obs20 rest
  have run17 := prepend ha H17 (loaded ha H17) (op := i17) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq17 rfl rfl rfl (items := []) rfl run20
  have run10 := prepend ha H10 (loaded ha H10) (op := (i10 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq10 rfl rfl rfl obs10 run17
  have run7 := prepend ha H7 (loaded ha H7) (op := i7) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq7 rfl rfl rfl (items := []) rfl run10
  have run0 := prepend ha H0 (loaded ha H0) (op := (i0 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq0 rfl rfl rfl obs0 run7
  exact run0
private theorem bound (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (path e a) (stepBound m a) := by
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  have empty : Allowed e a [] := by intro _ h;cases h
  have ret : Allowed e a (returnData e) := fun _ h => .inl (List.mem_singleton.mp h)
  have output : okAccess e a ⟨true,addr a.out,8⟩ :=
    .inr (.inr ⟨a.out,8,he.outFit,fun _ q => .inl q,rfl⟩)
  have state (p n : Nat) (lo : a.state ≤ p) (hi : p+n ≤ a.state+a.extent) :
      okAccess e a ⟨false,addr p,n⟩ :=
    .inr (.inl ⟨p,n,by unfold Fits;omega,fun q h => by unfold Readable Within;unfold Within at h;omega,rfl⟩)
  have done : Safe e a (success e a) 3 := ⟨by simp [success],ret.add output⟩
  have bad : Safe e a (stop e a) 3 := ⟨by simp [stop],ret.add output⟩
  have calcSafe (i : Nat) (hi : i < a.count) (tail : Path) (k : Nat) (hs : Safe e a tail k) :
      Safe e a (changePath e a i tail) (k+13) := by
    have hr := he.row hi
    have writeCell : okAccess e a ⟨true,addr (cell a i),8⟩ :=
      .inr (.inr ⟨cell a i,8,by unfold Fits cell;omega,fun _ q => .inr ⟨i,hi,q⟩,rfl⟩)
    have clamp : Safe e a (clampPath e a i tail) (k+4) := by
      unfold clampPath
      split
      · exact ((hs.extend ((e.base+addr 186,i186) :: []) [⟨true,addr (cell a i),8⟩] (empty.add writeCell)).extend ((e.base+addr 178,i178) :: (e.base+addr 181,i181) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
      · exact ((hs.extend ((e.base+addr 183,i183) :: (e.base+addr 186,i186) :: []) [⟨true,addr (cell a i),8⟩] (empty.add writeCell)).extend ((e.base+addr 178,i178) :: (e.base+addr 181,i181) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
    unfold changePath
    exact (clamp.extend ((e.base+addr 152,i152) :: (e.base+addr 155,i155) :: (e.base+addr 160,i160) :: (e.base+addr 162,i162) :: (e.base+addr 165,i165) :: (e.base+addr 168,i168) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
  have pay (n i : Nat) (ct : i+n = a.count) : Safe e a (payLog e a i n) (5+28*n) := by
    induction n generalizing i with
    | zero => exact (done.extend ((e.base+addr 113,i113) :: (e.base+addr 116,i116) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hr := he.row hi
      have tail : Safe e a (prefixPath ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] (payLog e a (i+1) n)) (5+28*n+4) := ((ih (i+1) (by omega)).extend ((e.base+addr 190,i190) :: (e.base+addr 197,i197) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
      have update := calcSafe i hi _ _ tail
      rw [payLog]
      split
      · exact (update.extend ((e.base+addr 113,i113) :: (e.base+addr 116,i116) :: (e.base+addr 118,i118) :: (e.base+addr 121,i121) :: (e.base+addr 125,i125) :: (e.base+addr 128,i128) :: (e.base+addr 135,i135) :: (e.base+addr 138,i138) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
      · split
        · exact ((tail.extend ((e.base+addr 140,i140) :: (e.base+addr 147,i147) :: (e.base+addr 150,i150) :: []) [] empty).extend ((e.base+addr 113,i113) :: (e.base+addr 116,i116) :: (e.base+addr 118,i118) :: (e.base+addr 121,i121) :: (e.base+addr 125,i125) :: (e.base+addr 128,i128) :: (e.base+addr 135,i135) :: (e.base+addr 138,i138) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
        · exact ((update.extend ((e.base+addr 140,i140) :: (e.base+addr 147,i147) :: (e.base+addr 150,i150) :: []) [] empty).extend ((e.base+addr 113,i113) :: (e.base+addr 116,i116) :: (e.base+addr 118,i118) :: (e.base+addr 121,i121) :: (e.base+addr 125,i125) :: (e.base+addr 128,i128) :: (e.base+addr 135,i135) :: (e.base+addr 138,i138) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have check (n i : Nat) (ct : i+n = a.count) : Safe e a (checkLog e a i n) (12+28*a.count+14*n) := by
    induction n generalizing i with
    | zero => exact (((pay a.count 0 (by omega)).extend ((e.base+addr 86,(i86 (shape a))) :: (e.base+addr 93,i93) :: (e.base+addr 96,(i96 (shape a))) :: (e.base+addr 103,i103) :: (e.base+addr 106,(i106 (shape a))) :: []) [⟨false,addr (headAt a),8⟩,⟨false,addr (headAt a+16),8⟩,⟨false,addr (headAt a+8),8⟩] (((empty.add (state (headAt a+8) 8 (by omega) (by omega))).add (state (headAt a+16) 8 (by omega) (by omega))).add (state (headAt a) 8 (by omega) (by omega)))).extend ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hr := he.row hi
      have tail : Safe e a (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)) (12+28*a.count+14*n+4) := ((ih (i+1) (by omega)).extend ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
      rw [checkLog]
      split
      · exact (bad.extend ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 32,i32) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 45,i45) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
      · split
        · exact ((tail.extend ((e.base+addr 51,i51) :: (e.base+addr 54,i54) :: []) [] empty).extend ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 32,i32) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 45,i45) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
        · split
          · exact (((bad.extend ((e.base+addr 56,i56) :: (e.base+addr 63,i63) :: []) [] empty).extend ((e.base+addr 51,i51) :: (e.base+addr 54,i54) :: []) [] empty).extend ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 32,i32) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 45,i45) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
          · exact (((tail.extend ((e.base+addr 56,i56) :: (e.base+addr 63,i63) :: []) [] empty).extend ((e.base+addr 51,i51) :: (e.base+addr 54,i54) :: []) [] empty).extend ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 32,i32) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 45,i45) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
  unfold stepBound path
  exact ((check a.count 0 (by omega)).extend ((e.base+addr 0,(i0 (shape a))) :: (e.base+addr 7,i7) :: (e.base+addr 10,(i10 (shape a))) :: (e.base+addr 17,i17) :: (e.base+addr 20,(i20 (shape a))) :: []) [⟨false,addr (headAt a),8⟩,⟨false,addr (headAt a+16),8⟩,⟨false,addr (headAt a+8),8⟩] (((empty.add (state (headAt a+8) 8 (by omega) (by omega))).add (state (headAt a+16) 8 (by omega) (by omega))).add (state (headAt a) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)

theorem same {e₁ e₂ : Env} (hp : SamePublic e₁ e₂) (a : Args) : path e₁ a = path e₂ a := by
  have pay (n i : Nat) : payLog e₁ a i n = payLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payLog,success,returnData,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [payLog,payLog,ih]
      simp only [changePath,clampPath,hp.1]
  have check (n i : Nat) : checkLog e₁ a i n = checkLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [checkLog,pay,hp.1]
    | succ n ih =>
      rw [checkLog,checkLog,ih]
      simp only [stop,returnData,hp.1,hp.2.2.2.2.2.1]
  simp only [path,check,hp.1]
end PreFork
namespace PostFork

private theorem i0Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i0 p) s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+0)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i0 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+0))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i10Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i10 p) s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+16)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i10Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i10 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+16))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i10Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i20Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i20 p) s = (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+8)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i20Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i20 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+8))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i20Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i32Step {s : Cpu} (h : s.ms = none) :
    X86.step i32 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .r9 + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i32Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i32 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .r9 + addr 0)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i32Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i35Step {s : Cpu} (h : s.ms = none) :
    X86.step i35 s = (s.setReg .q .r11 (s.mem.readSize .q (s.regs.get .r8 + addr 80))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i35,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i35Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i35 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .r8 + addr 80)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i35Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i86Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i86 p) s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+0)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i86,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i86Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i86 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+0))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i86Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i96Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i96 p) s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+16)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i96,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i96Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i96 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+16))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i96Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i106Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i106 p) s = (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+8)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i106,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i106Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i106 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+8))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i106Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i118Step {s : Cpu} (h : s.ms = none) :
    X86.step i118 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .r9 + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i118,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i118Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i118 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .r9 + addr 0)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i118Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i121Step {s : Cpu} (h : s.ms = none) :
    X86.step i121 s = (s.setReg .q .r11 (s.mem.readSize .q (s.regs.get .r8 + addr 80))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i121,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i121Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i121 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .r8 + addr 80)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i121Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i203Step {s : Cpu} (h : s.ms = none) :
    X86.step i203 s = (s.writeMem .q (s.regs.get .r8 + addr 80) (s.regs.get .r11)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i203,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i224Step {s : Cpu} (h : s.ms = none) :
    X86.step i224 s = (s.writeMem .q (s.regs.get .rcx + addr 0) (0)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i224,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i234Step {s : Cpu} (h : s.ms = none) :
    X86.step i234 s = (s.writeMem .q (s.regs.get .rcx + addr 0) (4)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i234,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i7Step {s : Cpu} (h : s.ms = none) :
    X86.step i7 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdi) s.flags)).setReg .q .r8 (s.regs.get .r8 + (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i7Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i7 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i7Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i17Step {s : Cpu} (h : s.ms = none) :
    X86.step i17 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9 (s.regs.get .r9 + (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i17Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i17 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i17Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i39Step {s : Cpu} (h : s.ms = none) :
    X86.step i39 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (250000000) s.flags)).setReg .q .rax (s.regs.get .rax + (250000000))).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i39Add {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (v : Val) (hb : b = ((s.setFlags (Flags.add .q (s.regs.get .rax) (v) s.flags)).setReg .q .rax (s.regs.get .rax + (v))).setRip (s.rip + 6)) :
    At e b (i+6) mem ∧ b.regs.get .rax = (s.regs.get .rax + (v)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem i39Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i39 s) :
    At e b (i+6) mem ∧ b.regs.get .rax = (s.regs.get .rax + (250000000)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  exact i39Add h 250000000 (hb.trans (i39Step h.live))

private theorem i56Step {s : Cpu} (h : s.ms = none) :
    X86.step i56 s = ((s.setFlags (Flags.add .q (s.regs.get .r11) (1250000000) s.flags)).setReg .q .r11 (s.regs.get .r11 + (1250000000))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i56,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i56Add {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (v : Val) (hb : b = ((s.setFlags (Flags.add .q (s.regs.get .r11) (v) s.flags)).setReg .q .r11 (s.regs.get .r11 + (v))).setRip (s.rip + 7)) :
    At e b (i+7) mem ∧ b.regs.get .r11 = (s.regs.get .r11 + (v)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem i56Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i56 s) :
    At e b (i+7) mem ∧ b.regs.get .r11 = (s.regs.get .r11 + (1250000000)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  exact i56Add h 1250000000 (hb.trans (i56Step h.live))

private theorem i69Step {s : Cpu} (h : s.ms = none) :
    X86.step i69 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (128) s.flags)).setReg .q .r8 (s.regs.get .r8 + (128))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i69,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i69Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i69 s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (128)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i69Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i76Step {s : Cpu} (h : s.ms = none) :
    X86.step i76 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (8) s.flags)).setReg .q .r9 (s.regs.get .r9 + (8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i76,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i76Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i76 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (8)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i76Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i80Step {s : Cpu} (h : s.ms = none) :
    X86.step i80 s = ((s.setFlags (Flags.sub .q (s.regs.get .r10) (1) s.flags)).setReg .q .r10 (s.regs.get .r10 - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i80Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i80 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 - (1)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i80Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i93Step {s : Cpu} (h : s.ms = none) :
    X86.step i93 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdi) s.flags)).setReg .q .r8 (s.regs.get .r8 + (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i93Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i93 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i93Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i103Step {s : Cpu} (h : s.ms = none) :
    X86.step i103 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9 (s.regs.get .r9 + (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i103,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i103Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i103 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i103Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i128Step {s : Cpu} (h : s.ms = none) :
    X86.step i128 s = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (250000000) s.flags)).setReg .q .rdx (s.regs.get .rdx + (250000000))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i128,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i128Add {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (v : Val) (hb : b = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (v) s.flags)).setReg .q .rdx (s.regs.get .rdx + (v))).setRip (s.rip + 7)) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + (v)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem i128Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i128 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + (250000000)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  exact i128Add h 250000000 (hb.trans (i128Step h.live))

private theorem i140Step {s : Cpu} (h : s.ms = none) :
    X86.step i140 s = ((s.setFlags (Flags.add .q (s.regs.get .r11) (1250000000) s.flags)).setReg .q .r11 (s.regs.get .r11 + (1250000000))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i140,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i140Add {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (v : Val) (hb : b = ((s.setFlags (Flags.add .q (s.regs.get .r11) (v) s.flags)).setReg .q .r11 (s.regs.get .r11 + (v))).setRip (s.rip + 7)) :
    At e b (i+7) mem ∧ b.regs.get .r11 = (s.regs.get .r11 + (v)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem i140Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i140 s) :
    At e b (i+7) mem ∧ b.regs.get .r11 = (s.regs.get .r11 + (1250000000)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  exact i140Add h 1250000000 (hb.trans (i140Step h.live))

private theorem i165Step {s : Cpu} (h : s.ms = none) :
    X86.step i165 s = ((s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .rdx) s.flags)).setReg .q .r11 (s.regs.get .r11 - (s.regs.get .rdx))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i165,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i165Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i165 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.regs.get .r11 - (s.regs.get .rdx)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i165Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i207Step {s : Cpu} (h : s.ms = none) :
    X86.step i207 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (128) s.flags)).setReg .q .r8 (s.regs.get .r8 + (128))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i207,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i207Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i207 s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (128)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i207Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i214Step {s : Cpu} (h : s.ms = none) :
    X86.step i214 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (8) s.flags)).setReg .q .r9 (s.regs.get .r9 + (8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i214,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i214Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i214 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (8)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i214Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i218Step {s : Cpu} (h : s.ms = none) :
    X86.step i218 s = ((s.setFlags (Flags.sub .q (s.regs.get .r10) (1) s.flags)).setReg .q .r10 (s.regs.get .r10 - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i218,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i218Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i218 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 - (1)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i218Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i125Step {s : Cpu} (h : s.ms = none) :
    X86.step i125 s = (s.setReg .q .rdx (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i125,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i125Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i125 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rax) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i125Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i152Step {s : Cpu} (h : s.ms = none) :
    X86.step i152 s = (s.setReg .q .r11 (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i152,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i152Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i152 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.regs.get .rax) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i152Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i155Step {s : Cpu} (h : s.ms = none) :
    X86.step i155 s = (s.setReg .q .rsi (1000000000)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i155,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i155Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i155 s) :
    At e b (i+5) mem ∧ b.regs.get .rsi = (1000000000) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i155Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i168Step {s : Cpu} (h : s.ms = none) :
    X86.step i168 s = (s.setReg .q .rax (32000000000)).setRip (s.rip + 10) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i168,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i168Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i168 s) :
    At e b (i+10) mem ∧ b.regs.get .rax = (32000000000) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i168Step h.live]
  refine ⟨h.same (len := 10) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i200Step {s : Cpu} (h : s.ms = none) :
    X86.step i200 s = (s.setReg .q .r11 (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i200,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i200Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i200 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.regs.get .rax) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i200Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i185Step {s : Cpu} (h : s.ms = none) :
    X86.step i185 s = (s.setReg .q .rax (2048000000000)).setRip (s.rip + 10) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i185,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i185Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i185 s) :
    At e b (i+10) mem ∧ b.regs.get .rax = (2048000000000) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i185Step h.live]
  refine ⟨h.same (len := 10) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem i27Step {s : Cpu} (h : s.ms = none) :
    X86.step i27 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& s.regs.get .r10) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i27Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i27 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& s.regs.get .r10) s.undefBit.1 s.flags)).flags := by
  rw [hb,i27Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i113Step {s : Cpu} (h : s.ms = none) :
    X86.step i113 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& s.regs.get .r10) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i113,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i113Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i113 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& s.regs.get .r10) s.undefBit.1 s.flags)).flags := by
  rw [hb,i113Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i51Step {s : Cpu} (h : s.ms = none) :
    X86.step i51 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i51,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i51Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i51 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i51Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i135Step {s : Cpu} (h : s.ms = none) :
    X86.step i135 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i135,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i135Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i135 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i135Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i147Step {s : Cpu} (h : s.ms = none) :
    X86.step i147 s = (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i147,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i147Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i147 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .rax) s.flags)).flags := by
  rw [hb,i147Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i195Step {s : Cpu} (h : s.ms = none) :
    X86.step i195 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i195,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i195Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i195 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i195Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i178Step {s : Cpu} (h : s.ms = none) :
    X86.step i178 s = (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .r8 + addr 48)) 2 s.flags)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i178,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i178Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i178 s) :
    At e b (i+5) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .r8 + addr 48)) 2 s.flags)).flags := by
  rw [hb,i178Step h.live]
  exact ⟨h.same (len := 5) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump30 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 30 mem) (ht : t = step i30 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 86 else 32) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 32 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (54) = e.base + addr 86 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (54)) = true := by
    rw [jump]
    exact (img.2 ⟨86,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 86 else e.base+addr 32} := by
    rw [ht,i30,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump45 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 45 mem) (ht : t = step i45 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 234 else 51) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 51 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (183) = e.base + addr 234 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (183)) = true := by
    rw [jump]
    exact (img.2 ⟨234,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 234 else e.base+addr 51} := by
    rw [ht,i45,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump54 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 54 mem) (ht : t = step i54 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 69 else 56) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 56 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (13) = e.base + addr 69 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (13)) = true := by
    rw [jump]
    exact (img.2 ⟨69,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 69 else e.base+addr 56} := by
    rw [ht,i54,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump63 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 63 mem) (ht : t = step i63 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 234 else 69) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 69 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (165) = e.base + addr 234 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (165)) = true := by
    rw [jump]
    exact (img.2 ⟨234,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 234 else e.base+addr 69} := by
    rw [ht,i63,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump116 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 116 mem) (ht : t = step i116 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 224 else 118) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 118 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (106) = e.base + addr 224 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (106)) = true := by
    rw [jump]
    exact (img.2 ⟨224,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 224 else e.base+addr 118} := by
    rw [ht,i116,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump138 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 138 mem) (ht : t = step i138 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 152 else 140) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 140 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (12) = e.base + addr 152 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (12)) = true := by
    rw [jump]
    exact (img.2 ⟨152,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 152 else e.base+addr 140} := by
    rw [ht,i138,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump150 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 150 mem) (ht : t = step i150 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 207 else 152) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 152 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (55) = e.base + addr 207 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (55)) = true := by
    rw [jump]
    exact (img.2 ⟨207,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 207 else e.base+addr 152} := by
    rw [ht,i150,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump183 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 183 mem) (ht : t = step i183 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 195 else 185) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 185 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (10) = e.base + addr 195 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (10)) = true := by
    rw [jump]
    exact (img.2 ⟨195,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 195 else e.base+addr 185} := by
    rw [ht,i183,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump198 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).late = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 198 mem) (ht : t = step i198 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 203 else 200) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 200 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (3) = e.base + addr 203 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (3)) = true := by
    rw [jump]
    exact (img.2 ⟨203,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 203 else e.base+addr 200} := by
    rw [ht,i198,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump84 {e : Env} {s t : Cpu} {a : Args} (hg : (shape a).late = true) {mem : Mem}
    (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 84 mem)
    (ht : t = step i84 s) : At e t 27 mem ∧ t.regs = s.regs := by
  have loc : s.rip + addr 2 + (-59) = e.base + addr 27 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 2 + (-59)) = true := by
    rw [loc];exact (img.2 ⟨27,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  rw [ht,i84,step_jmp_rel (-59) h.live canon,loc]
  exact ⟨⟨h.live,rfl,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩
private theorem jump222 {e : Env} {s t : Cpu} {a : Args} (hg : (shape a).late = true) {mem : Mem}
    (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 222 mem)
    (ht : t = step i222 s) : At e t 113 mem ∧ t.regs = s.regs := by
  have loc : s.rip + addr 2 + (-111) = e.base + addr 113 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 2 + (-111)) = true := by
    rw [loc];exact (img.2 ⟨113,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  rw [ht,i222,step_jmp_rel (-111) h.live canon,loc]
  exact ⟨⟨h.live,rfl,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩
private theorem i241Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i241Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i241Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i231Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i231Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i231Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i160Step {s : Cpu} (h : s.ms = none) :
    X86.step i160 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i160,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i160Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i160 s) :
    At e b (i+2) mem ∧ b.regs.get .rdx = (0) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i160Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem divide {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 162 mem) (hb : b = step i162 s) (hrdx : s.regs.get .rdx = 0#64)
    (hdnz : s.regs.get .rsi ≠ 0#64) :
    At e b 165 mem ∧ b.regs.get .rdx = addr ((s.regs.get .rax).toNat % (s.regs.get .rsi).toNat) ∧
    ∀ g, g ≠ .rax → g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb]
  have hlive := h.live
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 3#64) (.reg .rsi) =
      s.regs.get .rsi := by
    exact getReg_q ..
  have hcnz : (s.regs.get .rsi).toNat ≠ 0 := by
    intro h0
    apply hdnz
    apply BitVec.eq_of_toNat_eq
    simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rsi)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rsi).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rsi).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rsi).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .rsi).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i162 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rsi)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, hstop, i162, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  have keep : ∀ g, g ≠ .rax → g ≠ .rdx → (step i162 s).regs.get g = s.regs.get g := by
    rw [heq,hdiv]
    intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]
  rw [heq,hdiv] at keep
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,keep⟩
  · intro g a _ _ _ _ _ _ d _
    exact keep g a d
  · rfl

def success (e : Env) (a : Args) : Path := ⟨(e.base+addr 224,i224) :: (e.base+addr 231,zeroStatus) :: (e.base+addr 233,returnInstr) :: [],⟨true,addr a.out,8⟩ :: returnData e⟩
def stop (e : Env) (a : Args) : Path := ⟨(e.base+addr 234,i234) :: (e.base+addr 241,zeroStatus) :: (e.base+addr 243,returnInstr) :: [],⟨true,addr a.out,8⟩ :: returnData e⟩
def clampPath (e : Env) (a : Args) (i : Nat) (tail : Path) :=
  prefixPath ((e.base+addr 195,i195) :: (e.base+addr 198,i198) :: []) []
    (if ¬cap a i < a.bal i - a.bal i % 1000000000 then prefixPath ((e.base+addr 203,i203) :: []) [⟨true,addr (cell a i),8⟩] tail else prefixPath ((e.base+addr 200,i200) :: (e.base+addr 203,i203) :: []) [⟨true,addr (cell a i),8⟩] tail)
def changePath (e : Env) (a : Args) (i : Nat) (tail : Path) :=
  prefixPath ((e.base+addr 152,i152) :: (e.base+addr 155,i155) :: (e.base+addr 160,i160) :: (e.base+addr 162,i162) :: (e.base+addr 165,i165) :: (e.base+addr 168,i168) :: (e.base+addr 178,i178) :: (e.base+addr 183,i183) :: []) [⟨false,addr (cursor a i+48),1⟩]
    (if a.cred i ≠ 2 then clampPath e a i tail else prefixPath ((e.base+addr 185,i185) :: []) [] (clampPath e a i tail))
def payLog (e : Env) (a : Args) (i : Nat) : Nat → Path
  | 0 => prefixPath ((e.base+addr 113,i113) :: (e.base+addr 116,i116) :: []) [] (success e a)
  | n+1 =>
    let tail := prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n)
    prefixPath ((e.base+addr 113,i113) :: (e.base+addr 116,i116) :: (e.base+addr 118,i118) :: (e.base+addr 121,i121) :: (e.base+addr 125,i125) :: (e.base+addr 128,i128) :: (e.base+addr 135,i135) :: (e.base+addr 138,i138) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩]
      (if 250000000 + a.bal i < a.eff i then changePath e a i tail else
        prefixPath ((e.base+addr 140,i140) :: (e.base+addr 147,i147) :: (e.base+addr 150,i150) :: []) [] (if ¬1250000000 + a.eff i < a.bal i then tail else changePath e a i tail))
def checkLog (e : Env) (a : Args) (i : Nat) : Nat → Path
  | 0 => prefixPath ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 86,(i86 (shape a))) :: (e.base+addr 93,i93) :: (e.base+addr 96,(i96 (shape a))) :: (e.base+addr 103,i103) :: (e.base+addr 106,(i106 (shape a))) :: []) [⟨false,addr (headAt a),8⟩,⟨false,addr (headAt a+16),8⟩,⟨false,addr (headAt a+8),8⟩] (payLog e a 0 a.count)
  | n+1 =>
    let tail := prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)
    prefixPath ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 32,i32) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 45,i45) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] (if ¬250000000 + a.bal i < 2^64 then stop e a else
      prefixPath ((e.base+addr 51,i51) :: (e.base+addr 54,i54) :: []) [] (if 250000000 + a.bal i < a.eff i then tail else
        prefixPath ((e.base+addr 56,i56) :: (e.base+addr 63,i63) :: []) [] (if ¬1250000000 + a.eff i < 2^64 then stop e a else tail)))
def path (e : Env) (a : Args) := prefixPath ((e.base+addr 0,(i0 (shape a))) :: (e.base+addr 7,i7) :: (e.base+addr 10,(i10 (shape a))) :: (e.base+addr 17,i17) :: (e.base+addr 20,(i20 (shape a))) :: []) [⟨false,addr (headAt a),8⟩,⟨false,addr (headAt a+16),8⟩,⟨false,addr (headAt a+8),8⟩] (checkLog e a 0 a.count)
private structure Paying (a : Args) (i n : Nat) (s : Cpu) : Prop where
  cur : s.regs.get .r8 = addr (cursor a i)
  bal : s.regs.get .r9 = addr (funds a i)
  cnt : s.regs.get .r10 = addr (n)
  dst : s.regs.get .rcx = addr (a.out)
private structure Checking (a : Args) (i n : Nat) (s : Cpu) : Prop where
  cur : s.regs.get .r8 = addr (cursor a i)
  bal : s.regs.get .r9 = addr (funds a i)
  cnt : s.regs.get .r10 = addr (n)
  dst : s.regs.get .rcx = addr (a.out)
  st : s.regs.get .rdi = addr (a.state)

private theorem finish224 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (s224 : Cpu) (H224 : At e s224 224 mem) (dst : s224.regs.get .rcx = addr a.out)
    (ok : allValid a) (paid : Applied m a a.count mem.read) :
    Tracks e m a s224 (success e a) := by
  obtain ⟨s231,eq224⟩ : ∃ t, t = step i224 s224 := ⟨_,rfl⟩
  have loc224 : s224.regs.get .rcx + addr 0 = addr (a.out) := by
    rw [dst,← BitVec.ofNat_add] <;> rfl
  have obs224 : accessOf i224 s224 = [⟨true,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i224,Ea.addr,Ea.offset] <;> simpa [addr] using loc224

  have H231 : At e s231 231 s231.mem := by
    rw [eq224,i224Step H224.live]
    exact ⟨H224.live,by rw [Cpu.setRip_rip,H224.pc,BitVec.add_assoc];rfl,rfl,H224.regs,H224.direction,H224.fp⟩
  have mem224 : s231.mem = s224.mem.writeSize .q (addr (a.out)) (addr (0)) := by
    rw [eq224,i224Step H224.live,loc224] <;> rfl
  obtain ⟨img231,wr⟩ := write ha (old := s224.mem) (by rw [H224.memory];exact img) (a.out) (0)
    he.outFit (by decide) (fun _ h => .inl h)
  rw [← mem224] at img231 wr
  rw [H224.memory] at wr
  obtain ⟨s233,eq231⟩ : ∃ t, t = step zeroStatus s231 := ⟨_,rfl⟩
  obtain ⟨H233,set231,keep231⟩ := i231Write H231 eq231
  have post : Post m a (s233.regs.get .rax).toNat s231.mem.read := by
    rw [set231]
    exact paid.finish he ok wr
  have rest := done he ha 233 (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by unfold lengthOf;rw [hg];decide) s233 H233 img231 post
  have run231 := prepend ha H231 img231 (op := zeroStatus) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq231 rfl rfl rfl (items := []) rfl rest
  have run224 := prepend ha H224 (by rw [H224.memory];exact img) (op := i224) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq224 rfl rfl rfl obs224 run231
  exact run224

private theorem finish234 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (s234 : Cpu) (H234 : At e s234 234 mem) (dst : s234.regs.get .rcx = addr a.out)
    (no : ¬allValid a) (orig : mem.read = m) :
    Tracks e m a s234 (stop e a) := by
  obtain ⟨s241,eq234⟩ : ∃ t, t = step i234 s234 := ⟨_,rfl⟩
  have loc234 : s234.regs.get .rcx + addr 0 = addr (a.out) := by
    rw [dst,← BitVec.ofNat_add] <;> rfl
  have obs234 : accessOf i234 s234 = [⟨true,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i234,Ea.addr,Ea.offset] <;> simpa [addr] using loc234

  have H241 : At e s241 241 s241.mem := by
    rw [eq234,i234Step H234.live]
    exact ⟨H234.live,by rw [Cpu.setRip_rip,H234.pc,BitVec.add_assoc];rfl,rfl,H234.regs,H234.direction,H234.fp⟩
  have mem234 : s241.mem = s234.mem.writeSize .q (addr (a.out)) (addr (4)) := by
    rw [eq234,i234Step H234.live,loc234] <;> rfl
  obtain ⟨img241,wr⟩ := write ha (old := s234.mem) (by rw [H234.memory];exact img) (a.out) (4)
    he.outFit (by decide) (fun _ h => .inl h)
  rw [← mem234] at img241 wr
  rw [H234.memory] at wr
  obtain ⟨s243,eq241⟩ : ∃ t, t = step zeroStatus s241 := ⟨_,rfl⟩
  obtain ⟨H243,set241,keep241⟩ := i241Write H241 eq241
  rw [orig] at wr
  unfold allValid validThrough at no
  obtain ⟨i,bad⟩ := Classical.not_forall.mp no
  have hi : i < a.count := Classical.byContradiction (fun n => bad (fun h => False.elim (n h)))
  have post : Post m a (s243.regs.get .rax).toNat s241.mem.read := by
    rw [set241]
    exact finishError hi (fun hs => bad (fun _ => hs)) wr
  have rest := done he ha 243 (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by unfold lengthOf;rw [hg];decide) s243 H243 img241 post
  have run241 := prepend ha H241 img241 (op := zeroStatus) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq241 rfl rfl rfl (items := []) rfl rest
  have run234 := prepend ha H234 (by rw [H234.memory];exact img) (op := i234) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq234 rfl rfl rfl obs234 run241
  exact run234
private theorem advance {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (hg : (shape a).late = true) {i n : Nat} {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (next : Applied m a (i+1) mem.read)
    (s207 : Cpu) (H207 : At e s207 207 mem) (l : Paying a i (n+1) s207) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Applied m a (i+1) mem.read →
      ∀ s, At e s 113 mem → Paying a (i+1) n s → Tracks e m a s (payLog e a (i+1) n)) :
    Tracks e m a s207 (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n)) := by
  obtain ⟨s214,eq207⟩ : ∃ t, t = step i207 s207 := ⟨_,rfl⟩
  obtain ⟨H214,set207,keep207⟩ := i207Write H207 eq207
  obtain ⟨s218,eq214⟩ : ∃ t, t = step i214 s214 := ⟨_,rfl⟩
  obtain ⟨H218,set214,keep214⟩ := i214Write H214 eq214
  obtain ⟨s222,eq218⟩ : ∃ t, t = step i218 s218 := ⟨_,rfl⟩
  obtain ⟨H222,set218,keep218⟩ := i218Write H218 eq218
  obtain ⟨s224,eq222⟩ : ∃ t, t = step i222 s222 := ⟨_,rfl⟩
  obtain ⟨H224,regs222⟩ := jump222 hg img H222 eq222
  have cur : s224.regs.get .r8 = addr (cursor a (i+1)) := by
    rw [regs222,keep218 .r8 (by decide),keep214 .r8 (by decide),set207,l.cur,show cursor a (i+1) = cursor a i+128 by unfold cursor;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have bal : s224.regs.get .r9 = addr (funds a (i+1)) := by
    rw [regs222,keep218 .r9 (by decide),set214,keep207 _ (by decide),l.bal,show funds a (i+1) = funds a i+8 by unfold funds;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have cnt : s224.regs.get .r10 = addr n := by
    rw [regs222,set218,keep214 .r10 (by decide),keep207 .r10 (by decide),l.cnt]
    unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
  have rest := cont _ img next _ H224 ⟨cur,bal,cnt,by rw [regs222,keep218 .rcx (by decide),keep214 .rcx (by decide),keep207 .rcx (by decide),l.dst]⟩
  have run222 := prepend ha H222 (by rw [H222.memory];exact img) (op := i222) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq222 rfl rfl rfl (items := []) rfl rest
  have run218 := prepend ha H218 (by rw [H218.memory];exact img) (op := i218) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq218 rfl rfl rfl (items := []) rfl run222
  have run214 := prepend ha H214 (by rw [H214.memory];exact img) (op := i214) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq214 rfl rfl rfl (items := []) rfl run218
  have run207 := prepend ha H207 (by rw [H207.memory];exact img) (op := i207) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq207 rfl rfl rfl (items := []) rfl run214
  exact run207
private theorem advanceCheck {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (hg : (shape a).late = true) {i n : Nat} (next : validThrough a (i+1))
    (s69 : Cpu) (H69 : At e s69 69 e.cpu.mem) (l : Checking a i (n+1) s69) (cont : validThrough a (i+1) → ∀ s, At e s 27 e.cpu.mem → Checking a (i+1) n s →
      Tracks e m a s (checkLog e a (i+1) n)) :
    Tracks e m a s69 (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)) := by
  obtain ⟨s76,eq69⟩ : ∃ t, t = step i69 s69 := ⟨_,rfl⟩
  obtain ⟨H76,set69,keep69⟩ := i69Write H69 eq69
  obtain ⟨s80,eq76⟩ : ∃ t, t = step i76 s76 := ⟨_,rfl⟩
  obtain ⟨H80,set76,keep76⟩ := i76Write H76 eq76
  obtain ⟨s84,eq80⟩ : ∃ t, t = step i80 s80 := ⟨_,rfl⟩
  obtain ⟨H84,set80,keep80⟩ := i80Write H80 eq80
  obtain ⟨s86,eq84⟩ : ∃ t, t = step i84 s84 := ⟨_,rfl⟩
  obtain ⟨H86,regs84⟩ := jump84 hg (by rw [← ha.1.loaded];exact ha.2.loaded) H84 eq84
  have cur : s86.regs.get .r8 = addr (cursor a (i+1)) := by
    rw [regs84,keep80 .r8 (by decide),keep76 .r8 (by decide),set69,l.cur,show cursor a (i+1) = cursor a i+128 by unfold cursor;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have bal : s86.regs.get .r9 = addr (funds a (i+1)) := by
    rw [regs84,keep80 .r9 (by decide),set76,keep69 _ (by decide),l.bal,show funds a (i+1) = funds a i+8 by unfold funds;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have cnt : s86.regs.get .r10 = addr n := by
    rw [regs84,set80,keep76 .r10 (by decide),keep69 .r10 (by decide),l.cnt]
    unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
  have rest := cont next _ H86 ⟨cur,bal,cnt,by rw [regs84,keep80 .rcx (by decide),keep76 .rcx (by decide),keep69 .rcx (by decide),l.dst],by rw [regs84,keep80 .rdi (by decide),keep76 .rdi (by decide),keep69 .rdi (by decide),l.st]⟩
  have run84 := prepend ha H84 (loaded ha H84) (op := i84) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq84 rfl rfl rfl (items := []) rfl rest
  have run80 := prepend ha H80 (loaded ha H80) (op := i80) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq80 rfl rfl rfl (items := []) rfl run84
  have run76 := prepend ha H76 (loaded ha H76) (op := i76) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq76 rfl rfl rfl (items := []) rfl run80
  have run69 := prepend ha H69 (loaded ha H69) (op := i69) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq69 rfl rfl rfl (items := []) rfl run76
  exact run69

private theorem storeTarget {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = true) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Applied m a i mem.read)
    (s203 : Cpu) (H203 : At e s203 203 mem) (l : Paying a i (n+1) s203)
    (outside : leaves (a.bal i) (a.eff i)) (val203 : s203.regs.get .r11 = addr (target a i)) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Applied m a (i+1) mem.read →
      ∀ s, At e s 113 mem → Paying a (i+1) n s → Tracks e m a s (payLog e a (i+1) n)) :
    Tracks e m a s203 (prefixPath ((e.base+addr 203,i203) :: []) [⟨true,addr (cell a i),8⟩] (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n))) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hr := he.row hi
  obtain ⟨s207,eq203⟩ : ∃ t, t = step i203 s203 := ⟨_,rfl⟩
  have loc203 : s203.regs.get .r8 + addr 80 = addr (cell a i) := by
    rw [l.cur,← BitVec.ofNat_add] <;> rfl
  have obs203 : accessOf i203 s203 = [⟨true,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i203,Ea.addr,Ea.offset] <;> simpa [addr] using loc203
  have regs203 : s207.regs = s203.regs := by rw [eq203,i203Step H203.live];rfl
  have H207 : At e s207 207 s207.mem := by
    rw [eq203,i203Step H203.live]
    exact ⟨H203.live,by rw [Cpu.setRip_rip,H203.pc,BitVec.add_assoc];rfl,rfl,H203.regs,H203.direction,H203.fp⟩
  have mem203 : s207.mem = s203.mem.writeSize .q (addr (cell a i)) (addr (target a i)) := by
    rw [eq203,i203Step H203.live,loc203,val203] <;> rfl
  obtain ⟨img207,wr⟩ := write ha (old := s203.mem) (by rw [H203.memory];exact img) (cell a i) (target a i)
    (by unfold Fits cell;omega) (by rw [rounded outside];omega) (fun _ h => .inr ⟨i,hi,h⟩)
  rw [← mem203] at img207 wr
  rw [H203.memory] at wr
  have rest := advance ha hg img207 (paid.step he hi wr)
    _ H207 ⟨by rw [regs203,l.cur],by rw [regs203,l.bal],by rw [regs203,l.cnt],by rw [regs203,l.dst]⟩ cont
  have run203 := prepend ha H203 (by rw [H203.memory];exact img) (op := i203) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq203 rfl rfl rfl obs203 rest
  exact run203

private theorem clamp {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = true) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Applied m a i mem.read)
    (s195 : Cpu) (H195 : At e s195 195 mem) (l : Paying a i (n+1) s195)
    (outside : leaves (a.bal i) (a.eff i))
    (amount : s195.regs.get .r11 = addr (a.bal i - a.bal i % 1000000000)) (limit : s195.regs.get .rax = addr (cap a i)) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Applied m a (i+1) mem.read →
      ∀ s, At e s 113 mem → Paying a (i+1) n s → Tracks e m a s (payLog e a (i+1) n)) :
    Tracks e m a s195 (clampPath e a i (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n))) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hr := he.row hi
  have hc : cap a i < 2^64 := by unfold cap;split <;> decide
  obtain ⟨s198,eq195⟩ : ∃ t, t = step i195 s195 := ⟨_,rfl⟩
  obtain ⟨H198,regs195,flags195⟩ := i195Write H195 eq195
  obtain ⟨s200,eq198⟩ : ∃ t, t = step i198 s198 := ⟨_,rfl⟩
  obtain ⟨H200,regs198⟩ := jump198 ha hg img H198 eq198 (¬cap a i < a.bal i - a.bal i % 1000000000) (by
    rw [flags195]
    change Cc.eval .ae (Flags.sub .q _ _ _) = _
    rw [above,amount,limit,valNat hc,valNat (by omega)])
  have rest : Tracks e m a s200
      (if ¬cap a i < a.bal i - a.bal i % 1000000000 then prefixPath ((e.base+addr 203,i203) :: []) [⟨true,addr (cell a i),8⟩] (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n)) else prefixPath ((e.base+addr 200,i200) :: (e.base+addr 203,i203) :: []) [⟨true,addr (cell a i),8⟩] (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n))) := by
    refine choose H200 ?_ ?_
    · intro enough hx
      exact storeTarget he ha hg count img paid _ hx ⟨by rw [regs198,regs195,l.cur],by rw [regs198,regs195,l.bal],by rw [regs198,regs195,l.cnt],by rw [regs198,regs195,l.dst]⟩ outside
        (by rw [regs198,regs195,amount,rounded outside,Nat.min_eq_left (by omega)]) cont
    · intro little H200
      obtain ⟨s203,eq200⟩ : ∃ t, t = step i200 s200 := ⟨_,rfl⟩
      obtain ⟨H203,set200,keep200⟩ := i200Write H200 eq200
      have rest := storeTarget he ha hg count img paid _ H203 ⟨by rw [keep200 .r8 (by decide),regs198,regs195,l.cur],by rw [keep200 .r9 (by decide),regs198,regs195,l.bal],by rw [keep200 .r10 (by decide),regs198,regs195,l.cnt],by rw [keep200 .rcx (by decide),regs198,regs195,l.dst]⟩ outside
        (by rw [set200,regs198,regs195,limit,rounded outside,Nat.min_eq_right (by omega)]) cont
      have run200 := prepend ha H200 (by rw [H200.memory];exact img) (op := i200) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq200 rfl rfl rfl (items := []) rfl rest
      exact run200
  have run198 := prepend ha H198 (by rw [H198.memory];exact img) (op := i198) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq198 rfl rfl rfl (items := []) rfl rest
  have run195 := prepend ha H195 (by rw [H195.memory];exact img) (op := i195) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq195 rfl rfl rfl (items := []) rfl run198
  exact run195

private theorem adjustRow {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = true) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Applied m a i mem.read)
    (s152 : Cpu) (H152 : At e s152 152 mem) (l : Paying a i (n+1) s152)
    (outside : leaves (a.bal i) (a.eff i)) (balance : s152.regs.get .rax = addr (a.bal i)) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Applied m a (i+1) mem.read →
      ∀ s, At e s 113 mem → Paying a (i+1) n s → Tracks e m a s (payLog e a (i+1) n)) :
    Tracks e m a s152 (changePath e a i (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n))) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hr := he.row hi
  obtain ⟨s155,eq152⟩ : ∃ t, t = step i152 s152 := ⟨_,rfl⟩
  obtain ⟨H155,set152,keep152⟩ := i152Write H152 eq152
  obtain ⟨s160,eq155⟩ : ∃ t, t = step i155 s155 := ⟨_,rfl⟩
  obtain ⟨H160,set155,keep155⟩ := i155Write H155 eq155
  obtain ⟨s162,eq160⟩ : ∃ t, t = step i160 s160 := ⟨_,rfl⟩
  obtain ⟨H162,set160,keep160⟩ := i160Write H160 eq160
  obtain ⟨s165,eq162⟩ : ∃ t, t = step i162 s162 := ⟨_,rfl⟩
  have divisor : s162.regs.get .rsi = addr 1000000000 := by rw [keep160 _ (by decide),set155];rfl
  obtain ⟨H165,set162,keep162⟩ := divide H162 eq162 set160 (by rw [divisor];decide)
  have rem : s165.regs.get .rdx = addr (a.bal i % 1000000000) := by
    rw [set162,divisor,keep160 _ (by decide),keep155 _ (by decide),keep152 _ (by decide),balance,
      valNat (by omega),valNat (by decide)]
  obtain ⟨s168,eq165⟩ : ∃ t, t = step i165 s165 := ⟨_,rfl⟩
  obtain ⟨H168,set165,keep165⟩ := i165Write H165 eq165
  obtain ⟨s178,eq168⟩ : ∃ t, t = step i168 s168 := ⟨_,rfl⟩
  obtain ⟨H178,set168,keep168⟩ := i168Write H168 eq168
  have price : s178.regs.get .r11 = addr (a.bal i - a.bal i % 1000000000) := by
    rw [keep168 _ (by decide),set165,rem,keep162 .r11 (by decide) (by decide),keep160 .r11 (by decide),keep155 .r11 (by decide),set152,balance]
    have := Nat.mod_le (a.bal i) 1000000000
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub,valNat (by omega),valNat (by omega),valNat (by omega)]
    omega
  obtain ⟨s183,eq178⟩ : ∃ t, t = step i178 s178 := ⟨_,rfl⟩
  obtain ⟨H183,regs178,flags178⟩ := i178Write H178 eq178
  have loc178 : s178.regs.get .r8 + addr 48 = addr (cursor a i+48) := by
    rw [keep168 .r8 (by decide),keep165 .r8 (by decide),keep162 .r8 (by decide) (by decide),keep160 .r8 (by decide),keep155 .r8 (by decide),keep152 .r8 (by decide),l.cur,← BitVec.ofNat_add]
  have obs178 : accessOf i178 s178 = [⟨false,addr (cursor a i+48),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i178,Ea.addr,Ea.offset] <;> simpa [addr] using loc178
  have cred : u8At mem.read (cursor a i+48) = a.cred i := by
    rw [← low,(paid.reads he hi).2.2,low,he.credential i hi]
  have hc : a.cred i < 2^8 := by rw [← cred];exact (byteAt _ _).toBitVec.isLt
  obtain ⟨s185,eq183⟩ : ∃ t, t = step i183 s183 := ⟨_,rfl⟩
  obtain ⟨H185,regs183⟩ := jump183 ha hg img H183 eq183 (a.cred i ≠ 2) (by
    rw [flags178,loc178,H178.memory,byteRead _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),cred]
    exact flagB _ _ hc)
  have rest : Tracks e m a s185
      (if a.cred i ≠ 2 then clampPath e a i (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n)) else prefixPath ((e.base+addr 185,i185) :: []) [] (clampPath e a i (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n)))) := by
    refine choose H185 ?_ ?_
    · intro no hx
      exact clamp he ha hg count img paid _ hx ⟨by rw [regs183,regs178,keep168 .r8 (by decide),keep165 .r8 (by decide),keep162 .r8 (by decide) (by decide),keep160 .r8 (by decide),keep155 .r8 (by decide),keep152 .r8 (by decide),l.cur],by rw [regs183,regs178,keep168 .r9 (by decide),keep165 .r9 (by decide),keep162 .r9 (by decide) (by decide),keep160 .r9 (by decide),keep155 .r9 (by decide),keep152 .r9 (by decide),l.bal],by rw [regs183,regs178,keep168 .r10 (by decide),keep165 .r10 (by decide),keep162 .r10 (by decide) (by decide),keep160 .r10 (by decide),keep155 .r10 (by decide),keep152 .r10 (by decide),l.cnt],by rw [regs183,regs178,keep168 .rcx (by decide),keep165 .rcx (by decide),keep162 .rcx (by decide) (by decide),keep160 .rcx (by decide),keep155 .rcx (by decide),keep152 .rcx (by decide),l.dst]⟩ outside (by rw [regs183,regs178,price])
        (by rw [regs183,regs178,set168,show cap a i = 32000000000 from ite_eq_right (fun h => no h.2)];rfl) cont
    · intro yes H185
      obtain ⟨s195,eq185⟩ : ∃ t, t = step i185 s185 := ⟨_,rfl⟩
      obtain ⟨H195,set185,keep185⟩ := i185Write H185 eq185
      have rest := clamp he ha hg count img paid _ H195 ⟨by rw [keep185 .r8 (by decide),regs183,regs178,keep168 .r8 (by decide),keep165 .r8 (by decide),keep162 .r8 (by decide) (by decide),keep160 .r8 (by decide),keep155 .r8 (by decide),keep152 .r8 (by decide),l.cur],by rw [keep185 .r9 (by decide),regs183,regs178,keep168 .r9 (by decide),keep165 .r9 (by decide),keep162 .r9 (by decide) (by decide),keep160 .r9 (by decide),keep155 .r9 (by decide),keep152 .r9 (by decide),l.bal],by rw [keep185 .r10 (by decide),regs183,regs178,keep168 .r10 (by decide),keep165 .r10 (by decide),keep162 .r10 (by decide) (by decide),keep160 .r10 (by decide),keep155 .r10 (by decide),keep152 .r10 (by decide),l.cnt],by rw [keep185 .rcx (by decide),regs183,regs178,keep168 .rcx (by decide),keep165 .rcx (by decide),keep162 .rcx (by decide) (by decide),keep160 .rcx (by decide),keep155 .rcx (by decide),keep152 .rcx (by decide),l.dst]⟩ outside
        (by rw [keep185 _ (by decide),regs183,regs178,price])
        (by rw [set185,show cap a i = 2048000000000 from ite_eq_left ⟨hg,by omega⟩];rfl) cont
      have run185 := prepend ha H185 (by rw [H185.memory];exact img) (op := i185) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq185 rfl rfl rfl (items := []) rfl rest
      exact run185
  have run183 := prepend ha H183 (by rw [H183.memory];exact img) (op := i183) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq183 rfl rfl rfl (items := []) rfl rest
  have run178 := prepend ha H178 (by rw [H178.memory];exact img) (op := i178) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq178 rfl rfl rfl obs178 run183
  have run168 := prepend ha H168 (by rw [H168.memory];exact img) (op := i168) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq168 rfl rfl rfl (items := []) rfl run178
  have run165 := prepend ha H165 (by rw [H165.memory];exact img) (op := i165) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq165 rfl rfl rfl (items := []) rfl run168
  have run162 := prepend ha H162 (by rw [H162.memory];exact img) (op := i162) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq162 rfl rfl rfl (items := []) rfl run165
  have run160 := prepend ha H160 (by rw [H160.memory];exact img) (op := i160) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq160 rfl rfl rfl (items := []) rfl run162
  have run155 := prepend ha H155 (by rw [H155.memory];exact img) (op := i155) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq155 rfl rfl rfl (items := []) rfl run160
  have run152 := prepend ha H152 (by rw [H152.memory];exact img) (op := i152) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq152 rfl rfl rfl (items := []) rfl run155
  exact run152

private theorem applyRow {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = true) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Applied m a i mem.read)
    (s118 : Cpu) (H118 : At e s118 118 mem) (l : Paying a i (n+1) s118)
    (ok : allValid a) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Applied m a (i+1) mem.read →
      ∀ s, At e s 113 mem → Paying a (i+1) n s → Tracks e m a s (payLog e a (i+1) n)) :
    Tracks e m a s118 (prefixPath ((e.base+addr 118,i118) :: (e.base+addr 121,i121) :: (e.base+addr 125,i125) :: (e.base+addr 128,i128) :: (e.base+addr 135,i135) :: (e.base+addr 138,i138) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] (if 250000000 + a.bal i < a.eff i then changePath e a i (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n)) else (prefixPath ((e.base+addr 140,i140) :: (e.base+addr 147,i147) :: (e.base+addr 150,i150) :: []) [] (if ¬1250000000 + a.eff i < a.bal i then (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n)) else changePath e a i (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n)))))) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hr := he.row hi
  have sums := ok i hi
  unfold safe at sums
  obtain ⟨s121,eq118⟩ : ∃ t, t = step i118 s118 := ⟨_,rfl⟩
  obtain ⟨H121,set118,keep118⟩ := i118Write H118 eq118
  obtain ⟨s125,eq121⟩ : ∃ t, t = step i121 s121 := ⟨_,rfl⟩
  obtain ⟨H125,set121,keep121⟩ := i121Write H121 eq121
  have loc118 : s118.regs.get .r9 + addr 0 = addr (funds a i) := by rw [l.bal,← BitVec.ofNat_add,Nat.add_zero]
  have obs118 : accessOf i118 s118 = [⟨false,addr (funds a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i118,Ea.addr,Ea.offset] <;> simpa [addr] using loc118
  have val118 : s121.regs.get .rax = addr (a.bal i) := by
    rw [set118,loc118,H118.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),(paid.reads he hi).1]
  have loc121 : s121.regs.get .r8 + addr 80 = addr (cell a i) := by rw [keep118 _ (by decide),l.cur,← BitVec.ofNat_add];rfl
  have obs121 : accessOf i121 s121 = [⟨false,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i121,Ea.addr,Ea.offset] <;> simpa [addr] using loc121
  have val121 : s125.regs.get .r11 = addr (a.eff i) := by
    rw [set121,loc121,H121.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;unfold cell;omega),(paid.reads he hi).2.1]
  obtain ⟨s128,eq125⟩ : ∃ t, t = step i125 s125 := ⟨_,rfl⟩
  obtain ⟨H128,set125,keep125⟩ := i125Write H125 eq125
  obtain ⟨s135,eq128⟩ : ∃ t, t = step i128 s128 := ⟨_,rfl⟩
  obtain ⟨H135,set128,keep128⟩ := i128Write H128 eq128
  have seed128 : s128.regs.get .rdx = addr (a.bal i) := by rw [set125,keep121 _ (by decide),val118]
  have sum128 : s135.regs.get .rdx = addr (250000000 + a.bal i) := by
    rw [set128,seed128,Nat.add_comm 250000000]
    unfold addr;rw [BitVec.ofNat_add];rfl
  obtain ⟨s138,eq135⟩ : ∃ t, t = step i135 s135 := ⟨_,rfl⟩
  obtain ⟨H138,regs135,flags135⟩ := i135Write H135 eq135
  obtain ⟨s140,eq138⟩ : ∃ t, t = step i138 s138 := ⟨_,rfl⟩
  obtain ⟨H140,regs138⟩ := jump138 ha hg img H138 eq138 (250000000 + a.bal i < a.eff i) (by
    rw [flags135];change Cc.eval .b (Flags.sub .q _ _ _) = _
    rw [below,sum128,keep128 _ (by decide),keep125 _ (by decide),val121,valNat (by omega),valNat (by omega)])
  have rest : Tracks e m a s140 (if 250000000 + a.bal i < a.eff i then changePath e a i (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n)) else (prefixPath ((e.base+addr 140,i140) :: (e.base+addr 147,i147) :: (e.base+addr 150,i150) :: []) [] (if ¬1250000000 + a.eff i < a.bal i then (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n)) else changePath e a i (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n))))) := by
    refine choose H140 ?_ ?_
    · intro down hx
      exact adjustRow he ha hg count img paid _ hx ⟨by rw [regs138,regs135,keep128 .r8 (by decide),keep125 .r8 (by decide),keep121 .r8 (by decide),keep118 .r8 (by decide),l.cur],by rw [regs138,regs135,keep128 .r9 (by decide),keep125 .r9 (by decide),keep121 .r9 (by decide),keep118 .r9 (by decide),l.bal],by rw [regs138,regs135,keep128 .r10 (by decide),keep125 .r10 (by decide),keep121 .r10 (by decide),keep118 .r10 (by decide),l.cnt],by rw [regs138,regs135,keep128 .rcx (by decide),keep125 .rcx (by decide),keep121 .rcx (by decide),keep118 .rcx (by decide),l.dst]⟩ (Or.inl (by omega))
        (by rw [regs138,regs135,keep128 .rax (by decide),keep125 .rax (by decide),keep121 .rax (by decide),val118]) cont
    · intro down H140
      obtain ⟨s147,eq140⟩ : ∃ t, t = step i140 s140 := ⟨_,rfl⟩
      obtain ⟨H147,set140,keep140⟩ := i140Write H140 eq140
      have seed140 : s140.regs.get .r11 = addr (a.eff i) := by rw [regs138,regs135,keep128 .r11 (by decide),keep125 .r11 (by decide),val121]
      have sum140 : s147.regs.get .r11 = addr (1250000000 + a.eff i) := by
        rw [set140,seed140,Nat.add_comm 1250000000]
        unfold addr;rw [BitVec.ofNat_add];rfl
      obtain ⟨s150,eq147⟩ : ∃ t, t = step i147 s147 := ⟨_,rfl⟩
      obtain ⟨H150,regs147,flags147⟩ := i147Write H147 eq147
      obtain ⟨s152,eq150⟩ : ∃ t, t = step i150 s150 := ⟨_,rfl⟩
      obtain ⟨H152,regs150⟩ := jump150 ha hg img H150 eq150 (¬1250000000 + a.eff i < a.bal i) (by
        rw [flags147];change Cc.eval .ae (Flags.sub .q _ _ _) = _
        rw [above,sum140,keep140 .rax (by decide),regs138,regs135,keep128 .rax (by decide),keep125 .rax (by decide),keep121 .rax (by decide),val118,valNat (by omega),valNat (by omega)])
      have rest : Tracks e m a s152 (if ¬1250000000 + a.eff i < a.bal i then (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n)) else changePath e a i (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n))) := by
        refine choose H152 ?_ ?_
        · intro no hx
          exact advance ha hg img (paid.stay he hi (by unfold leaves;omega)) _ hx ⟨by rw [regs150,regs147,keep140 .r8 (by decide),regs138,regs135,keep128 .r8 (by decide),keep125 .r8 (by decide),keep121 .r8 (by decide),keep118 .r8 (by decide),l.cur],by rw [regs150,regs147,keep140 .r9 (by decide),regs138,regs135,keep128 .r9 (by decide),keep125 .r9 (by decide),keep121 .r9 (by decide),keep118 .r9 (by decide),l.bal],by rw [regs150,regs147,keep140 .r10 (by decide),regs138,regs135,keep128 .r10 (by decide),keep125 .r10 (by decide),keep121 .r10 (by decide),keep118 .r10 (by decide),l.cnt],by rw [regs150,regs147,keep140 .rcx (by decide),regs138,regs135,keep128 .rcx (by decide),keep125 .rcx (by decide),keep121 .rcx (by decide),keep118 .rcx (by decide),l.dst]⟩ cont
        · intro yes hx
          exact adjustRow he ha hg count img paid _ hx ⟨by rw [regs150,regs147,keep140 .r8 (by decide),regs138,regs135,keep128 .r8 (by decide),keep125 .r8 (by decide),keep121 .r8 (by decide),keep118 .r8 (by decide),l.cur],by rw [regs150,regs147,keep140 .r9 (by decide),regs138,regs135,keep128 .r9 (by decide),keep125 .r9 (by decide),keep121 .r9 (by decide),keep118 .r9 (by decide),l.bal],by rw [regs150,regs147,keep140 .r10 (by decide),regs138,regs135,keep128 .r10 (by decide),keep125 .r10 (by decide),keep121 .r10 (by decide),keep118 .r10 (by decide),l.cnt],by rw [regs150,regs147,keep140 .rcx (by decide),regs138,regs135,keep128 .rcx (by decide),keep125 .rcx (by decide),keep121 .rcx (by decide),keep118 .rcx (by decide),l.dst]⟩ (Or.inr (by omega))
            (by rw [regs150,regs147,keep140 .rax (by decide),regs138,regs135,keep128 .rax (by decide),keep125 .rax (by decide),keep121 .rax (by decide),val118]) cont
      have run150 := prepend ha H150 (by rw [H150.memory];exact img) (op := i150) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq150 rfl rfl rfl (items := []) rfl rest
      have run147 := prepend ha H147 (by rw [H147.memory];exact img) (op := i147) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq147 rfl rfl rfl (items := []) rfl run150
      have run140 := prepend ha H140 (by rw [H140.memory];exact img) (op := i140) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq140 rfl rfl rfl (items := []) rfl run147
      exact run140
  have run138 := prepend ha H138 (by rw [H138.memory];exact img) (op := i138) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq138 rfl rfl rfl (items := []) rfl rest
  have run135 := prepend ha H135 (by rw [H135.memory];exact img) (op := i135) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq135 rfl rfl rfl (items := []) rfl run138
  have run128 := prepend ha H128 (by rw [H128.memory];exact img) (op := i128) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq128 rfl rfl rfl (items := []) rfl run135
  have run125 := prepend ha H125 (by rw [H125.memory];exact img) (op := i125) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq125 rfl rfl rfl (items := []) rfl run128
  have run121 := prepend ha H121 (by rw [H121.memory];exact img) (op := i121) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq121 rfl rfl rfl obs121 run125
  have run118 := prepend ha H118 (by rw [H118.memory];exact img) (op := i118) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq118 rfl rfl rfl obs118 run121
  exact run118

private theorem checkRow {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = true) {i n : Nat} (count : i+(n+1) = a.count)
    (s32 : Cpu) (H32 : At e s32 32 e.cpu.mem) (l : Checking a i (n+1) s32)
    (past : validThrough a i) (cont : validThrough a (i+1) → ∀ s, At e s 27 e.cpu.mem → Checking a (i+1) n s →
      Tracks e m a s (checkLog e a (i+1) n)) :
    Tracks e m a s32 (prefixPath ((e.base+addr 32,i32) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 45,i45) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] (if ¬250000000 + a.bal i < 2^64 then stop e a else prefixPath ((e.base+addr 51,i51) :: (e.base+addr 54,i54) :: []) [] (if 250000000 + a.bal i < a.eff i then (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)) else (prefixPath ((e.base+addr 56,i56) :: (e.base+addr 63,i63) :: []) [] (if ¬1250000000 + a.eff i < 2^64 then stop e a else (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n))))))) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hr := he.row hi
  obtain ⟨s35,eq32⟩ : ∃ t, t = step i32 s32 := ⟨_,rfl⟩
  obtain ⟨H35,set32,keep32⟩ := i32Write H32 eq32
  obtain ⟨s39,eq35⟩ : ∃ t, t = step i35 s35 := ⟨_,rfl⟩
  obtain ⟨H39,set35,keep35⟩ := i35Write H35 eq35
  have loc32 : s32.regs.get .r9 + addr 0 = addr (funds a i) := by rw [l.bal,← BitVec.ofNat_add,Nat.add_zero]
  have obs32 : accessOf i32 s32 = [⟨false,addr (funds a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i32,Ea.addr,Ea.offset] <;> simpa [addr] using loc32
  have val32 : s35.regs.get .rax = addr (a.bal i) := by
    rw [set32,loc32,H32.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.balance i hi]
  have loc35 : s35.regs.get .r8 + addr 80 = addr (cell a i) := by rw [keep32 _ (by decide),l.cur,← BitVec.ofNat_add];rfl
  have obs35 : accessOf i35 s35 = [⟨false,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i35,Ea.addr,Ea.offset] <;> simpa [addr] using loc35
  have val35 : s39.regs.get .r11 = addr (a.eff i) := by
    rw [set35,loc35,H35.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;unfold cell;omega),he.effective i hi]
  obtain ⟨s45,eq39⟩ : ∃ t, t = step i39 s39 := ⟨_,rfl⟩
  obtain ⟨H45,set39,keep39⟩ := i39Write H39 eq39
  have seed39 : s39.regs.get .rax = addr (a.bal i) := by rw [keep35 _ (by decide),val32]
  have sum39 : s45.regs.get .rax = addr (250000000 + a.bal i) := by
    rw [set39,seed39,Nat.add_comm 250000000]
    unfold addr;rw [BitVec.ofNat_add];rfl
  obtain ⟨s51,eq45⟩ : ∃ t, t = step i45 s45 := ⟨_,rfl⟩
  obtain ⟨H51,regs45⟩ := jump45 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H45 eq45 (¬250000000 + a.bal i < 2^64) (by
    rw [eq39,i39Step H39.live]
    change Cc.eval .b (Flags.add .q (s39.regs.get .rax) (addr 250000000) s39.flags) = _
    rw [carry,seed39,valNat (by omega),valNat (by decide),Nat.add_comm 250000000])
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  have rest : Tracks e m a s51 (if ¬250000000 + a.bal i < 2^64 then stop e a else prefixPath ((e.base+addr 51,i51) :: (e.base+addr 54,i54) :: []) [] (if 250000000 + a.bal i < a.eff i then (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)) else (prefixPath ((e.base+addr 56,i56) :: (e.base+addr 63,i63) :: []) [] (if ¬1250000000 + a.eff i < 2^64 then stop e a else (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)))))) := by
    refine choose H51 ?_ ?_
    · intro over hx
      exact finish234 he ha hg img _ hx (by rw [regs45,keep39 .rcx (by decide),keep35 .rcx (by decide),keep32 .rcx (by decide),l.dst])
        (fun h => by have := (h i hi).1;omega) (funext ha.2.memory)
    · intro ok H51
      obtain ⟨s54,eq51⟩ : ∃ t, t = step i51 s51 := ⟨_,rfl⟩
      obtain ⟨H54,regs51,flags51⟩ := i51Write H51 eq51
      obtain ⟨s56,eq54⟩ : ∃ t, t = step i54 s54 := ⟨_,rfl⟩
      obtain ⟨H56,regs54⟩ := jump54 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H54 eq54 (250000000 + a.bal i < a.eff i) (by
        rw [flags51];change Cc.eval .b (Flags.sub .q _ _ _) = _
        rw [below,regs45,sum39,keep39 _ (by decide),val35,valNat (by omega),valNat (by omega)])
      have rest : Tracks e m a s56 (if 250000000 + a.bal i < a.eff i then (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)) else (prefixPath ((e.base+addr 56,i56) :: (e.base+addr 63,i63) :: []) [] (if ¬1250000000 + a.eff i < 2^64 then stop e a else (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n))))) := by
        refine choose H56 ?_ ?_
        · intro down hx
          exact advanceCheck ha hg (checkedNext past (by unfold safe;omega)) _ hx ⟨by rw [regs54,regs51,regs45,keep39 .r8 (by decide),keep35 .r8 (by decide),keep32 .r8 (by decide),l.cur],by rw [regs54,regs51,regs45,keep39 .r9 (by decide),keep35 .r9 (by decide),keep32 .r9 (by decide),l.bal],by rw [regs54,regs51,regs45,keep39 .r10 (by decide),keep35 .r10 (by decide),keep32 .r10 (by decide),l.cnt],by rw [regs54,regs51,regs45,keep39 .rcx (by decide),keep35 .rcx (by decide),keep32 .rcx (by decide),l.dst],by rw [regs54,regs51,regs45,keep39 .rdi (by decide),keep35 .rdi (by decide),keep32 .rdi (by decide),l.st]⟩ cont
        · intro down H56
          obtain ⟨s63,eq56⟩ : ∃ t, t = step i56 s56 := ⟨_,rfl⟩
          obtain ⟨H63,set56,keep56⟩ := i56Write H56 eq56
          have seed56 : s56.regs.get .r11 = addr (a.eff i) := by rw [regs54,regs51,regs45,keep39 .r11 (by decide),val35]
          have sum56 : s63.regs.get .r11 = addr (1250000000 + a.eff i) := by
            rw [set56,seed56,Nat.add_comm 1250000000]
            unfold addr;rw [BitVec.ofNat_add];rfl
          obtain ⟨s69,eq63⟩ : ∃ t, t = step i63 s63 := ⟨_,rfl⟩
          obtain ⟨H69,regs63⟩ := jump63 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H63 eq63 (¬1250000000 + a.eff i < 2^64) (by
            rw [eq56,i56Step H56.live]
            change Cc.eval .b (Flags.add .q (s56.regs.get .r11) (addr 1250000000) s56.flags) = _
            rw [carry,seed56,valNat (by omega),valNat (by decide),Nat.add_comm 1250000000])
          have rest : Tracks e m a s69 (if ¬1250000000 + a.eff i < 2^64 then stop e a else (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n))) := by
            refine choose H69 ?_ ?_
            · intro over hx
              exact finish234 he ha hg img _ hx (by rw [regs63,keep56 .rcx (by decide),regs54,regs51,regs45,keep39 .rcx (by decide),keep35 .rcx (by decide),keep32 .rcx (by decide),l.dst])
                (fun h => by have hh := h i hi;unfold safe at hh;omega) (funext ha.2.memory)
            · intro upper hx
              exact advanceCheck ha hg (checkedNext past (by unfold safe;omega)) _ hx ⟨by rw [regs63,keep56 .r8 (by decide),regs54,regs51,regs45,keep39 .r8 (by decide),keep35 .r8 (by decide),keep32 .r8 (by decide),l.cur],by rw [regs63,keep56 .r9 (by decide),regs54,regs51,regs45,keep39 .r9 (by decide),keep35 .r9 (by decide),keep32 .r9 (by decide),l.bal],by rw [regs63,keep56 .r10 (by decide),regs54,regs51,regs45,keep39 .r10 (by decide),keep35 .r10 (by decide),keep32 .r10 (by decide),l.cnt],by rw [regs63,keep56 .rcx (by decide),regs54,regs51,regs45,keep39 .rcx (by decide),keep35 .rcx (by decide),keep32 .rcx (by decide),l.dst],by rw [regs63,keep56 .rdi (by decide),regs54,regs51,regs45,keep39 .rdi (by decide),keep35 .rdi (by decide),keep32 .rdi (by decide),l.st]⟩ cont
          have run63 := prepend ha H63 (loaded ha H63) (op := i63) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq63 rfl rfl rfl (items := []) rfl rest
          have run56 := prepend ha H56 (loaded ha H56) (op := i56) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq56 rfl rfl rfl (items := []) rfl run63
          exact run56
      have run54 := prepend ha H54 (loaded ha H54) (op := i54) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq54 rfl rfl rfl (items := []) rfl rest
      have run51 := prepend ha H51 (loaded ha H51) (op := i51) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq51 rfl rfl rfl (items := []) rfl run54
      exact run51
  have run45 := prepend ha H45 (loaded ha H45) (op := i45) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq45 rfl rfl rfl (items := []) rfl rest
  have run39 := prepend ha H39 (loaded ha H39) (op := i39) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq39 rfl rfl rfl (items := []) rfl run45
  have run35 := prepend ha H35 (loaded ha H35) (op := i35) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq35 rfl rfl rfl obs35 run39
  have run32 := prepend ha H32 (loaded ha H32) (op := i32) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq32 rfl rfl rfl obs32 run35
  exact run32

private theorem payLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = true) (n i : Nat) (count : i+n = a.count) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Applied m a i mem.read)
    (s113 : Cpu) (H113 : At e s113 113 mem) (l : Paying a i n s113)
    (ok : allValid a) :
    Tracks e m a s113 (payLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i mem s113 with
  | zero =>
    obtain ⟨s116,eq113⟩ : ∃ t, t = step i113 s113 := ⟨_,rfl⟩
    obtain ⟨H116,regs113,flags113⟩ := i113Write H113 eq113
    obtain ⟨s118,eq116⟩ : ∃ t, t = step i116 s116 := ⟨_,rfl⟩
    obtain ⟨H118,regs116⟩ := jump116 ha hg img H116 eq116 (0 = 0) (by
      rw [flags113]
      have zero : addr (0) = 0 ↔ 0 = 0 := natEq (0) 0 (by omega) (by decide)
      simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,l.cnt,BitVec.and_self]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq]
      exact iff_true_intro (zero.mpr rfl))
    rw [ite_eq_left rfl] at H118
    have eq : i = a.count := by omega
    subst i
    have rest := finish224 he ha hg img _ H118 (by rw [regs116,regs113,l.dst]) ok paid
    have run116 := prepend ha H116 (by rw [H116.memory];exact img) (op := i116) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq116 rfl rfl rfl (items := []) rfl rest
    have run113 := prepend ha H113 (by rw [H113.memory];exact img) (op := i113) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq113 rfl rfl rfl (items := []) rfl run116
    exact run113
  | succ n ih =>
    obtain ⟨s116,eq113⟩ : ∃ t, t = step i113 s113 := ⟨_,rfl⟩
    obtain ⟨H116,regs113,flags113⟩ := i113Write H113 eq113
    obtain ⟨s118,eq116⟩ : ∃ t, t = step i116 s116 := ⟨_,rfl⟩
    obtain ⟨H118,regs116⟩ := jump116 ha hg img H116 eq116 (n+1 = 0) (by
      rw [flags113]
      have zero : addr (n+1) = 0 ↔ n+1 = 0 := natEq (n+1) 0 (by omega) (by decide)
      simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,l.cnt,BitVec.and_self]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq]
      exact zero)
    rw [ite_eq_right (Nat.succ_ne_zero n)] at H118
    have rest := applyRow he ha hg count img paid _ H118 ⟨by rw [regs116,regs113,l.cur],by rw [regs116,regs113,l.bal],by rw [regs116,regs113,l.cnt],by rw [regs116,regs113,l.dst]⟩ ok (fun _ code post _ ht link => ih (i+1) (by omega) code post _ ht link)
    have run116 := prepend ha H116 (by rw [H116.memory];exact img) (op := i116) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq116 rfl rfl rfl (items := []) rfl rest
    have run113 := prepend ha H113 (by rw [H113.memory];exact img) (op := i113) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq113 rfl rfl rfl (items := []) rfl run116
    exact run113
private theorem prepare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = true) (s86 : Cpu) (H86 : At e s86 86 e.cpu.mem)
    (state : s86.regs.get .rdi = addr a.state) (dst : s86.regs.get .rcx = addr a.out) (ok : allValid a) :
    Tracks e m a s86 (prefixPath ((e.base+addr 86,(i86 (shape a))) :: (e.base+addr 93,i93) :: (e.base+addr 96,(i96 (shape a))) :: (e.base+addr 103,i103) :: (e.base+addr 106,(i106 (shape a))) :: []) [⟨false,addr (headAt a),8⟩,⟨false,addr (headAt a+16),8⟩,⟨false,addr (headAt a+8),8⟩] (payLog e a 0 a.count)) := by
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  obtain ⟨s93,eq86⟩ : ∃ t, t = step (i86 (shape a)) s86 := ⟨_,rfl⟩
  obtain ⟨H93,set86,keep86⟩ := i86Write (shape a) H86 eq86
  have loc86 : s86.regs.get .rdi + addr (valRef (shape a)+0) = addr (headAt a) := by rw [state,← BitVec.ofNat_add];unfold headAt;simp only [Nat.add_assoc,Nat.add_zero]
  have obs86 : accessOf (i86 (shape a)) s86 = [⟨false,addr (headAt a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i86,Ea.addr,Ea.offset] <;> simpa [addr] using loc86
  have val86 : s93.regs.get .r8 = addr (a.vals) := by
    rw [set86,loc86,H86.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.valsEq]
  obtain ⟨s96,eq93⟩ : ∃ t, t = step i93 s93 := ⟨_,rfl⟩
  obtain ⟨H96,set93,keep93⟩ := i93Write H93 eq93
  obtain ⟨s103,eq96⟩ : ∃ t, t = step (i96 (shape a)) s96 := ⟨_,rfl⟩
  obtain ⟨H103,set96,keep96⟩ := i96Write (shape a) H96 eq96
  have loc96 : s96.regs.get .rdi + addr (valRef (shape a)+16) = addr (headAt a+16) := by rw [keep93 .rdi (by decide),keep86 .rdi (by decide),state,← BitVec.ofNat_add];unfold headAt;simp only [Nat.add_assoc,Nat.add_zero]
  have obs96 : accessOf (i96 (shape a)) s96 = [⟨false,addr (headAt a+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i96,Ea.addr,Ea.offset] <;> simpa [addr] using loc96
  have val96 : s103.regs.get .r9 = addr (a.bals) := by
    rw [set96,loc96,H96.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.balsEq]
  obtain ⟨s106,eq103⟩ : ∃ t, t = step i103 s103 := ⟨_,rfl⟩
  obtain ⟨H106,set103,keep103⟩ := i103Write H103 eq103
  obtain ⟨s113,eq106⟩ : ∃ t, t = step (i106 (shape a)) s106 := ⟨_,rfl⟩
  obtain ⟨H113,set106,keep106⟩ := i106Write (shape a) H106 eq106
  have loc106 : s106.regs.get .rdi + addr (valRef (shape a)+8) = addr (headAt a+8) := by rw [keep103 .rdi (by decide),keep96 .rdi (by decide),keep93 .rdi (by decide),keep86 .rdi (by decide),state,← BitVec.ofNat_add];unfold headAt;simp only [Nat.add_assoc,Nat.add_zero]
  have obs106 : accessOf (i106 (shape a)) s106 = [⟨false,addr (headAt a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i106,Ea.addr,Ea.offset] <;> simpa [addr] using loc106
  have val106 : s113.regs.get .r10 = addr (a.count) := by
    rw [set106,loc106,H106.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.countEq]
  have cur : s113.regs.get .r8 = addr (cursor a 0) := by
    rw [keep106 .r8 (by decide),keep103 .r8 (by decide),keep96 .r8 (by decide),set93,val86,keep86 .rdi (by decide),state,← BitVec.ofNat_add,Nat.add_comm];rfl
  have bal : s113.regs.get .r9 = addr (funds a 0) := by
    rw [keep106 .r9 (by decide),set103,val96,keep96 .rdi (by decide),keep93 .rdi (by decide),keep86 .rdi (by decide),state,← BitVec.ofNat_add,Nat.add_comm];rfl
  have rest := payLoop he ha hg a.count 0 (by omega) (by rw [← ha.1.loaded];exact ha.2.loaded)
    (by rw [show e.cpu.mem.read = m from funext ha.2.memory];exact start m a) _ H113 ⟨cur,bal,val106,by rw [keep106 .rcx (by decide),keep103 .rcx (by decide),keep96 .rcx (by decide),keep93 .rcx (by decide),keep86 .rcx (by decide),dst]⟩ ok
  have run106 := prepend ha H106 (loaded ha H106) (op := (i106 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq106 rfl rfl rfl obs106 rest
  have run103 := prepend ha H103 (loaded ha H103) (op := i103) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq103 rfl rfl rfl (items := []) rfl run106
  have run96 := prepend ha H96 (loaded ha H96) (op := (i96 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq96 rfl rfl rfl obs96 run103
  have run93 := prepend ha H93 (loaded ha H93) (op := i93) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq93 rfl rfl rfl (items := []) rfl run96
  have run86 := prepend ha H86 (loaded ha H86) (op := (i86 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq86 rfl rfl rfl obs86 run93
  exact run86

private theorem checkLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).late = true) (n i : Nat) (count : i+n = a.count)
    (s27 : Cpu) (H27 : At e s27 27 e.cpu.mem) (l : Checking a i n s27)
    (past : validThrough a i) :
    Tracks e m a s27 (checkLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i s27 with
  | zero =>
    obtain ⟨s30,eq27⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
    obtain ⟨H30,regs27,flags27⟩ := i27Write H27 eq27
    obtain ⟨s32,eq30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
    obtain ⟨H32,regs30⟩ := jump30 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H30 eq30 (0 = 0) (by
      rw [flags27]
      have zero : addr (0) = 0 ↔ 0 = 0 := natEq (0) 0 (by omega) (by decide)
      simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,l.cnt,BitVec.and_self]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq]
      exact iff_true_intro (zero.mpr rfl))
    rw [ite_eq_left rfl] at H32
    have eq : i = a.count := by omega
    subst i
    have rest := prepare he ha hg _ H32 (by rw [regs30,regs27,l.st]) (by rw [regs30,regs27,l.dst]) past
    have run30 := prepend ha H30 (loaded ha H30) (op := i30) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq30 rfl rfl rfl (items := []) rfl rest
    have run27 := prepend ha H27 (loaded ha H27) (op := i27) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq27 rfl rfl rfl (items := []) rfl run30
    exact run27
  | succ n ih =>
    obtain ⟨s30,eq27⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
    obtain ⟨H30,regs27,flags27⟩ := i27Write H27 eq27
    obtain ⟨s32,eq30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
    obtain ⟨H32,regs30⟩ := jump30 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H30 eq30 (n+1 = 0) (by
      rw [flags27]
      have zero : addr (n+1) = 0 ↔ n+1 = 0 := natEq (n+1) 0 (by omega) (by decide)
      simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,l.cnt,BitVec.and_self]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq]
      exact zero)
    rw [ite_eq_right (Nat.succ_ne_zero n)] at H32
    have rest := checkRow he ha hg count _ H32 ⟨by rw [regs30,regs27,l.cur],by rw [regs30,regs27,l.bal],by rw [regs30,regs27,l.cnt],by rw [regs30,regs27,l.dst],by rw [regs30,regs27,l.st]⟩ past (fun through _ ht link => ih (i+1) (by omega) _ ht link through)
    have run30 := prepend ha H30 (loaded ha H30) (op := i30) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq30 rfl rfl rfl (items := []) rfl rest
    have run27 := prepend ha H27 (loaded ha H27) (op := i27) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq27 rfl rfl rfl (items := []) rfl run30
    exact run27
theorem run (e : Env) (m : Memory) (a : Args) (hg : (shape a).late = true) (he : Entry m a) (ha : admitted e m a) :
    Tracks e m a e.cpu (path e a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have dst : s0.regs.get .rcx = addr a.out := ha.2.argValues 3 (by simp [argsList])
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  obtain ⟨s7,eq0⟩ : ∃ t, t = step (i0 (shape a)) s0 := ⟨_,rfl⟩
  obtain ⟨H7,set0,keep0⟩ := i0Write (shape a) H0 eq0
  have loc0 : s0.regs.get .rdi + addr (valRef (shape a)+0) = addr (headAt a) := by rw [state,← BitVec.ofNat_add];unfold headAt;simp only [Nat.add_assoc,Nat.add_zero]
  have obs0 : accessOf (i0 (shape a)) s0 = [⟨false,addr (headAt a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  have val0 : s7.regs.get .r8 = addr (a.vals) := by
    rw [set0,loc0,H0.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.valsEq]
  obtain ⟨s10,eq7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  obtain ⟨H10,set7,keep7⟩ := i7Write H7 eq7
  obtain ⟨s17,eq10⟩ : ∃ t, t = step (i10 (shape a)) s10 := ⟨_,rfl⟩
  obtain ⟨H17,set10,keep10⟩ := i10Write (shape a) H10 eq10
  have loc10 : s10.regs.get .rdi + addr (valRef (shape a)+16) = addr (headAt a+16) := by rw [keep7 .rdi (by decide),keep0 .rdi (by decide),state,← BitVec.ofNat_add];unfold headAt;simp only [Nat.add_assoc,Nat.add_zero]
  have obs10 : accessOf (i10 (shape a)) s10 = [⟨false,addr (headAt a+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset] <;> simpa [addr] using loc10
  have val10 : s17.regs.get .r9 = addr (a.bals) := by
    rw [set10,loc10,H10.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.balsEq]
  obtain ⟨s20,eq17⟩ : ∃ t, t = step i17 s17 := ⟨_,rfl⟩
  obtain ⟨H20,set17,keep17⟩ := i17Write H17 eq17
  obtain ⟨s27,eq20⟩ : ∃ t, t = step (i20 (shape a)) s20 := ⟨_,rfl⟩
  obtain ⟨H27,set20,keep20⟩ := i20Write (shape a) H20 eq20
  have loc20 : s20.regs.get .rdi + addr (valRef (shape a)+8) = addr (headAt a+8) := by rw [keep17 .rdi (by decide),keep10 .rdi (by decide),keep7 .rdi (by decide),keep0 .rdi (by decide),state,← BitVec.ofNat_add];unfold headAt;simp only [Nat.add_assoc,Nat.add_zero]
  have obs20 : accessOf (i20 (shape a)) s20 = [⟨false,addr (headAt a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i20,Ea.addr,Ea.offset] <;> simpa [addr] using loc20
  have val20 : s27.regs.get .r10 = addr (a.count) := by
    rw [set20,loc20,H20.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.countEq]
  have cur : s27.regs.get .r8 = addr (cursor a 0) := by
    rw [keep20 .r8 (by decide),keep17 .r8 (by decide),keep10 .r8 (by decide),set7,val0,keep0 .rdi (by decide),state,← BitVec.ofNat_add,Nat.add_comm];rfl
  have bal : s27.regs.get .r9 = addr (funds a 0) := by
    rw [keep20 .r9 (by decide),set17,val10,keep10 .rdi (by decide),keep7 .rdi (by decide),keep0 .rdi (by decide),state,← BitVec.ofNat_add,Nat.add_comm];rfl
  have rest := checkLoop he ha hg a.count 0 (by omega) _ H27 ⟨cur,bal,val20,by rw [keep20 .rcx (by decide),keep17 .rcx (by decide),keep10 .rcx (by decide),keep7 .rcx (by decide),keep0 .rcx (by decide),dst],by rw [keep20 .rdi (by decide),keep17 .rdi (by decide),keep10 .rdi (by decide),keep7 .rdi (by decide),keep0 .rdi (by decide),state]⟩ (by intro i hi;omega)
  have run20 := prepend ha H20 (loaded ha H20) (op := (i20 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq20 rfl rfl rfl obs20 rest
  have run17 := prepend ha H17 (loaded ha H17) (op := i17) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq17 rfl rfl rfl (items := []) rfl run20
  have run10 := prepend ha H10 (loaded ha H10) (op := (i10 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq10 rfl rfl rfl obs10 run17
  have run7 := prepend ha H7 (loaded ha H7) (op := i7) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq7 rfl rfl rfl (items := []) rfl run10
  have run0 := prepend ha H0 (loaded ha H0) (op := (i0 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq0 rfl rfl rfl obs0 run7
  exact run0
private theorem bound (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (path e a) (stepBound m a) := by
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  have empty : Allowed e a [] := by intro _ h;cases h
  have ret : Allowed e a (returnData e) := fun _ h => .inl (List.mem_singleton.mp h)
  have output : okAccess e a ⟨true,addr a.out,8⟩ :=
    .inr (.inr ⟨a.out,8,he.outFit,fun _ q => .inl q,rfl⟩)
  have state (p n : Nat) (lo : a.state ≤ p) (hi : p+n ≤ a.state+a.extent) :
      okAccess e a ⟨false,addr p,n⟩ :=
    .inr (.inl ⟨p,n,by unfold Fits;omega,fun q h => by unfold Readable Within;unfold Within at h;omega,rfl⟩)
  have done : Safe e a (success e a) 3 := ⟨by simp [success],ret.add output⟩
  have bad : Safe e a (stop e a) 3 := ⟨by simp [stop],ret.add output⟩
  have calcSafe (i : Nat) (hi : i < a.count) (tail : Path) (k : Nat) (hs : Safe e a tail k) :
      Safe e a (changePath e a i tail) (k+13) := by
    have hr := he.row hi
    have writeCell : okAccess e a ⟨true,addr (cell a i),8⟩ :=
      .inr (.inr ⟨cell a i,8,by unfold Fits cell;omega,fun _ q => .inr ⟨i,hi,q⟩,rfl⟩)
    have clamp : Safe e a (clampPath e a i tail) (k+4) := by
      unfold clampPath
      split
      · exact ((hs.extend ((e.base+addr 203,i203) :: []) [⟨true,addr (cell a i),8⟩] (empty.add writeCell)).extend ((e.base+addr 195,i195) :: (e.base+addr 198,i198) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
      · exact ((hs.extend ((e.base+addr 200,i200) :: (e.base+addr 203,i203) :: []) [⟨true,addr (cell a i),8⟩] (empty.add writeCell)).extend ((e.base+addr 195,i195) :: (e.base+addr 198,i198) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
    unfold changePath
    split
    · exact (clamp.extend ((e.base+addr 152,i152) :: (e.base+addr 155,i155) :: (e.base+addr 160,i160) :: (e.base+addr 162,i162) :: (e.base+addr 165,i165) :: (e.base+addr 168,i168) :: (e.base+addr 178,i178) :: (e.base+addr 183,i183) :: []) [⟨false,addr (cursor a i+48),1⟩] (empty.add (state (cursor a i+48) 1 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
    · exact ((clamp.extend ((e.base+addr 185,i185) :: []) [] empty).extend ((e.base+addr 152,i152) :: (e.base+addr 155,i155) :: (e.base+addr 160,i160) :: (e.base+addr 162,i162) :: (e.base+addr 165,i165) :: (e.base+addr 168,i168) :: (e.base+addr 178,i178) :: (e.base+addr 183,i183) :: []) [⟨false,addr (cursor a i+48),1⟩] (empty.add (state (cursor a i+48) 1 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have pay (n i : Nat) (ct : i+n = a.count) : Safe e a (payLog e a i n) (5+28*n) := by
    induction n generalizing i with
    | zero => exact (done.extend ((e.base+addr 113,i113) :: (e.base+addr 116,i116) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hr := he.row hi
      have tail : Safe e a (prefixPath ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] (payLog e a (i+1) n)) (5+28*n+4) := ((ih (i+1) (by omega)).extend ((e.base+addr 207,i207) :: (e.base+addr 214,i214) :: (e.base+addr 218,i218) :: (e.base+addr 222,i222) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
      have update := calcSafe i hi _ _ tail
      rw [payLog]
      split
      · exact (update.extend ((e.base+addr 113,i113) :: (e.base+addr 116,i116) :: (e.base+addr 118,i118) :: (e.base+addr 121,i121) :: (e.base+addr 125,i125) :: (e.base+addr 128,i128) :: (e.base+addr 135,i135) :: (e.base+addr 138,i138) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
      · split
        · exact ((tail.extend ((e.base+addr 140,i140) :: (e.base+addr 147,i147) :: (e.base+addr 150,i150) :: []) [] empty).extend ((e.base+addr 113,i113) :: (e.base+addr 116,i116) :: (e.base+addr 118,i118) :: (e.base+addr 121,i121) :: (e.base+addr 125,i125) :: (e.base+addr 128,i128) :: (e.base+addr 135,i135) :: (e.base+addr 138,i138) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
        · exact ((update.extend ((e.base+addr 140,i140) :: (e.base+addr 147,i147) :: (e.base+addr 150,i150) :: []) [] empty).extend ((e.base+addr 113,i113) :: (e.base+addr 116,i116) :: (e.base+addr 118,i118) :: (e.base+addr 121,i121) :: (e.base+addr 125,i125) :: (e.base+addr 128,i128) :: (e.base+addr 135,i135) :: (e.base+addr 138,i138) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have check (n i : Nat) (ct : i+n = a.count) : Safe e a (checkLog e a i n) (12+28*a.count+14*n) := by
    induction n generalizing i with
    | zero => exact (((pay a.count 0 (by omega)).extend ((e.base+addr 86,(i86 (shape a))) :: (e.base+addr 93,i93) :: (e.base+addr 96,(i96 (shape a))) :: (e.base+addr 103,i103) :: (e.base+addr 106,(i106 (shape a))) :: []) [⟨false,addr (headAt a),8⟩,⟨false,addr (headAt a+16),8⟩,⟨false,addr (headAt a+8),8⟩] (((empty.add (state (headAt a+8) 8 (by omega) (by omega))).add (state (headAt a+16) 8 (by omega) (by omega))).add (state (headAt a) 8 (by omega) (by omega)))).extend ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hr := he.row hi
      have tail : Safe e a (prefixPath ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] (checkLog e a (i+1) n)) (12+28*a.count+14*n+4) := ((ih (i+1) (by omega)).extend ((e.base+addr 69,i69) :: (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: []) [] empty).raise (by simp only [List.length_cons,List.length_nil];omega)
      rw [checkLog]
      split
      · exact (bad.extend ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 32,i32) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 45,i45) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
      · split
        · exact ((tail.extend ((e.base+addr 51,i51) :: (e.base+addr 54,i54) :: []) [] empty).extend ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 32,i32) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 45,i45) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
        · split
          · exact (((bad.extend ((e.base+addr 56,i56) :: (e.base+addr 63,i63) :: []) [] empty).extend ((e.base+addr 51,i51) :: (e.base+addr 54,i54) :: []) [] empty).extend ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 32,i32) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 45,i45) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
          · exact (((tail.extend ((e.base+addr 56,i56) :: (e.base+addr 63,i63) :: []) [] empty).extend ((e.base+addr 51,i51) :: (e.base+addr 54,i54) :: []) [] empty).extend ((e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 32,i32) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 45,i45) :: []) [⟨false,addr (funds a i),8⟩,⟨false,addr (cell a i),8⟩] ((empty.add (state (cell a i) 8 (by unfold cell;omega) (by unfold cell;omega))).add (state (funds a i) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)
  unfold stepBound path
  exact ((check a.count 0 (by omega)).extend ((e.base+addr 0,(i0 (shape a))) :: (e.base+addr 7,i7) :: (e.base+addr 10,(i10 (shape a))) :: (e.base+addr 17,i17) :: (e.base+addr 20,(i20 (shape a))) :: []) [⟨false,addr (headAt a),8⟩,⟨false,addr (headAt a+16),8⟩,⟨false,addr (headAt a+8),8⟩] (((empty.add (state (headAt a+8) 8 (by omega) (by omega))).add (state (headAt a+16) 8 (by omega) (by omega))).add (state (headAt a) 8 (by omega) (by omega)))).raise (by simp only [List.length_cons,List.length_nil];omega)

theorem same {e₁ e₂ : Env} (hp : SamePublic e₁ e₂) (a : Args) : path e₁ a = path e₂ a := by
  have pay (n i : Nat) : payLog e₁ a i n = payLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payLog,success,returnData,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [payLog,payLog,ih]
      simp only [changePath,clampPath,hp.1]
  have check (n i : Nat) : checkLog e₁ a i n = checkLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [checkLog,pay,hp.1]
    | succ n ih =>
      rw [checkLog,checkLog,ih]
      simp only [stop,returnData,hp.1,hp.2.2.2.2.2.1]
  simp only [path,check,hp.1]
end PostFork
def itinerary (e : Env) (a : Args) :=
  if (shape a).late = true then PostFork.path e a else PreFork.path e a
def trace (e : Env) (_m : Memory) (a : Args) := (itinerary e a).log
def accesses (e : Env) (_m : Memory) (a : Args) := (itinerary e a).data

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  change Tracks e m a e.cpu (itinerary e a)
  unfold itinerary;split
  · next hg => exact PostFork.run e m a hg he ha
  · next hg => exact PreFork.run e m a (Bool.eq_false_iff.mpr hg) he ha

private theorem bounded (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e a) (stepBound m a) := by
  unfold itinerary;split
  · exact PostFork.bound e m a he
  · exact PreFork.bound e m a he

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


theorem short (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  refine ⟨(bounded e m a he).length,?_⟩
  unfold trace itinerary;split <;> exact List.cons_ne_nil _ _

private theorem statusOK {m : Memory} {a : Args} {v : Nat} {f : Memory} (h : Post m a v f) : v = 0 := h.1.1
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
    fun q hq _ _ => hs.2 q hq, fun bad => (bad (statusOK hs)).elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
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
    unfold itinerary;split
    · exact PostFork.same hp a
    · exact PreFork.same hp a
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

abbrev ControlTrace : Prop := Lantern.Reference.ProcessEffectiveBalanceUpdates.ControlTrace machine controlExecution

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

  let args : Args := ⟨.minimal,.capella,0x20000,0x30000,0x31000,0x32000,0x8000,8,0x4000,0x4000,0,
    fun _ => 0,fun _ => 0,fun _ => 0⟩
  let mem : Mem := ((((mkCodeMem base (imageBytes .minimalPre)).write 0x20001 128).write 0x31000 8).write 0x21129 64).write 0x21139 64
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.state)).set .rsi (addr args.config)).set .rdx
      (addr args.scratch)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimalPre).size, fetchAt (imageBytes .minimalPre) (instrAt .minimalPre) base, bytesLoaded (imageBytes .minimalPre) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi;change i < 0 at hi;omega)
      | (decide +kernel)
  have written {p : Val} (hw : Writable args p) : Within 0x32000 8 p := by
    rcases hw with h|⟨i,hi,_⟩
    · exact h
    · change i < 0 at hi;omega
  have hload : bytesLoaded (imageBytes .minimalPre) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimalPre).size)
        rw [bodySize,show lengthOf .minimalPre = 227 by decide]; bv_omega
      · change ¬(Within 0x20000 0x8000 p)
        unfold Within
        omega
      · intro w;have hw := written w; change Within 0x32000 8 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written hp
      change Within 0x32000 8 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimalPre).size)
      rw [bodySize,show lengthOf .minimalPre = 227 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_process_effective_balance_updates

namespace Lantern.X86_64.lantern_process_effective_balance_updates

abbrev machine := Lantern.Proofs.X86_64.lantern_process_effective_balance_updates.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_process_effective_balance_updates.stepBound

theorem equal : Lantern.Reference.ProcessEffectiveBalanceUpdates.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_process_effective_balance_updates.equal

theorem publicTrace : Lantern.Reference.ProcessEffectiveBalanceUpdates.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_process_effective_balance_updates.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessEffectiveBalanceUpdates.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_process_effective_balance_updates.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_process_effective_balance_updates.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_process_effective_balance_updates.controlTrace

end Lantern.X86_64.lantern_process_effective_balance_updates
