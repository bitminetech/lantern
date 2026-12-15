import LanternReference.PayloadVote
import LanternModels.X86_64.lantern_payload_voteImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_payload_vote

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

abbrev fromView (off : Word) : Operand := .mem {base := some .rdi, disp := off}
abbrev zero (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g), 2⟩
abbrev load (g : GPR) (off : Word) (len : Nat) : Instr := ⟨.mov .q (.reg g) (fromView off), len⟩
abbrev binReg (b : BinKind) (d s : GPR) : Instr := ⟨.bin b .q (.reg d) (.reg s), 3⟩
abbrev binImm (b : BinKind) (d : GPR) (x : Word) : Instr := ⟨.bin b .q (.reg d) (.imm x), 4⟩
abbrev branch (c : Cc) (delta : Word) : Instr := ⟨.jcc c delta, 2⟩
abbrev movCount : Instr := ⟨.mov .d (.reg .rcx) (.imm 64), 5⟩
abbrev moveBit : Instr := ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩
abbrev takeBit : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 63), 4⟩
abbrev publish : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
abbrev retInst : Instr := ⟨.ret, 1⟩
abbrev subtractGenesis : Instr := ⟨.bin .sub .q (.reg .rax) (fromView 8), 4⟩
abbrev testDuration : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩

abbrev clear (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g),3⟩
abbrev literal (g : GPR) (v : Word) (k : Nat) : Instr := ⟨.mov .d (.reg g) (.imm v),k⟩
abbrev fixed (op : ShiftKind) (g : GPR) (v : BitVec 8) (k : Nat) : Instr := ⟨.shift op .q (.reg g) (.imm8 v),k⟩
abbrev dynamicR : Instr := ⟨.shift .shr .q (.reg .r8) .cl,3⟩
abbrev dynamic : Instr := ⟨.shift .shl .q (.reg .r8) .cl,3⟩
abbrev copyReg (d s : GPR) : Instr := ⟨.mov .q (.reg d) (.reg s),3⟩
abbrev storeWord (r : GPR) (d : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsi, disp := addr d}) (.reg r),4⟩

def program (_ : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, load .rdx 64 4, [0x48, 0x8b, 0x57, 0x40]),
   (4, load .rcx 32 4, [0x48, 0x8b, 0x4f, 0x20]),
   (8, binReg .xor .rdx .rcx, [0x48, 0x31, 0xca]),
   (11, load .rcx 56 4, [0x48, 0x8b, 0x4f, 0x38]),
   (15, binReg .and .rdx .rcx, [0x48, 0x21, 0xca]),
   (18, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (21, fixed .shr .rcx 1 3, [0x48, 0xd1, 0xe9]),
   (24, load .r10 0 3, [0x4c, 0x8b, 0x17]),
   (27, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (30, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (33, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (36, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (39, fixed .shr .rcx 2 4, [0x48, 0xc1, 0xe9, 0x02]),
   (43, load .r10 8 4, [0x4c, 0x8b, 0x57, 0x08]),
   (47, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (50, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (53, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (56, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (59, fixed .shr .rcx 4 4, [0x48, 0xc1, 0xe9, 0x04]),
   (63, load .r10 16 4, [0x4c, 0x8b, 0x57, 0x10]),
   (67, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (70, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (73, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (76, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (79, fixed .shr .rcx 8 4, [0x48, 0xc1, 0xe9, 0x08]),
   (83, load .r10 24 4, [0x4c, 0x8b, 0x57, 0x18]),
   (87, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (90, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (93, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (96, copyReg .rax .rdx, [0x48, 0x89, 0xd0]),
   (99, load .rdx 80 4, [0x48, 0x8b, 0x57, 0x50]),
   (103, load .rcx 32 4, [0x48, 0x8b, 0x4f, 0x20]),
   (107, binReg .xor .rdx .rcx, [0x48, 0x31, 0xca]),
   (110, load .rcx 72 4, [0x48, 0x8b, 0x4f, 0x48]),
   (114, binReg .and .rdx .rcx, [0x48, 0x21, 0xca]),
   (117, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (120, fixed .shr .rcx 1 3, [0x48, 0xd1, 0xe9]),
   (123, load .r10 0 3, [0x4c, 0x8b, 0x17]),
   (126, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (129, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (132, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (135, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (138, fixed .shr .rcx 2 4, [0x48, 0xc1, 0xe9, 0x02]),
   (142, load .r10 8 4, [0x4c, 0x8b, 0x57, 0x08]),
   (146, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (149, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (152, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (155, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (158, fixed .shr .rcx 4 4, [0x48, 0xc1, 0xe9, 0x04]),
   (162, load .r10 16 4, [0x4c, 0x8b, 0x57, 0x10]),
   (166, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (169, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (172, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (175, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (178, fixed .shr .rcx 8 4, [0x48, 0xc1, 0xe9, 0x08]),
   (182, load .r10 24 4, [0x4c, 0x8b, 0x57, 0x18]),
   (186, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (189, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (192, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (195, binReg .add .rax .rdx, [0x48, 0x01, 0xd0]),
   (198, load .rdx 96 4, [0x48, 0x8b, 0x57, 0x60]),
   (202, load .rcx 32 4, [0x48, 0x8b, 0x4f, 0x20]),
   (206, binReg .xor .rdx .rcx, [0x48, 0x31, 0xca]),
   (209, load .rcx 88 4, [0x48, 0x8b, 0x4f, 0x58]),
   (213, binReg .and .rdx .rcx, [0x48, 0x21, 0xca]),
   (216, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (219, fixed .shr .rcx 1 3, [0x48, 0xd1, 0xe9]),
   (222, load .r10 0 3, [0x4c, 0x8b, 0x17]),
   (225, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (228, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (231, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (234, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (237, fixed .shr .rcx 2 4, [0x48, 0xc1, 0xe9, 0x02]),
   (241, load .r10 8 4, [0x4c, 0x8b, 0x57, 0x08]),
   (245, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (248, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (251, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (254, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (257, fixed .shr .rcx 4 4, [0x48, 0xc1, 0xe9, 0x04]),
   (261, load .r10 16 4, [0x4c, 0x8b, 0x57, 0x10]),
   (265, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (268, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (271, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (274, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (277, fixed .shr .rcx 8 4, [0x48, 0xc1, 0xe9, 0x08]),
   (281, load .r10 24 4, [0x4c, 0x8b, 0x57, 0x18]),
   (285, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (288, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (291, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (294, binReg .add .rax .rdx, [0x48, 0x01, 0xd0]),
   (297, load .rdx 112 4, [0x48, 0x8b, 0x57, 0x70]),
   (301, load .rcx 32 4, [0x48, 0x8b, 0x4f, 0x20]),
   (305, binReg .xor .rdx .rcx, [0x48, 0x31, 0xca]),
   (308, load .rcx 104 4, [0x48, 0x8b, 0x4f, 0x68]),
   (312, binReg .and .rdx .rcx, [0x48, 0x21, 0xca]),
   (315, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (318, fixed .shr .rcx 1 3, [0x48, 0xd1, 0xe9]),
   (321, load .r10 0 3, [0x4c, 0x8b, 0x17]),
   (324, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (327, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (330, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (333, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (336, fixed .shr .rcx 2 4, [0x48, 0xc1, 0xe9, 0x02]),
   (340, load .r10 8 4, [0x4c, 0x8b, 0x57, 0x08]),
   (344, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (347, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (350, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (353, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (356, fixed .shr .rcx 4 4, [0x48, 0xc1, 0xe9, 0x04]),
   (360, load .r10 16 4, [0x4c, 0x8b, 0x57, 0x10]),
   (364, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (367, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (370, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (373, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (376, fixed .shr .rcx 8 4, [0x48, 0xc1, 0xe9, 0x08]),
   (380, load .r10 24 4, [0x4c, 0x8b, 0x57, 0x18]),
   (384, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (387, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (390, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (393, binReg .add .rax .rdx, [0x48, 0x01, 0xd0]),
   (396, load .rdx 128 7, [0x48, 0x8b, 0x97, 0x80, 0x00, 0x00, 0x00]),
   (403, load .rcx 32 4, [0x48, 0x8b, 0x4f, 0x20]),
   (407, binReg .xor .rdx .rcx, [0x48, 0x31, 0xca]),
   (410, load .rcx 120 4, [0x48, 0x8b, 0x4f, 0x78]),
   (414, binReg .and .rdx .rcx, [0x48, 0x21, 0xca]),
   (417, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (420, fixed .shr .rcx 1 3, [0x48, 0xd1, 0xe9]),
   (423, load .r10 0 3, [0x4c, 0x8b, 0x17]),
   (426, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (429, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (432, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (435, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (438, fixed .shr .rcx 2 4, [0x48, 0xc1, 0xe9, 0x02]),
   (442, load .r10 8 4, [0x4c, 0x8b, 0x57, 0x08]),
   (446, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (449, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (452, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (455, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (458, fixed .shr .rcx 4 4, [0x48, 0xc1, 0xe9, 0x04]),
   (462, load .r10 16 4, [0x4c, 0x8b, 0x57, 0x10]),
   (466, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (469, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (472, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (475, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (478, fixed .shr .rcx 8 4, [0x48, 0xc1, 0xe9, 0x08]),
   (482, load .r10 24 4, [0x4c, 0x8b, 0x57, 0x18]),
   (486, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (489, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (492, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (495, binReg .add .rax .rdx, [0x48, 0x01, 0xd0]),
   (498, load .rdx 144 7, [0x48, 0x8b, 0x97, 0x90, 0x00, 0x00, 0x00]),
   (505, load .rcx 32 4, [0x48, 0x8b, 0x4f, 0x20]),
   (509, binReg .xor .rdx .rcx, [0x48, 0x31, 0xca]),
   (512, load .rcx 136 7, [0x48, 0x8b, 0x8f, 0x88, 0x00, 0x00, 0x00]),
   (519, binReg .and .rdx .rcx, [0x48, 0x21, 0xca]),
   (522, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (525, fixed .shr .rcx 1 3, [0x48, 0xd1, 0xe9]),
   (528, load .r10 0 3, [0x4c, 0x8b, 0x17]),
   (531, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (534, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (537, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (540, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (543, fixed .shr .rcx 2 4, [0x48, 0xc1, 0xe9, 0x02]),
   (547, load .r10 8 4, [0x4c, 0x8b, 0x57, 0x08]),
   (551, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (554, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (557, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (560, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (563, fixed .shr .rcx 4 4, [0x48, 0xc1, 0xe9, 0x04]),
   (567, load .r10 16 4, [0x4c, 0x8b, 0x57, 0x10]),
   (571, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (574, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (577, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (580, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (583, fixed .shr .rcx 8 4, [0x48, 0xc1, 0xe9, 0x08]),
   (587, load .r10 24 4, [0x4c, 0x8b, 0x57, 0x18]),
   (591, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (594, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (597, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (600, binReg .add .rax .rdx, [0x48, 0x01, 0xd0]),
   (603, load .rdx 160 7, [0x48, 0x8b, 0x97, 0xa0, 0x00, 0x00, 0x00]),
   (610, load .rcx 32 4, [0x48, 0x8b, 0x4f, 0x20]),
   (614, binReg .xor .rdx .rcx, [0x48, 0x31, 0xca]),
   (617, load .rcx 152 7, [0x48, 0x8b, 0x8f, 0x98, 0x00, 0x00, 0x00]),
   (624, binReg .and .rdx .rcx, [0x48, 0x21, 0xca]),
   (627, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (630, fixed .shr .rcx 1 3, [0x48, 0xd1, 0xe9]),
   (633, load .r10 0 3, [0x4c, 0x8b, 0x17]),
   (636, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (639, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (642, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (645, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (648, fixed .shr .rcx 2 4, [0x48, 0xc1, 0xe9, 0x02]),
   (652, load .r10 8 4, [0x4c, 0x8b, 0x57, 0x08]),
   (656, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (659, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (662, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (665, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (668, fixed .shr .rcx 4 4, [0x48, 0xc1, 0xe9, 0x04]),
   (672, load .r10 16 4, [0x4c, 0x8b, 0x57, 0x10]),
   (676, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (679, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (682, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (685, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (688, fixed .shr .rcx 8 4, [0x48, 0xc1, 0xe9, 0x08]),
   (692, load .r10 24 4, [0x4c, 0x8b, 0x57, 0x18]),
   (696, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (699, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (702, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (705, binReg .add .rax .rdx, [0x48, 0x01, 0xd0]),
   (708, load .rdx 176 7, [0x48, 0x8b, 0x97, 0xb0, 0x00, 0x00, 0x00]),
   (715, load .rcx 32 4, [0x48, 0x8b, 0x4f, 0x20]),
   (719, binReg .xor .rdx .rcx, [0x48, 0x31, 0xca]),
   (722, load .rcx 168 7, [0x48, 0x8b, 0x8f, 0xa8, 0x00, 0x00, 0x00]),
   (729, binReg .and .rdx .rcx, [0x48, 0x21, 0xca]),
   (732, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (735, fixed .shr .rcx 1 3, [0x48, 0xd1, 0xe9]),
   (738, load .r10 0 3, [0x4c, 0x8b, 0x17]),
   (741, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (744, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (747, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (750, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (753, fixed .shr .rcx 2 4, [0x48, 0xc1, 0xe9, 0x02]),
   (757, load .r10 8 4, [0x4c, 0x8b, 0x57, 0x08]),
   (761, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (764, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (767, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (770, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (773, fixed .shr .rcx 4 4, [0x48, 0xc1, 0xe9, 0x04]),
   (777, load .r10 16 4, [0x4c, 0x8b, 0x57, 0x10]),
   (781, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (784, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (787, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (790, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (793, fixed .shr .rcx 8 4, [0x48, 0xc1, 0xe9, 0x08]),
   (797, load .r10 24 4, [0x4c, 0x8b, 0x57, 0x18]),
   (801, binReg .and .rcx .r10, [0x4c, 0x21, 0xd1]),
   (804, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (807, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (810, binReg .add .rax .rdx, [0x48, 0x01, 0xd0]),
   (813, copyReg .rdx .rax, [0x48, 0x89, 0xc2]),
   (816, fixed .shr .rdx 32 4, [0x48, 0xc1, 0xea, 0x20]),
   (820, binReg .add .rax .rdx, [0x48, 0x01, 0xd0]),
   (823, copyReg .rdx .rax, [0x48, 0x89, 0xc2]),
   (826, fixed .shr .rdx 16 4, [0x48, 0xc1, 0xea, 0x10]),
   (830, binReg .add .rax .rdx, [0x48, 0x01, 0xd0]),
   (833, fixed .shl .rax 48 4, [0x48, 0xc1, 0xe0, 0x30]),
   (837, fixed .shr .rax 48 4, [0x48, 0xc1, 0xe8, 0x30]),
   (841, load .rdx 48 4, [0x48, 0x8b, 0x57, 0x30]),
   (845, binReg .sub .rdx .rax, [0x48, 0x29, 0xc2]),
   (848, fixed .shr .rdx 63 4, [0x48, 0xc1, 0xea, 0x3f]),
   (852, load .rcx 32 4, [0x48, 0x8b, 0x4f, 0x20]),
   (856, fixed .shr .rcx 63 4, [0x48, 0xc1, 0xe9, 0x3f]),
   (860, binReg .xor .rdx .rcx, [0x48, 0x31, 0xca]),
   (863, load .r10 40 4, [0x4c, 0x8b, 0x57, 0x28]),
   (867, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (870, binReg .xor .rdx .rcx, [0x48, 0x31, 0xca]),
   (873, copyReg .rax .rdx, [0x48, 0x89, 0xd0]),
   (876, publish, [0x48, 0x89, 0x06]),
   (879, zero .rax, [0x31, 0xc0]),
   (881, retInst, [0xc3])]

def bytes : Preset → ByteArray
  | .mainnet => lantern_payload_vote.bytes0
  | .minimal => lantern_payload_vote.bytes0

theorem size (p : Preset) : (bytes p).size = 882 := by cases p <;> decide
theorem encodingMatches (p : Preset) :
    (program p).flatMap (fun row => row.2.2) = (bytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  (((program p).find? fun row => row.1 == off).map fun row => row.2.1)

structure Match (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  text : e.textSize = (bytes p).size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded (bytes p) e.base
  fetch : e.fetch = fetchAt (bytes p) (instrAt p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 261

abbrev get (s : Cpu) (g : GPR) : Word := s.regs.get g
abbrev put (s : Cpu) (r : GPR) (v : Word) : Cpu := {s with regs := s.regs.set r v}
abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}

def xorZero (s : Cpu) (r : GPR) : Cpu :=
  next {put s r 0 with
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 2

theorem zeroStep (s : Cpu) (g : GPR) (h : Live s) : step (zero g) s = xorZero s g := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, xorZero, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

def xorClear (s : Cpu) (r : GPR) : Cpu :=
  next {put s r 0 with
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3

theorem clearStep (s : Cpu) (g : GPR) (h : Live s) : step (clear g) s = xorClear s g := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, xorClear, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

theorem loadStep (s : Cpu) (d : GPR) (off : Word) (k : Nat) (h : Live s) :
    step (load d off k) s = next (put s d (s.mem.readSize .q (get s .rdi + off))) k := by
  rw [step_mov_reg_mem .q d _ h rfl]
  simp [fromView, Ea.addr, Ea.offset, Value.writeView]

def subResult (s : Cpu) (d : GPR) (x : Word) (k : Nat) : Cpu :=
  next {put s d (get s d - x) with flags := Flags.sub .q (get s d) x s.flags} k

def addResult (s : Cpu) (d : GPR) (x : Word) (k : Nat) : Cpu :=
  next {put s d (get s d + x) with flags := Flags.add .q (get s d) x s.flags} k

theorem subStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (binReg .sub d r) s = subResult s d (get s r) 3 := by
  rw [step_sub_reg_reg _ _ _ h, getReg_q, getReg_q]
  simp [subResult, Flags.subResult, Value.writeView]

theorem addStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (binReg .add d r) s = addResult s d (get s r) 3 := by
  rw [step_add_reg_reg _ _ _ h, getReg_q, getReg_q]
  simp [addResult, Flags.addResult, Value.writeView]

theorem returnStep (s : Cpu) (h : Live s) (ret : Word)
    (hr : s.mem.readSize .q (get s .rsp) = ret) (hc : canonical ret = true) :
    step retInst s = {put s .rsp (get s .rsp + 8) with rip := ret} := by
  rw [step_ret_taken h (by simpa [Cpu.readMem, hr] using hc)]
  simp [Cpu.readMem, hr, Cpu.setReg, Value.writeView]

end Lantern.Proofs.X86_64.lantern_payload_vote
