import LanternReference.GetUnslashedParticipatingIndices
import LanternModels.X86_64.lantern_get_unslashed_participating_indicesImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_get_unslashed_participating_indices.bytes0
  | .minimal => lantern_get_unslashed_participating_indices.bytes1

abbrev i0 (pr : Preset) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := (if pr = .mainnet then 524592 else 4400)}),7⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .rax) (.reg .r9),3⟩
abbrev i10 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 3),4⟩
abbrev i14 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 24),4⟩
abbrev i18 : Instr := ⟨.bin .cmp .q (.mem {base := some .r8}) (.reg .rax),3⟩
abbrev i21 : Instr := ⟨.jcc .b 186,6⟩
abbrev i27 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1048576),6⟩
abbrev i33 : Instr := ⟨.bin .cmp .q (.mem {base := some .rcx}) (.reg .rax),3⟩
abbrev i36 : Instr := ⟨.jcc .b 171,6⟩
abbrev i42 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}),3⟩
abbrev i45 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i48 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i52 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr))),4⟩
abbrev i56 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i59 : Instr := ⟨.jcc .e 31,2⟩
abbrev i61 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i64 : Instr := ⟨.jcc .e 149,6⟩
abbrev i70 : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 1),4⟩
abbrev i74 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i77 : Instr := ⟨.jcc .ne 136,6⟩
abbrev i83 (pr : Preset) : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2687304 else 6984)}),7⟩
abbrev i90 : Instr := ⟨.jmp (.rel (7)),2⟩
abbrev i92 (pr : Preset) : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2687320 else 7000)}),7⟩
abbrev i99 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i102 (pr : Preset) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := (if pr = .mainnet then 524584 else 4392)}),7⟩
abbrev i109 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax),3⟩
abbrev i112 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.imm 24),8⟩
abbrev i120 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10),3⟩
abbrev i123 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11),3⟩
abbrev i126 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .r9),3⟩
abbrev i129 : Instr := ⟨.jcc .ae 75,2⟩
abbrev i131 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 104}),4⟩
abbrev i135 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i138 : Instr := ⟨.jcc .b 49,2⟩
abbrev i140 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 112}),4⟩
abbrev i144 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i147 : Instr := ⟨.jcc .ae 40,2⟩
abbrev i149 : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .rdi, disp := 88}),4⟩
abbrev i153 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i156 : Instr := ⟨.jcc .ne 31,2⟩
abbrev i158 : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .rsi}),3⟩
abbrev i161 : Instr := ⟨.shift .shr .d (.reg .rax false) .cl,2⟩
abbrev i163 : Instr := ⟨.bin .and .d (.reg .rax) (.imm 1),3⟩
abbrev i166 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i169 : Instr := ⟨.jcc .e 18,2⟩
abbrev i171 : Instr := ⟨.mov .q (.reg .rax) (.reg .r11),3⟩
abbrev i174 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 3),4⟩
abbrev i178 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r8),3⟩
abbrev i181 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.reg .r10),4⟩
abbrev i185 : Instr := ⟨.bin .add .q (.reg .r11) (.imm 1),4⟩
abbrev i189 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 128),7⟩
abbrev i196 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 1),4⟩
abbrev i200 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 1),4⟩
abbrev i204 : Instr := ⟨.jmp (.rel (-80)),2⟩
abbrev i206 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := 16}) (.reg .r11),4⟩
abbrev i210 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i212 : Instr := ⟨.ret,1⟩
abbrev i213 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i218 : Instr := ⟨.ret,1⟩
abbrev i219 : Instr := ⟨.mov .d (.reg .rax) (.imm 3),5⟩
abbrev i224 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0 pr,[76, 139, 143, 48, (if pr = .mainnet then 1 else 17), (if pr = .mainnet then 8 else 0), 0]),
   (7,i7,[0x4c, 0x89, 0xc8]),
   (10,i10,[0x48, 0xc1, 0xe0, 0x3]),
   (14,i14,[0x48, 0x83, 0xc0, 0x18]),
   (18,i18,[0x49, 0x39, 0x0]),
   (21,i21,[0xf, 0x82, 0xba, 0x0, 0x0, 0x0]),
   (27,i27,[0x48, 0x5, 0x0, 0x0, 0x10, 0x0]),
   (33,i33,[0x48, 0x39, 0x1]),
   (36,i36,[0xf, 0x82, 0xab, 0x0, 0x0, 0x0]),
   (42,i42,[0x48, 0x8b, 0xe]),
   (45,i45,[0x48, 0x8b, 0x12]),
   (48,i48,[0x48, 0x8b, 0x47, 0x30]),
   (52,i52 pr,[72, 193, 232, (if pr = .mainnet then 5 else 3)]),
   (56,i56,[0x48, 0x39, 0xc2]),
   (59,i59,[0x74, 0x1f]),
   (61,i61,[0x48, 0x85, 0xc0]),
   (64,i64,[0xf, 0x84, 0x95, 0x0, 0x0, 0x0]),
   (70,i70,[0x48, 0x83, 0xe8, 0x1]),
   (74,i74,[0x48, 0x39, 0xc2]),
   (77,i77,[0xf, 0x85, 0x88, 0x0, 0x0, 0x0]),
   (83,i83 pr,[72, 139, 183, 72, (if pr = .mainnet then 1 else 27), (if pr = .mainnet then 41 else 0), 0]),
   (90,i90,[0xeb, 0x7]),
   (92,i92 pr,[72, 139, 183, 88, (if pr = .mainnet then 1 else 27), (if pr = .mainnet then 41 else 0), 0]),
   (99,i99,[0x48, 0x1, 0xfe]),
   (102,i102 pr,[72, 139, 135, 40, (if pr = .mainnet then 1 else 17), (if pr = .mainnet then 8 else 0), 0]),
   (109,i109,[0x48, 0x1, 0xc7]),
   (112,i112,[0x49, 0xc7, 0x40, 0x8, 0x18, 0x0, 0x0, 0x0]),
   (120,i120,[0x45, 0x31, 0xd2]),
   (123,i123,[0x45, 0x31, 0xdb]),
   (126,i126,[0x4d, 0x39, 0xca]),
   (129,i129,[0x73, 0x4b]),
   (131,i131,[0x48, 0x8b, 0x47, 0x68]),
   (135,i135,[0x48, 0x39, 0xc2]),
   (138,i138,[0x72, 0x31]),
   (140,i140,[0x48, 0x8b, 0x47, 0x70]),
   (144,i144,[0x48, 0x39, 0xc2]),
   (147,i147,[0x73, 0x28]),
   (149,i149,[0xf, 0xb6, 0x47, 0x58]),
   (153,i153,[0x48, 0x85, 0xc0]),
   (156,i156,[0x75, 0x1f]),
   (158,i158,[0xf, 0xb6, 0x6]),
   (161,i161,[0xd3, 0xe8]),
   (163,i163,[0x83, 0xe0, 0x1]),
   (166,i166,[0x48, 0x85, 0xc0]),
   (169,i169,[0x74, 0x12]),
   (171,i171,[0x4c, 0x89, 0xd8]),
   (174,i174,[0x48, 0xc1, 0xe0, 0x3]),
   (178,i178,[0x4c, 0x1, 0xc0]),
   (181,i181,[0x4c, 0x89, 0x50, 0x18]),
   (185,i185,[0x49, 0x83, 0xc3, 0x1]),
   (189,i189,[0x48, 0x81, 0xc7, 0x80, 0x0, 0x0, 0x0]),
   (196,i196,[0x48, 0x83, 0xc6, 0x1]),
   (200,i200,[0x49, 0x83, 0xc2, 0x1]),
   (204,i204,[0xeb, 0xb0]),
   (206,i206,[0x4d, 0x89, 0x58, 0x10]),
   (210,i210,[0x31, 0xc0]),
   (212,i212,[0xc3]),
   (213,i213,[0xb8, 0x1, 0x0, 0x0, 0x0]),
   (218,i218,[0xc3]),
   (219,i219,[0xb8, 0x3, 0x0, 0x0, 0x0]),
   (224,i224,[0xc3])]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 225 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices
