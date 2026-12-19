import LanternReference.GetIndexForNewBuilder
import LanternReference.ProcessInactivityUpdates
import LanternModels.X86_64.lantern_process_inactivity_updatesImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_process_inactivity_updates.bytes0
  | .minimal => lantern_process_inactivity_updates.bytes1

abbrev i0 (pr : Preset) : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := (if pr = .mainnet then 524592 else 4400)}),7⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .rax) (.reg .r11),3⟩
abbrev i10 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i13 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i16 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 3),4⟩
abbrev i20 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1048648),6⟩
abbrev i26 : Instr := ⟨.bin .cmp .q (.mem {base := some .rdx}) (.reg .rax),3⟩
abbrev i29 : Instr := ⟨.jcc .b 234,6⟩
abbrev i35 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i39 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr))),4⟩
abbrev i43 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩
abbrev i46 : Instr := ⟨.jcc .e 207,6⟩
abbrev i52 (pr : Preset) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2687424 else 7104)}),7⟩
abbrev i59 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
abbrev i61 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8),3⟩
abbrev i64 : Instr := ⟨.jcc .b 4,2⟩
abbrev i66 : Instr := ⟨.bin .xor .d (.reg .rsi) (.reg .rsi),2⟩
abbrev i68 : Instr := ⟨.jmp (.rel (20)),2⟩
abbrev i70 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 192),7⟩
abbrev i77 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 5),4⟩
abbrev i81 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8),3⟩
abbrev i84 : Instr := ⟨.jcc .b 4,2⟩
abbrev i86 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i90 (pr : Preset) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2687304 else 6984)}),7⟩
abbrev i97 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi),3⟩
abbrev i100 (pr : Preset) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2687464 else 7144)}),7⟩
abbrev i107 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi),3⟩
abbrev i110 (pr : Preset) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := (if pr = .mainnet then 524584 else 4392)}),7⟩
abbrev i117 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax),3⟩
abbrev i120 : Instr := ⟨.bin .test .q (.reg .r11) (.reg .r11),3⟩
abbrev i123 : Instr := ⟨.jcc .e 130,6⟩
abbrev i129 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 104}),4⟩
abbrev i133 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8),3⟩
abbrev i136 : Instr := ⟨.jcc .ae 44,2⟩
abbrev i138 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 112}),4⟩
abbrev i142 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8),3⟩
abbrev i145 : Instr := ⟨.jcc .b 35,2⟩
abbrev i147 : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .rdi, disp := 88}),4⟩
abbrev i151 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i154 : Instr := ⟨.jcc .ne 44,2⟩
abbrev i156 : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .r9}),4⟩
abbrev i160 : Instr := ⟨.bin .and .d (.reg .rax) (.imm 2),3⟩
abbrev i163 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i166 : Instr := ⟨.jcc .e 32,2⟩
abbrev i168 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r10}),3⟩
abbrev i171 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i174 : Instr := ⟨.jcc .e 39,2⟩
abbrev i176 : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 1),4⟩
abbrev i180 : Instr := ⟨.jmp (.rel (33)),2⟩
abbrev i182 : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .rdi, disp := 88}),4⟩
abbrev i186 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i189 : Instr := ⟨.jcc .e 44,2⟩
abbrev i191 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 120}),4⟩
abbrev i195 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rax),3⟩
abbrev i198 : Instr := ⟨.jcc .ae 35,2⟩
abbrev i200 : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi),3⟩
abbrev i203 : Instr := ⟨.jcc .e 70,2⟩
abbrev i205 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r10}),3⟩
abbrev i208 : Instr := ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i211 : Instr := ⟨.jcc .b 62,2⟩
abbrev i213 : Instr := ⟨.jmp (.rel (5)),2⟩
abbrev i215 : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi),3⟩
abbrev i218 : Instr := ⟨.jcc .e 55,2⟩
abbrev i220 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rdx),3⟩
abbrev i223 : Instr := ⟨.jcc .ae 4,2⟩
abbrev i225 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i227 : Instr := ⟨.jmp (.rel (3)),2⟩
abbrev i229 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rdx),3⟩
abbrev i232 : Instr := ⟨.mov .q (.mem {base := some .r10}) (.reg .rax),3⟩
abbrev i235 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 128),7⟩
abbrev i242 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1),4⟩
abbrev i246 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 8),4⟩
abbrev i250 : Instr := ⟨.bin .sub .q (.reg .r11) (.imm 1),4⟩
abbrev i254 : Instr := ⟨.jmp (.rel (-139)),5⟩
abbrev i259 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.imm 0),7⟩
abbrev i266 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i268 : Instr := ⟨.ret,1⟩
abbrev i269 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i274 : Instr := ⟨.ret,1⟩
abbrev i275 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.imm 4),7⟩
abbrev i282 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i284 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0 pr,[76, 139, 159, 48, (if pr = .mainnet then 1 else 17), (if pr = .mainnet then 8 else 0), 0]),
   (7,i7,[0x4c, 0x89, 0xd8]),
   (10,i10,[0x4c, 0x1, 0xd8]),
   (13,i13,[0x4c, 0x1, 0xd8]),
   (16,i16,[0x48, 0xc1, 0xe0, 0x3]),
   (20,i20,[0x48, 0x5, 0x48, 0x0, 0x10, 0x0]),
   (26,i26,[0x48, 0x39, 0x2]),
   (29,i29,[0xf, 0x82, 0xea, 0x0, 0x0, 0x0]),
   (35,i35,[0x4c, 0x8b, 0x47, 0x30]),
   (39,i39 pr,[73, 193, 232, (if pr = .mainnet then 5 else 3)]),
   (43,i43,[0x4d, 0x85, 0xc0]),
   (46,i46,[0xf, 0x84, 0xcf, 0x0, 0x0, 0x0]),
   (52,i52 pr,[72, 139, 135, 192, (if pr = .mainnet then 1 else 27), (if pr = .mainnet then 41 else 0), 0]),
   (59,i59,[0x31, 0xd2]),
   (61,i61,[0x4c, 0x39, 0xc0]),
   (64,i64,[0x72, 0x4]),
   (66,i66,[0x31, 0xf6]),
   (68,i68,[0xeb, 0x14]),
   (70,i70,[0x48, 0x81, 0xc6, 0xc0, 0x0, 0x0, 0x0]),
   (77,i77,[0x48, 0x83, 0xc0, 0x5]),
   (81,i81,[0x4c, 0x39, 0xc0]),
   (84,i84,[0x72, 0x4]),
   (86,i86,[0x48, 0x8b, 0x56, 0x8]),
   (90,i90 pr,[76, 139, 143, 72, (if pr = .mainnet then 1 else 27), (if pr = .mainnet then 41 else 0), 0]),
   (97,i97,[0x49, 0x1, 0xf9]),
   (100,i100 pr,[76, 139, 151, 232, (if pr = .mainnet then 1 else 27), (if pr = .mainnet then 41 else 0), 0]),
   (107,i107,[0x49, 0x1, 0xfa]),
   (110,i110 pr,[72, 139, 135, 40, (if pr = .mainnet then 1 else 17), (if pr = .mainnet then 8 else 0), 0]),
   (117,i117,[0x48, 0x1, 0xc7]),
   (120,i120,[0x4d, 0x85, 0xdb]),
   (123,i123,[0xf, 0x84, 0x82, 0x0, 0x0, 0x0]),
   (129,i129,[0x48, 0x8b, 0x47, 0x68]),
   (133,i133,[0x4c, 0x39, 0xc0]),
   (136,i136,[0x73, 0x2c]),
   (138,i138,[0x48, 0x8b, 0x47, 0x70]),
   (142,i142,[0x4c, 0x39, 0xc0]),
   (145,i145,[0x72, 0x23]),
   (147,i147,[0xf, 0xb6, 0x47, 0x58]),
   (151,i151,[0x48, 0x85, 0xc0]),
   (154,i154,[0x75, 0x2c]),
   (156,i156,[0x41, 0xf, 0xb6, 0x1]),
   (160,i160,[0x83, 0xe0, 0x2]),
   (163,i163,[0x48, 0x85, 0xc0]),
   (166,i166,[0x74, 0x20]),
   (168,i168,[0x49, 0x8b, 0x2]),
   (171,i171,[0x48, 0x85, 0xc0]),
   (174,i174,[0x74, 0x27]),
   (176,i176,[0x48, 0x83, 0xe8, 0x1]),
   (180,i180,[0xeb, 0x21]),
   (182,i182,[0xf, 0xb6, 0x47, 0x58]),
   (186,i186,[0x48, 0x85, 0xc0]),
   (189,i189,[0x74, 0x2c]),
   (191,i191,[0x48, 0x8b, 0x47, 0x78]),
   (195,i195,[0x49, 0x39, 0xc0]),
   (198,i198,[0x73, 0x23]),
   (200,i200,[0x48, 0x85, 0xf6]),
   (203,i203,[0x74, 0x46]),
   (205,i205,[0x49, 0x8b, 0x2]),
   (208,i208,[0x48, 0x3, 0x6]),
   (211,i211,[0x72, 0x3e]),
   (213,i213,[0xeb, 0x5]),
   (215,i215,[0x48, 0x85, 0xf6]),
   (218,i218,[0x74, 0x37]),
   (220,i220,[0x48, 0x39, 0xd0]),
   (223,i223,[0x73, 0x4]),
   (225,i225,[0x31, 0xc0]),
   (227,i227,[0xeb, 0x3]),
   (229,i229,[0x48, 0x29, 0xd0]),
   (232,i232,[0x49, 0x89, 0x2]),
   (235,i235,[0x48, 0x81, 0xc7, 0x80, 0x0, 0x0, 0x0]),
   (242,i242,[0x49, 0x83, 0xc1, 0x1]),
   (246,i246,[0x49, 0x83, 0xc2, 0x8]),
   (250,i250,[0x49, 0x83, 0xeb, 0x1]),
   (254,i254,[0xe9, 0x75, 0xff, 0xff, 0xff]),
   (259,i259,[0x48, 0xc7, 0x1, 0x0, 0x0, 0x0, 0x0]),
   (266,i266,[0x31, 0xc0]),
   (268,i268,[0xc3]),
   (269,i269,[0xb8, 0x1, 0x0, 0x0, 0x0]),
   (274,i274,[0xc3]),
   (275,i275,[0x48, 0xc7, 0x1, 0x4, 0x0, 0x0, 0x0]),
   (282,i282,[0x31, 0xc0]),
   (284,i284,[0xc3])]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 285 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.ProcessInactivityUpdates
