import LanternReference.GetIndexForNewBuilder
import LanternReference.ProcessBuilderPendingPayments
import LanternModels.X86_64.lantern_process_builder_pending_paymentsImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_process_builder_pending_payments.bytes0
  | .minimal => lantern_process_builder_pending_payments.bytes1

abbrev i0 (pr : Preset) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2742032 else 11544)}),7⟩
abbrev i7 (pr : Preset) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2742040 else 11552)}),7⟩
abbrev i14 (pr : Preset) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2742048 else 11560)}),7⟩
abbrev i21 : Instr := ⟨.mov .q (.reg .rax) (.reg .r10),3⟩
abbrev i24 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩
abbrev i28 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rax),3⟩
abbrev i31 : Instr := ⟨.mov .q (.reg .rax) (.reg .r10),3⟩
abbrev i34 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 3),4⟩
abbrev i38 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rax),3⟩
abbrev i41 : Instr := ⟨.bin .sub .q (.reg .r8) (.reg .r9),3⟩
abbrev i44 (pr : Preset) : Instr := ⟨.mov .d (.reg .rax) (.imm (if pr = .mainnet then 1280 else 320)),5⟩
abbrev i49 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rax),3⟩
abbrev i52 : Instr := ⟨.jcc .b (294),6⟩
abbrev i58 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi),3⟩
abbrev i61 (pr : Preset) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := (if pr = .mainnet then 524592 else 4400)}),7⟩
abbrev i68 : Instr := ⟨.mov .q (.reg .rax) (.reg .r8),3⟩
abbrev i71 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 3),4⟩
abbrev i75 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 32),4⟩
abbrev i79 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}),3⟩
abbrev i82 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .rax),3⟩
abbrev i85 : Instr := ⟨.jcc .b (261),6⟩
abbrev i91 (pr : Preset) : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := (if pr = .mainnet then 524584 else 4392)}),7⟩
abbrev i98 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i101 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i105 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr))),4⟩
abbrev i109 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11),3⟩
abbrev i112 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩
abbrev i115 : Instr := ⟨.jcc .e (44),2⟩
abbrev i117 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 104}),4⟩
abbrev i121 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i124 : Instr := ⟨.jcc .b (22),2⟩
abbrev i126 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 112}),4⟩
abbrev i130 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i133 : Instr := ⟨.jcc .ae (13),2⟩
abbrev i135 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 80}),4⟩
abbrev i139 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rax),3⟩
abbrev i142 : Instr := ⟨.jcc .b (193),6⟩
abbrev i148 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 128),7⟩
abbrev i155 : Instr := ⟨.bin .sub .q (.reg .r8) (.imm 1),4⟩
abbrev i159 : Instr := ⟨.jmp (.rel (-49)),2⟩
abbrev i161 : Instr := ⟨.mov .d (.reg .rax) (.imm 1000000000),5⟩
abbrev i166 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .rax),3⟩
abbrev i169 : Instr := ⟨.jcc .ae (3),2⟩
abbrev i171 : Instr := ⟨.mov .q (.reg .r11) (.reg .rax),3⟩
abbrev i174 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .r11) (.imm8 (BitVec.ofNat 8 (GetIndexForNewBuilder.log2SlotsPerEpoch pr))),4⟩
abbrev i178 : Instr := ⟨.mov .q (.reg .rax) (.reg .r11),3⟩
abbrev i181 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 1),3⟩
abbrev i184 : Instr := ⟨.shift .shl .q (.reg .r11) (.imm8 2),4⟩
abbrev i188 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i191 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
abbrev i193 : Instr := ⟨.mov .d (.reg .r8) (.imm 10),6⟩
abbrev i199 : Instr := ⟨.muldiv .div .q (.reg .r8),3⟩
abbrev i202 : Instr := ⟨.mov .q (.reg .r8) (.reg .rax),3⟩
abbrev i205 (pr : Preset) : Instr := ⟨.mov .d (.reg .rsi) (.imm (if pr = .mainnet then 2738448 else 10648)),5⟩
abbrev i210 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i213 (pr : Preset) : Instr := ⟨.mov .d (.reg .rdx) (.imm (if pr = .mainnet then 32 else 8)),5⟩
abbrev i218 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i221 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8),3⟩
abbrev i224 : Instr := ⟨.jcc .b (47),2⟩
abbrev i226 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i230 : Instr := ⟨.mov .q (.mem {base := some .r9}) (.reg .rax),3⟩
abbrev i233 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}),4⟩
abbrev i237 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.reg .rax),4⟩
abbrev i241 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}),4⟩
abbrev i245 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .rax),4⟩
abbrev i249 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 32}),4⟩
abbrev i253 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 24}) (.reg .rax),4⟩
abbrev i257 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 40}),4⟩
abbrev i261 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 32}) (.reg .rax),4⟩
abbrev i265 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 40),4⟩
abbrev i269 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 1),4⟩
abbrev i273 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 56),4⟩
abbrev i277 : Instr := ⟨.bin .sub .q (.reg .rdx) (.imm 1),4⟩
abbrev i281 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
abbrev i284 : Instr := ⟨.jcc .ne (-68),2⟩
abbrev i286 (pr : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := (if pr = .mainnet then 2742040 else 11552)}) (.reg .r10),7⟩
abbrev i293 (pr : Preset) : Instr := ⟨.mov .d (.reg .rax) (.imm (if pr = .mainnet then 2738448 else 10648)),5⟩
abbrev i298 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax),3⟩
abbrev i301 (pr : Preset) : Instr := ⟨.mov .d (.reg .rdx) (.imm (if pr = .mainnet then 224 else 56)),5⟩
abbrev i306 : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8),3⟩
abbrev i309 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i312 : Instr := ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax),3⟩
abbrev i315 : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .r8),3⟩
abbrev i318 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 8),4⟩
abbrev i322 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 8),4⟩
abbrev i326 : Instr := ⟨.bin .sub .q (.reg .rdx) (.imm 1),4⟩
abbrev i330 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
abbrev i333 : Instr := ⟨.jcc .ne (-26),2⟩
abbrev i335 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.reg .r8),3⟩
abbrev i338 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i340 : Instr := ⟨.ret,1⟩
abbrev i341 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩
abbrev i346 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax),3⟩
abbrev i349 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i351 : Instr := ⟨.ret,1⟩
abbrev i352 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i357 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0 pr,([76, 139, 143, (if pr = .mainnet then 16 else 24), (if pr = .mainnet then 215 else 45), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (7,i7 pr,([76, 139, 151, (if pr = .mainnet then 24 else 32), (if pr = .mainnet then 215 else 45), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (14,i14 pr,([76, 139, 135, (if pr = .mainnet then 32 else 40), (if pr = .mainnet then 215 else 45), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (21,i21,([0x4c, 0x89, 0xd0] : List UInt8)),
   (24,i24,([0x48, 0xc1, 0xe0, 0x5] : List UInt8)),
   (28,i28,([0x49, 0x1, 0xc1] : List UInt8)),
   (31,i31,([0x4c, 0x89, 0xd0] : List UInt8)),
   (34,i34,([0x48, 0xc1, 0xe0, 0x3] : List UInt8)),
   (38,i38,([0x49, 0x1, 0xc1] : List UInt8)),
   (41,i41,([0x4d, 0x29, 0xc8] : List UInt8)),
   (44,i44 pr,([184, (if pr = .mainnet then 0 else 64), (if pr = .mainnet then 5 else 1), 0, 0] : List UInt8)),
   (49,i49,([0x49, 0x39, 0xc0] : List UInt8)),
   (52,i52,([0xf, 0x82, 0x26, 0x1, 0x0, 0x0] : List UInt8)),
   (58,i58,([0x49, 0x1, 0xf9] : List UInt8)),
   (61,i61 pr,([76, 139, 135, 48, (if pr = .mainnet then 1 else 17), (if pr = .mainnet then 8 else 0), 0] : List UInt8)),
   (68,i68,([0x4c, 0x89, 0xc0] : List UInt8)),
   (71,i71,([0x48, 0xc1, 0xe0, 0x3] : List UInt8)),
   (75,i75,([0x48, 0x83, 0xc0, 0x20] : List UInt8)),
   (79,i79,([0x4c, 0x8b, 0x1a] : List UInt8)),
   (82,i82,([0x49, 0x39, 0xc3] : List UInt8)),
   (85,i85,([0xf, 0x82, 0x5, 0x1, 0x0, 0x0] : List UInt8)),
   (91,i91 pr,([72, 139, 183, 40, (if pr = .mainnet then 1 else 17), (if pr = .mainnet then 8 else 0), 0] : List UInt8)),
   (98,i98,([0x48, 0x1, 0xfe] : List UInt8)),
   (101,i101,([0x48, 0x8b, 0x57, 0x30] : List UInt8)),
   (105,i105 pr,([72, 193, 234, (if pr = .mainnet then 5 else 3)] : List UInt8)),
   (109,i109,([0x45, 0x31, 0xdb] : List UInt8)),
   (112,i112,([0x4d, 0x85, 0xc0] : List UInt8)),
   (115,i115,([0x74, 0x2c] : List UInt8)),
   (117,i117,([0x48, 0x8b, 0x46, 0x68] : List UInt8)),
   (121,i121,([0x48, 0x39, 0xc2] : List UInt8)),
   (124,i124,([0x72, 0x16] : List UInt8)),
   (126,i126,([0x48, 0x8b, 0x46, 0x70] : List UInt8)),
   (130,i130,([0x48, 0x39, 0xc2] : List UInt8)),
   (133,i133,([0x73, 0xd] : List UInt8)),
   (135,i135,([0x48, 0x8b, 0x46, 0x50] : List UInt8)),
   (139,i139,([0x49, 0x1, 0xc3] : List UInt8)),
   (142,i142,([0xf, 0x82, 0xc1, 0x0, 0x0, 0x0] : List UInt8)),
   (148,i148,([0x48, 0x81, 0xc6, 0x80, 0x0, 0x0, 0x0] : List UInt8)),
   (155,i155,([0x49, 0x83, 0xe8, 0x1] : List UInt8)),
   (159,i159,([0xeb, 0xcf] : List UInt8)),
   (161,i161,([0xb8, 0x0, 0xca, 0x9a, 0x3b] : List UInt8)),
   (166,i166,([0x49, 0x39, 0xc3] : List UInt8)),
   (169,i169,([0x73, 0x3] : List UInt8)),
   (171,i171,([0x49, 0x89, 0xc3] : List UInt8)),
   (174,i174 pr,([73, 193, 235, (if pr = .mainnet then 5 else 3)] : List UInt8)),
   (178,i178,([0x4c, 0x89, 0xd8] : List UInt8)),
   (181,i181,([0x48, 0xd1, 0xe0] : List UInt8)),
   (184,i184,([0x49, 0xc1, 0xe3, 0x2] : List UInt8)),
   (188,i188,([0x4c, 0x1, 0xd8] : List UInt8)),
   (191,i191,([0x31, 0xd2] : List UInt8)),
   (193,i193,([0x41, 0xb8, 0xa, 0x0, 0x0, 0x0] : List UInt8)),
   (199,i199,([0x49, 0xf7, 0xf0] : List UInt8)),
   (202,i202,([0x49, 0x89, 0xc0] : List UInt8)),
   (205,i205 pr,([190, (if pr = .mainnet then 16 else 152), (if pr = .mainnet then 201 else 41), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (210,i210,([0x48, 0x1, 0xfe] : List UInt8)),
   (213,i213 pr,([186, (if pr = .mainnet then 32 else 8), 0, 0, 0] : List UInt8)),
   (218,i218,([0x48, 0x8b, 0x6] : List UInt8)),
   (221,i221,([0x4c, 0x39, 0xc0] : List UInt8)),
   (224,i224,([0x72, 0x2f] : List UInt8)),
   (226,i226,([0x48, 0x8b, 0x46, 0x8] : List UInt8)),
   (230,i230,([0x49, 0x89, 0x1] : List UInt8)),
   (233,i233,([0x48, 0x8b, 0x46, 0x10] : List UInt8)),
   (237,i237,([0x49, 0x89, 0x41, 0x8] : List UInt8)),
   (241,i241,([0x48, 0x8b, 0x46, 0x18] : List UInt8)),
   (245,i245,([0x49, 0x89, 0x41, 0x10] : List UInt8)),
   (249,i249,([0x48, 0x8b, 0x46, 0x20] : List UInt8)),
   (253,i253,([0x49, 0x89, 0x41, 0x18] : List UInt8)),
   (257,i257,([0x48, 0x8b, 0x46, 0x28] : List UInt8)),
   (261,i261,([0x49, 0x89, 0x41, 0x20] : List UInt8)),
   (265,i265,([0x49, 0x83, 0xc1, 0x28] : List UInt8)),
   (269,i269,([0x49, 0x83, 0xc2, 0x1] : List UInt8)),
   (273,i273,([0x48, 0x83, 0xc6, 0x38] : List UInt8)),
   (277,i277,([0x48, 0x83, 0xea, 0x1] : List UInt8)),
   (281,i281,([0x48, 0x85, 0xd2] : List UInt8)),
   (284,i284,([0x75, 0xbc] : List UInt8)),
   (286,i286 pr,([76, 137, 151, (if pr = .mainnet then 24 else 32), (if pr = .mainnet then 215 else 45), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (293,i293 pr,([184, (if pr = .mainnet then 16 else 152), (if pr = .mainnet then 201 else 41), (if pr = .mainnet then 41 else 0), 0] : List UInt8)),
   (298,i298,([0x48, 0x1, 0xc7] : List UInt8)),
   (301,i301 pr,([186, (if pr = .mainnet then 224 else 56), 0, 0, 0] : List UInt8)),
   (306,i306,([0x45, 0x31, 0xc0] : List UInt8)),
   (309,i309,([0x48, 0x8b, 0x6] : List UInt8)),
   (312,i312,([0x48, 0x89, 0x7] : List UInt8)),
   (315,i315,([0x4c, 0x89, 0x6] : List UInt8)),
   (318,i318,([0x48, 0x83, 0xc6, 0x8] : List UInt8)),
   (322,i322,([0x48, 0x83, 0xc7, 0x8] : List UInt8)),
   (326,i326,([0x48, 0x83, 0xea, 0x1] : List UInt8)),
   (330,i330,([0x48, 0x85, 0xd2] : List UInt8)),
   (333,i333,([0x75, 0xe6] : List UInt8)),
   (335,i335,([0x4c, 0x89, 0x1] : List UInt8)),
   (338,i338,([0x31, 0xc0] : List UInt8)),
   (340,i340,([0xc3] : List UInt8)),
   (341,i341,([0xb8, 0x4, 0x0, 0x0, 0x0] : List UInt8)),
   (346,i346,([0x48, 0x89, 0x1] : List UInt8)),
   (349,i349,([0x31, 0xc0] : List UInt8)),
   (351,i351,([0xc3] : List UInt8)),
   (352,i352,([0xb8, 0x1, 0x0, 0x0, 0x0] : List UInt8)),
   (357,i357,([0xc3] : List UInt8))]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 358 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
