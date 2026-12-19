import LanternReference.GetBuilderWithdrawals
import LanternModels.X86_64.lantern_get_builder_withdrawalsImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_get_builder_withdrawals.bytes0
  | .minimal => lantern_get_builder_withdrawals.bytes1

abbrev i0 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdx, disp := 16}),4⟩
abbrev i4 (pr : Preset) : Instr := ⟨.mov .q (.reg .rdx) (.imm (if pr = .mainnet then 15 else 3)),7⟩
abbrev i11 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r8),3⟩
abbrev i14 : Instr := ⟨.jcc .b 165,6⟩
abbrev i20 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .r8),3⟩
abbrev i23 (pr : Preset) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2742040 else 11552)}),7⟩
abbrev i30 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r8),3⟩
abbrev i33 : Instr := ⟨.jcc .b 3,2⟩
abbrev i35 : Instr := ⟨.mov .q (.reg .rdx) (.reg .r8),3⟩
abbrev i38 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}),3⟩
abbrev i41 : Instr := ⟨.mov .q (.reg .r8) (.imm 18446744073709551615),7⟩
abbrev i48 : Instr := ⟨.bin .sub .q (.reg .r8) (.reg .rsi),3⟩
abbrev i51 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rdx),3⟩
abbrev i54 : Instr := ⟨.jcc .b 131,6⟩
abbrev i60 (pr : Preset) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2742032 else 11544)}),7⟩
abbrev i67 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r8),3⟩
abbrev i70 : Instr := ⟨.mov .q (.reg .r8) (.reg .rsi),3⟩
abbrev i73 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdx),3⟩
abbrev i76 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.reg .r8),3⟩
abbrev i79 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 8}) (.reg .rdx),4⟩
abbrev i83 (pr : Preset) : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 16}) (.imm (if pr = .mainnet then 792 else 216)),8⟩
abbrev i91 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 24}) (.imm 24),8⟩
abbrev i99 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 32}) (.reg .rdx),4⟩
abbrev i103 : Instr := ⟨.mov .q (.reg .r9) (.imm 1099511627776),10⟩
abbrev i113 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
abbrev i116 : Instr := ⟨.jcc .e 64,2⟩
abbrev i118 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 40}) (.reg .rsi),4⟩
abbrev i122 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 32}),4⟩
abbrev i126 : Instr := ⟨.bin .or .q (.reg .r8) (.reg .r9),3⟩
abbrev i129 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 48}) (.reg .r8),4⟩
abbrev i133 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}),3⟩
abbrev i136 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 56}) (.reg .r8),4⟩
abbrev i140 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 8}),4⟩
abbrev i144 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 64}) (.reg .r8),4⟩
abbrev i148 : Instr := ⟨.mov .d (.reg .r8) (.mem {base := some .rdi, disp := 16}),4⟩
abbrev i152 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 72}) (.reg .r8),4⟩
abbrev i156 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 24}),4⟩
abbrev i160 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := 80}) (.reg .r8),4⟩
abbrev i164 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 40),4⟩
abbrev i168 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 48),4⟩
abbrev i172 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 1),4⟩
abbrev i176 : Instr := ⟨.bin .sub .q (.reg .rdx) (.imm 1),4⟩
abbrev i180 : Instr := ⟨.jmp (.rel (-69)),2⟩
abbrev i182 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i184 : Instr := ⟨.ret,1⟩
abbrev i185 : Instr := ⟨.mov .d (.reg .rax) (.imm 13),5⟩
abbrev i190 : Instr := ⟨.ret,1⟩
abbrev i191 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩
abbrev i196 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x4c, 0x8b, 0x42, 0x10]),
   (4,i4 pr,[0x48, 0xc7, 0xc2, (if pr = .mainnet then 15 else 3), 0x0, 0x0, 0x0]),
   (11,i11,[0x4c, 0x39, 0xc2]),
   (14,i14,[0xf, 0x82, 0xa5, 0x0, 0x0, 0x0]),
   (20,i20,[0x4c, 0x29, 0xc2]),
   (23,i23 pr,[0x4c, 0x8b, 0x87, (if pr = .mainnet then 24 else 32), (if pr = .mainnet then 215 else 45), (if pr = .mainnet then 41 else 0), 0x0]),
   (30,i30,[0x4c, 0x39, 0xc2]),
   (33,i33,[0x72, 0x3]),
   (35,i35,[0x4c, 0x89, 0xc2]),
   (38,i38,[0x48, 0x8b, 0x36]),
   (41,i41,[0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (48,i48,[0x49, 0x29, 0xf0]),
   (51,i51,[0x49, 0x39, 0xd0]),
   (54,i54,[0xf, 0x82, 0x83, 0x0, 0x0, 0x0]),
   (60,i60 pr,[0x4c, 0x8b, 0x87, (if pr = .mainnet then 16 else 24), (if pr = .mainnet then 215 else 45), (if pr = .mainnet then 41 else 0), 0x0]),
   (67,i67,[0x4c, 0x1, 0xc7]),
   (70,i70,[0x49, 0x89, 0xf0]),
   (73,i73,[0x49, 0x1, 0xd0]),
   (76,i76,[0x4c, 0x89, 0x1]),
   (79,i79,[0x48, 0x89, 0x51, 0x8]),
   (83,i83 pr,[0x48, 0xc7, 0x41, 0x10, (if pr = .mainnet then 24 else 216), (if pr = .mainnet then 3 else 0), 0x0, 0x0]),
   (91,i91,[0x48, 0xc7, 0x41, 0x18, 0x18, 0x0, 0x0, 0x0]),
   (99,i99,[0x48, 0x89, 0x51, 0x20]),
   (103,i103,[0x49, 0xb9, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x0, 0x0]),
   (113,i113,[0x48, 0x85, 0xd2]),
   (116,i116,[0x74, 0x40]),
   (118,i118,[0x48, 0x89, 0x71, 0x28]),
   (122,i122,[0x4c, 0x8b, 0x47, 0x20]),
   (126,i126,[0x4d, 0x9, 0xc8]),
   (129,i129,[0x4c, 0x89, 0x41, 0x30]),
   (133,i133,[0x4c, 0x8b, 0x7]),
   (136,i136,[0x4c, 0x89, 0x41, 0x38]),
   (140,i140,[0x4c, 0x8b, 0x47, 0x8]),
   (144,i144,[0x4c, 0x89, 0x41, 0x40]),
   (148,i148,[0x44, 0x8b, 0x47, 0x10]),
   (152,i152,[0x4c, 0x89, 0x41, 0x48]),
   (156,i156,[0x4c, 0x8b, 0x47, 0x18]),
   (160,i160,[0x4c, 0x89, 0x41, 0x50]),
   (164,i164,[0x48, 0x83, 0xc7, 0x28]),
   (168,i168,[0x48, 0x83, 0xc1, 0x30]),
   (172,i172,[0x48, 0x83, 0xc6, 0x1]),
   (176,i176,[0x48, 0x83, 0xea, 0x1]),
   (180,i180,[0xeb, 0xbb]),
   (182,i182,[0x31, 0xc0]),
   (184,i184,[0xc3]),
   (185,i185,[0xb8, 0xd, 0x0, 0x0, 0x0]),
   (190,i190,[0xc3]),
   (191,i191,[0xb8, 0x4, 0x0, 0x0, 0x0]),
   (196,i196,[0xc3])]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 197 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.GetBuilderWithdrawals
