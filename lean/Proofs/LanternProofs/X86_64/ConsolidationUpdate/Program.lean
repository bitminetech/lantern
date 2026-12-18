import LanternProofs.ChurnUpdate
import LanternModels.X86_64.lantern_compute_consolidation_epoch_and_update_churnImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def rawImage : Preset → Bool → ByteArray
  | .mainnet,false => lantern_compute_consolidation_epoch_and_update_churn.bytes0
  | .mainnet,true => lantern_compute_consolidation_epoch_and_update_churn.bytes1
  | .minimal,false => lantern_compute_consolidation_epoch_and_update_churn.bytes2
  | .minimal,true => lantern_compute_consolidation_epoch_and_update_churn.bytes3

theorem reloc0 : lantern_compute_consolidation_epoch_and_update_churn.relocations0 = [
  ⟨0x23, "lantern_get_consolidation_churn_limit", "rel32"⟩
] := by decide
theorem reloc1 : lantern_compute_consolidation_epoch_and_update_churn.relocations1 = [
  ⟨0x23, "lantern_get_consolidation_churn_limit", "rel32"⟩
] := by decide
theorem reloc2 : lantern_compute_consolidation_epoch_and_update_churn.relocations2 = [
  ⟨0x23, "lantern_get_consolidation_churn_limit", "rel32"⟩
] := by decide
theorem reloc3 : lantern_compute_consolidation_epoch_and_update_churn.relocations3 = [
  ⟨0x23, "lantern_get_consolidation_churn_limit", "rel32"⟩
] := by decide

def off (pr : Preset) (later : Bool) : Nat :=
  queueOffset .consolidation pr (if later then .gloas else .electra)

def imageBytes (pr : Preset) (later : Bool) : ByteArray :=
  ⟨(((rawImage pr later).data.set! 35 0xb9).set! 36 0)⟩

abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 56),4⟩
abbrev i4 : Instr := ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi),4⟩
abbrev i8 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi),5⟩
abbrev i13 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r8),5⟩
abbrev i18 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r9),5⟩
abbrev i23 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rdx),3⟩
abbrev i26 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rcx),3⟩
abbrev i29 : Instr := ⟨.lea .q .rcx {base := some .rsp, disp := 32},5⟩
abbrev i34 (later : Bool) : Instr := ⟨.call (.rel (if later then 185 else 185)),5⟩
abbrev i39 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 1),4⟩
abbrev i43 : Instr := ⟨.jcc .e 156,6⟩
abbrev i49 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 24}),5⟩
abbrev i54 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i57 : Instr := ⟨.jcc .ne 133,6⟩
abbrev i63 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsp}),4⟩
abbrev i67 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 8}),5⟩
abbrev i72 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r11}),3⟩
abbrev i75 : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}),5⟩
abbrev i80 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .r8, disp := 48}),4⟩
abbrev i84 (pr : Preset) : Instr := ⟨.shift .shr .q (.reg .rsi) (.imm8 (BitVec.ofNat 8 (ComputeEpochAtSlot.log2SlotsPerEpoch pr))),4⟩
abbrev i88 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 5),4⟩
abbrev i92 (pr : Preset) (later : Bool) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := addr (off pr later + 8)}),7⟩
abbrev i99 (pr : Preset) (later : Bool) : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r8, disp := addr (off pr later)}),7⟩
abbrev i106 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rsi),3⟩
abbrev i109 : Instr := ⟨.cmov .ae .q .rsi (.reg .rax),4⟩
abbrev i113 : Instr := ⟨.cmov .b .q .rcx (.reg .rdi),4⟩
abbrev i117 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .rcx),3⟩
abbrev i120 : Instr := ⟨.jcc .be 40,2⟩
abbrev i122 : Instr := ⟨.bin .test .q (.reg .rdi) (.reg .rdi),3⟩
abbrev i125 : Instr := ⟨.jcc .e 69,2⟩
abbrev i127 : Instr := ⟨.mov .q (.reg .rax) (.reg .r11),3⟩
abbrev i130 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rcx),3⟩
abbrev i133 : Instr := ⟨.un .dec .q (.reg .rax),3⟩
abbrev i136 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
abbrev i138 : Instr := ⟨.muldiv .div .q (.reg .rdi),3⟩
abbrev i141 : Instr := ⟨.un .inc .q (.reg .rax),3⟩
abbrev i144 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rax),3⟩
abbrev i147 : Instr := ⟨.jcc .b 47,2⟩
abbrev i149 : Instr := ⟨.muldiv .mul .q (.reg .rdi),3⟩
abbrev i152 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
abbrev i155 : Instr := ⟨.jcc .ne 39,2⟩
abbrev i157 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rax),3⟩
abbrev i160 : Instr := ⟨.jcc .b 34,2⟩
abbrev i162 : Instr := ⟨.bin .sub .q (.reg .rcx) (.reg .r11),3⟩
abbrev i165 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 16}),5⟩
abbrev i170 (pr : Preset) (later : Bool) : Instr := ⟨.mov .q (.mem {base := some .r8, disp := addr (off pr later)}) (.reg .rcx),7⟩
abbrev i177 (pr : Preset) (later : Bool) : Instr := ⟨.mov .q (.mem {base := some .r8, disp := addr (off pr later + 8)}) (.reg .rsi),7⟩
abbrev i184 : Instr := ⟨.mov .q (.mem {base := some .r10}) (.reg .rsi),3⟩
abbrev i187 : Instr := ⟨.mov .q (.mem {base := some .r9}) (.imm 0),7⟩
abbrev i194 : Instr := ⟨.jmp (.rel 7),2⟩
abbrev i196 : Instr := ⟨.mov .q (.mem {base := some .r9}) (.imm 4),7⟩
abbrev i203 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i205 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 56),4⟩
abbrev i209 : Instr := ⟨.ret,1⟩

def program (pr : Preset) (later : Bool) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x83, 0xec, 0x38]),
   (4,i4,[0x48, 0x89, 0x3c, 0x24]),
   (8,i8,[0x48, 0x89, 0x74, 0x24, 0x8]),
   (13,i13,[0x4c, 0x89, 0x44, 0x24, 0x10]),
   (18,i18,[0x4c, 0x89, 0x4c, 0x24, 0x18]),
   (23,i23,[0x48, 0x89, 0xd6]),
   (26,i26,[0x48, 0x89, 0xca]),
   (29,i29,[0x48, 0x8d, 0x4c, 0x24, 0x20]),
   (34,i34 later,[0xe8, 0xb9, 0x0, 0x0, 0x0]),
   (39,i39,[0x48, 0x83, 0xf8, 0x1]),
   (43,i43,[0xf, 0x84, 0x9c, 0x0, 0x0, 0x0]),
   (49,i49,[0x4c, 0x8b, 0x4c, 0x24, 0x18]),
   (54,i54,[0x48, 0x85, 0xc0]),
   (57,i57,[0xf, 0x85, 0x85, 0x0, 0x0, 0x0]),
   (63,i63,[0x4c, 0x8b, 0x4, 0x24]),
   (67,i67,[0x4c, 0x8b, 0x5c, 0x24, 0x8]),
   (72,i72,[0x4d, 0x8b, 0x1b]),
   (75,i75,[0x48, 0x8b, 0x7c, 0x24, 0x20]),
   (80,i80,[0x49, 0x8b, 0x70, 0x30]),
   (84,i84 pr,[0x48, 0xc1, 0xee, (if pr = .mainnet then 0x5 else 0x3)]),
   (88,i88,[0x48, 0x83, 0xc6, 0x5]),
   (92,i92 pr later,[0x49, 0x8b, 0x80, (if later then 0xc0 else 0xb0), (if pr = .mainnet then 0xc2 else 0x28), (if pr = .mainnet then 0x29 else 0x0), 0x0]),
   (99,i99 pr later,[0x49, 0x8b, 0x88, (if later then 0xb8 else 0xa8), (if pr = .mainnet then 0xc2 else 0x28), (if pr = .mainnet then 0x29 else 0x0), 0x0]),
   (106,i106,[0x48, 0x39, 0xf0]),
   (109,i109,[0x48, 0xf, 0x43, 0xf0]),
   (113,i113,[0x48, 0xf, 0x42, 0xcf]),
   (117,i117,[0x49, 0x39, 0xcb]),
   (120,i120,[0x76, 0x28]),
   (122,i122,[0x48, 0x85, 0xff]),
   (125,i125,[0x74, 0x45]),
   (127,i127,[0x4c, 0x89, 0xd8]),
   (130,i130,[0x48, 0x29, 0xc8]),
   (133,i133,[0x48, 0xff, 0xc8]),
   (136,i136,[0x31, 0xd2]),
   (138,i138,[0x48, 0xf7, 0xf7]),
   (141,i141,[0x48, 0xff, 0xc0]),
   (144,i144,[0x48, 0x1, 0xc6]),
   (147,i147,[0x72, 0x2f]),
   (149,i149,[0x48, 0xf7, 0xe7]),
   (152,i152,[0x48, 0x85, 0xd2]),
   (155,i155,[0x75, 0x27]),
   (157,i157,[0x48, 0x1, 0xc1]),
   (160,i160,[0x72, 0x22]),
   (162,i162,[0x4c, 0x29, 0xd9]),
   (165,i165,[0x4c, 0x8b, 0x54, 0x24, 0x10]),
   (170,i170 pr later,[0x49, 0x89, 0x88, (if later then 0xb8 else 0xa8), (if pr = .mainnet then 0xc2 else 0x28), (if pr = .mainnet then 0x29 else 0x0), 0x0]),
   (177,i177 pr later,[0x49, 0x89, 0xb0, (if later then 0xc0 else 0xb0), (if pr = .mainnet then 0xc2 else 0x28), (if pr = .mainnet then 0x29 else 0x0), 0x0]),
   (184,i184,[0x49, 0x89, 0x32]),
   (187,i187,[0x49, 0xc7, 0x1, 0x0, 0x0, 0x0, 0x0]),
   (194,i194,[0xeb, 0x7]),
   (196,i196,[0x49, 0xc7, 0x1, 0x4, 0x0, 0x0, 0x0]),
   (203,i203,[0x31, 0xc0]),
   (205,i205,[0x48, 0x83, 0xc4, 0x38]),
   (209,i209,[0xc3])]

theorem encodingMatches (pr : Preset) (later : Bool) :
    (program pr later).flatMap (·.2.2) = (imageBytes pr later).data.toList := by
  cases pr <;> cases later <;> decide
def instrAt (pr : Preset) (later : Bool) (offset : Nat) : Option Instr :=
  ((program pr later).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) (later : Bool) : (imageBytes pr later).size = 210 := by
  cases pr <;> cases later <;> decide

end Lantern.Proofs.X86_64.ConsolidationUpdate
