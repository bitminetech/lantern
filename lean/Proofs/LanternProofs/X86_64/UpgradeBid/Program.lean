import LanternReference.UpgradeBid
import LanternModels.X86_64.lantern_upgrade_bidImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.UpgradeBid

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.UpgradeBid
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_upgrade_bid.bytes0
  | .minimal => lantern_upgrade_bid.bytes1

abbrev i0 (pr : Preset) : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := (if pr = .mainnet then 2736728 else 10328)}),7⟩
abbrev i7 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i10 : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.imm 248),7⟩
abbrev i17 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i21 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.reg .rax),4⟩
abbrev i25 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}),4⟩
abbrev i29 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.reg .rax),4⟩
abbrev i33 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}),4⟩
abbrev i37 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 24}) (.reg .rax),4⟩
abbrev i41 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 32}),4⟩
abbrev i45 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 32}) (.reg .rax),4⟩
abbrev i49 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 88}),4⟩
abbrev i53 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 40}) (.reg .rax),4⟩
abbrev i57 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 96}),4⟩
abbrev i61 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 48}) (.reg .rax),4⟩
abbrev i65 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 104}),4⟩
abbrev i69 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 56}) (.reg .rax),4⟩
abbrev i73 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 112}),4⟩
abbrev i77 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 64}) (.reg .rax),4⟩
abbrev i81 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 496}),7⟩
abbrev i88 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 72}) (.reg .rax),4⟩
abbrev i92 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 504}),7⟩
abbrev i99 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 80}) (.reg .rax),4⟩
abbrev i103 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 512}),7⟩
abbrev i110 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 88}) (.reg .rax),4⟩
abbrev i114 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 520}),7⟩
abbrev i121 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 96}) (.reg .rax),4⟩
abbrev i125 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 380}),7⟩
abbrev i132 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 104}) (.reg .rax),4⟩
abbrev i136 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 388}),7⟩
abbrev i143 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 112}) (.reg .rax),4⟩
abbrev i147 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 396}),7⟩
abbrev i154 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 120}) (.reg .rax),4⟩
abbrev i158 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 404}),7⟩
abbrev i165 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 128}) (.reg .rax),7⟩
abbrev i172 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 136}) (.imm 0),11⟩
abbrev i183 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 144}) (.imm 0),11⟩
abbrev i194 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 152}) (.imm 0),11⟩
abbrev i205 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 424}),7⟩
abbrev i212 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 160}) (.reg .rax),7⟩
abbrev i219 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 168}) (.imm 18446744073709551615),11⟩
abbrev i230 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 72}),4⟩
abbrev i234 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 176}) (.reg .rax),7⟩
abbrev i241 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 184}) (.imm 0),11⟩
abbrev i252 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 192}) (.imm 0),11⟩
abbrev i263 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 200}) (.imm 248),11⟩
abbrev i274 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 208}) (.imm 0),11⟩
abbrev i285 : Instr := ⟨.mov .q (.reg .rax) (.imm 955764141255734919),10⟩
abbrev i295 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 216}) (.reg .rax),7⟩
abbrev i302 : Instr := ⟨.mov .q (.reg .rax) (.imm 14854945992036800264),10⟩
abbrev i312 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 224}) (.reg .rax),7⟩
abbrev i319 : Instr := ⟨.mov .q (.reg .rax) (.imm 6714370975822117583),10⟩
abbrev i329 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 232}) (.reg .rax),7⟩
abbrev i336 : Instr := ⟨.mov .q (.reg .rax) (.imm 2568362398322800887),10⟩
abbrev i346 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := 240}) (.reg .rax),7⟩
abbrev i353 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i355 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0 pr,[0x48, 0x8b, 0xb7, 0x58, (if pr = .mainnet then 0xc2 else 0x28), (if pr = .mainnet then 0x29 else 0), 0x0]),
   (7,i7,[0x48, 0x1, 0xfe]),
   (10,i10,[0x48, 0xc7, 0x2, 0xf8, 0x0, 0x0, 0x0]),
   (17,i17,[0x48, 0x8b, 0x46, 0x8]),
   (21,i21,[0x48, 0x89, 0x42, 0x8]),
   (25,i25,[0x48, 0x8b, 0x46, 0x10]),
   (29,i29,[0x48, 0x89, 0x42, 0x10]),
   (33,i33,[0x48, 0x8b, 0x46, 0x18]),
   (37,i37,[0x48, 0x89, 0x42, 0x18]),
   (41,i41,[0x48, 0x8b, 0x46, 0x20]),
   (45,i45,[0x48, 0x89, 0x42, 0x20]),
   (49,i49,[0x48, 0x8b, 0x47, 0x58]),
   (53,i53,[0x48, 0x89, 0x42, 0x28]),
   (57,i57,[0x48, 0x8b, 0x47, 0x60]),
   (61,i61,[0x48, 0x89, 0x42, 0x30]),
   (65,i65,[0x48, 0x8b, 0x47, 0x68]),
   (69,i69,[0x48, 0x89, 0x42, 0x38]),
   (73,i73,[0x48, 0x8b, 0x47, 0x70]),
   (77,i77,[0x48, 0x89, 0x42, 0x40]),
   (81,i81,[0x48, 0x8b, 0x86, 0xf0, 0x1, 0x0, 0x0]),
   (88,i88,[0x48, 0x89, 0x42, 0x48]),
   (92,i92,[0x48, 0x8b, 0x86, 0xf8, 0x1, 0x0, 0x0]),
   (99,i99,[0x48, 0x89, 0x42, 0x50]),
   (103,i103,[0x48, 0x8b, 0x86, 0x0, 0x2, 0x0, 0x0]),
   (110,i110,[0x48, 0x89, 0x42, 0x58]),
   (114,i114,[0x48, 0x8b, 0x86, 0x8, 0x2, 0x0, 0x0]),
   (121,i121,[0x48, 0x89, 0x42, 0x60]),
   (125,i125,[0x48, 0x8b, 0x86, 0x7c, 0x1, 0x0, 0x0]),
   (132,i132,[0x48, 0x89, 0x42, 0x68]),
   (136,i136,[0x48, 0x8b, 0x86, 0x84, 0x1, 0x0, 0x0]),
   (143,i143,[0x48, 0x89, 0x42, 0x70]),
   (147,i147,[0x48, 0x8b, 0x86, 0x8c, 0x1, 0x0, 0x0]),
   (154,i154,[0x48, 0x89, 0x42, 0x78]),
   (158,i158,[0x48, 0x8b, 0x86, 0x94, 0x1, 0x0, 0x0]),
   (165,i165,[0x48, 0x89, 0x82, 0x80, 0x0, 0x0, 0x0]),
   (172,i172,[0x48, 0xc7, 0x82, 0x88, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
   (183,i183,[0x48, 0xc7, 0x82, 0x90, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
   (194,i194,[0x48, 0xc7, 0x82, 0x98, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
   (205,i205,[0x48, 0x8b, 0x86, 0xa8, 0x1, 0x0, 0x0]),
   (212,i212,[0x48, 0x89, 0x82, 0xa0, 0x0, 0x0, 0x0]),
   (219,i219,[0x48, 0xc7, 0x82, 0xa8, 0x0, 0x0, 0x0, 0xff, 0xff, 0xff, 0xff]),
   (230,i230,[0x48, 0x8b, 0x47, 0x48]),
   (234,i234,[0x48, 0x89, 0x82, 0xb0, 0x0, 0x0, 0x0]),
   (241,i241,[0x48, 0xc7, 0x82, 0xb8, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
   (252,i252,[0x48, 0xc7, 0x82, 0xc0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
   (263,i263,[0x48, 0xc7, 0x82, 0xc8, 0x0, 0x0, 0x0, 0xf8, 0x0, 0x0, 0x0]),
   (274,i274,[0x48, 0xc7, 0x82, 0xd0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
   (285,i285,[0x48, 0xb8, 0x87, 0xb6, 0x9a, 0x30, 0x6c, 0x8e, 0x43, 0xd]),
   (295,i295,[0x48, 0x89, 0x82, 0xd8, 0x0, 0x0, 0x0]),
   (302,i302,[0x48, 0xb8, 0x8, 0x57, 0xf7, 0xc4, 0xac, 0x5e, 0x27, 0xce]),
   (312,i312,[0x48, 0x89, 0x82, 0xe0, 0x0, 0x0, 0x0]),
   (319,i319,[0x48, 0xb8, 0xcf, 0xfa, 0x11, 0x8, 0xd4, 0x3c, 0x2e, 0x5d]),
   (329,i329,[0x48, 0x89, 0x82, 0xe8, 0x0, 0x0, 0x0]),
   (336,i336,[0x48, 0xb8, 0xf7, 0x38, 0x80, 0x56, 0xfe, 0xa7, 0xa4, 0x23]),
   (346,i346,[0x48, 0x89, 0x82, 0xf0, 0x0, 0x0, 0x0]),
   (353,i353,[0x31, 0xc0]),
   (355,i355,[0xc3])]

theorem encodingMatches (pr : Preset) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 356 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.UpgradeBid
