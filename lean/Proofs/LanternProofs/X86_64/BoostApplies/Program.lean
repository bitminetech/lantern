import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternReference.BoostApplies
import LanternModels.X86_64.lantern_boost_appliesImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.BoostApplies

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BoostApplies Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev contract := spec
abbrev stepBound (_ : Memory) (a : Args) := budget a

def imageBytes (pr : Preset) :=
  match pr with
  | .mainnet => lantern_boost_applies.bytes0
  | .minimal => lantern_boost_applies.bytes1

abbrev i0 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdx, disp := 8}),4⟩
abbrev i4 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 280}),7⟩
abbrev i11 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi),3⟩
abbrev i14 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 288}),7⟩
abbrev i21 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i24 : Instr := ⟨.jcc .e (43),2⟩
abbrev i26 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 24}),4⟩
abbrev i30 : Instr := ⟨.bin .and .q (.reg .rax) (.imm 22),4⟩
abbrev i34 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 18),4⟩
abbrev i38 : Instr := ⟨.jcc .e (135),6⟩
abbrev i44 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 22),4⟩
abbrev i48 : Instr := ⟨.jcc .ne (9),2⟩
abbrev i50 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r9, disp := 16}),4⟩
abbrev i54 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r11),3⟩
abbrev i57 : Instr := ⟨.jcc .b (114),2⟩
abbrev i59 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 32),4⟩
abbrev i63 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i67 : Instr := ⟨.jmp (.rel (-48)),2⟩
abbrev i69 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}),3⟩
abbrev i72 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rax),3⟩
abbrev i75 : Instr := ⟨.jcc .ae (79),2⟩
abbrev i77 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 64}),4⟩
abbrev i81 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 72}),4⟩
abbrev i85 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 264}),7⟩
abbrev i92 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi),3⟩
abbrev i95 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 272}),7⟩
abbrev i102 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i105 : Instr := ⟨.jcc .e (49),2⟩
abbrev i107 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rsi),3⟩
abbrev i110 : Instr := ⟨.jcc .e (31),2⟩
abbrev i112 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 168}),7⟩
abbrev i119 : Instr := ⟨.bin .and .q (.reg .rax) (.imm 2),4⟩
abbrev i123 : Instr := ⟨.jcc .e (18),2⟩
abbrev i125 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 72}),4⟩
abbrev i129 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8),3⟩
abbrev i132 : Instr := ⟨.jcc .ne (9),2⟩
abbrev i134 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 64}),4⟩
abbrev i138 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rdx),3⟩
abbrev i141 : Instr := ⟨.jcc .e (24),2⟩
abbrev i143 (pr : Preset) : Instr := ⟨.bin .add .q (.reg .r9) (.imm (if pr = .mainnet then 576 else 328)),7⟩
abbrev i150 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i154 : Instr := ⟨.jmp (.rel (-54)),2⟩
abbrev i156 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i161 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax),3⟩
abbrev i164 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i166 : Instr := ⟨.ret,1⟩
abbrev i167 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i169 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax),3⟩
abbrev i172 : Instr := ⟨.ret,1⟩
abbrev i173 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩
abbrev i178 : Instr := ⟨.ret,1⟩
abbrev i179 : Instr := ⟨.mov .d (.reg .rax) (.imm 31),5⟩
abbrev i184 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c,0x8b,0x42,0x8]),
   (4, i4, [0x4c,0x8b,0x8f,0x18,0x1,0x0,0x0]),
   (11, i11, [0x49,0x1,0xf9]),
   (14, i14, [0x4c,0x8b,0x97,0x20,0x1,0x0,0x0]),
   (21, i21, [0x4d,0x85,0xd2]),
   (24, i24, [0x74,0x2b]),
   (26, i26, [0x49,0x8b,0x41,0x18]),
   (30, i30, [0x48,0x83,0xe0,0x16]),
   (34, i34, [0x48,0x83,0xf8,0x12]),
   (38, i38, [0xf,0x84,0x87,0x0,0x0,0x0]),
   (44, i44, [0x48,0x83,0xf8,0x16]),
   (48, i48, [0x75,0x9]),
   (50, i50, [0x4d,0x8b,0x59,0x10]),
   (54, i54, [0x4d,0x1,0xd8]),
   (57, i57, [0x72,0x72]),
   (59, i59, [0x49,0x83,0xc1,0x20]),
   (63, i63, [0x49,0x83,0xea,0x1]),
   (67, i67, [0xeb,0xd0]),
   (69, i69, [0x48,0x8b,0x2]),
   (72, i72, [0x49,0x39,0xc0]),
   (75, i75, [0x73,0x4f]),
   (77, i77, [0x48,0x8b,0x56,0x40]),
   (81, i81, [0x4c,0x8b,0x46,0x48]),
   (85, i85, [0x4c,0x8b,0x8f,0x8,0x1,0x0,0x0]),
   (92, i92, [0x49,0x1,0xf9]),
   (95, i95, [0x4c,0x8b,0x97,0x10,0x1,0x0,0x0]),
   (102, i102, [0x4d,0x85,0xd2]),
   (105, i105, [0x74,0x31]),
   (107, i107, [0x49,0x39,0xf1]),
   (110, i110, [0x74,0x1f]),
   (112, i112, [0x49,0x8b,0x81,0xa8,0x0,0x0,0x0]),
   (119, i119, [0x48,0x83,0xe0,0x2]),
   (123, i123, [0x74,0x12]),
   (125, i125, [0x49,0x8b,0x41,0x48]),
   (129, i129, [0x4c,0x39,0xc0]),
   (132, i132, [0x75,0x9]),
   (134, i134, [0x49,0x8b,0x41,0x40]),
   (138, i138, [0x48,0x39,0xd0]),
   (141, i141, [0x74,0x18]),
   (143, i143 pr, if pr = .mainnet then [0x49,0x81,0xc1,0x40,0x2,0x0,0x0] else [0x49,0x81,0xc1,0x48,0x1,0x0,0x0]),
   (150, i150, [0x49,0x83,0xea,0x1]),
   (154, i154, [0xeb,0xca]),
   (156, i156, [0xb8,0x1,0x0,0x0,0x0]),
   (161, i161, [0x48,0x89,0x1]),
   (164, i164, [0x31,0xc0]),
   (166, i166, [0xc3]),
   (167, i167, [0x31,0xc0]),
   (169, i169, [0x48,0x89,0x1]),
   (172, i172, [0xc3]),
   (173, i173, [0xb8,0x4,0x0,0x0,0x0]),
   (178, i178, [0xc3]),
   (179, i179, [0xb8,0x1f,0x0,0x0,0x0]),
   (184, i184, [0xc3])]

theorem encodingMatches (d : Preset) : (program d).flatMap (·.2.2) = (imageBytes d).data.toList := by cases d <;> rfl

def instrAt (d : Preset) (offset : Nat) : Option Instr :=
  ((program d).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (d : Preset) : (imageBytes d).size = 185 := by cases d <;> rfl

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes a.preset).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes a.preset) (instrAt a.preset) e.base
  loaded : e.loaded = bytesLoaded (imageBytes a.preset) e.base
  placed : e.base.toNat + 185 ≤ 2^64

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a ∧ Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic


end Lantern.X86_64.BoostApplies
