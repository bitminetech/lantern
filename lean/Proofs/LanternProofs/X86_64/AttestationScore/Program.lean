import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternReference.AttestationScore
import LanternModels.X86_64.lantern_attestation_scoreImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AttestationScore

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AttestationScore Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev contract := spec
abbrev stepBound (_ : Memory) (a : Args) := budget a

def imageBytes (pr : Preset) :=
  match pr with
  | .mainnet => lantern_attestation_score.bytes0
  | .minimal => lantern_attestation_score.bytes1

abbrev i0 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 264}),7⟩
abbrev i7 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi),3⟩
abbrev i10 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi}),3⟩
abbrev i13 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .r8),3⟩
abbrev i16 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r9, disp := 64}),4⟩
abbrev i20 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 280}),7⟩
abbrev i27 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i30 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 288}),7⟩
abbrev i37 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .r10),3⟩
abbrev i40 : Instr := ⟨.mov .d (.reg .r11) (.imm 0),6⟩
abbrev i46 : Instr := ⟨.bin .cmp .q (.reg .r10) (.imm 2),4⟩
abbrev i50 : Instr := ⟨.jcc .b (227),6⟩
abbrev i56 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 24}),4⟩
abbrev i60 : Instr := ⟨.bin .and .q (.reg .rax) (.imm 3),4⟩
abbrev i64 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 1),4⟩
abbrev i68 : Instr := ⟨.jcc .ne (196),6⟩
abbrev i74 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i78 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 18446744073709551615),4⟩
abbrev i82 : Instr := ⟨.jcc .e (182),6⟩
abbrev i88 (pr : Preset) : Instr := ⟨.imulr .q .rax (.reg .rax) (some (if pr = .mainnet then 576 else 328)),7⟩
abbrev i95 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r8),3⟩
abbrev i98 : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i102 : Instr := ⟨.bin .cmp .q (.reg .rdi) (.imm 3),4⟩
abbrev i106 : Instr := ⟨.jcc .e (59),2⟩
abbrev i108 : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rax, disp := 264}),7⟩
abbrev i115 : Instr := ⟨.bin .cmp .q (.reg .rdi) (.imm 18446744073709551615),4⟩
abbrev i119 : Instr := ⟨.jcc .e (23),2⟩
abbrev i121 (pr : Preset) : Instr := ⟨.imulr .q .rdi (.reg .rdi) (some (if pr = .mainnet then 576 else 328)),7⟩
abbrev i128 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r8),3⟩
abbrev i131 : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi, disp := 208}),7⟩
abbrev i138 : Instr := ⟨.bin .cmp .q (.reg .rdi) (.imm 1),4⟩
abbrev i142 : Instr := ⟨.jcc .e (126),2⟩
abbrev i144 : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rax, disp := 64}),4⟩
abbrev i148 : Instr := ⟨.bin .cmp .q (.reg .rdi) (.mem {base := some .rcx}),3⟩
abbrev i151 : Instr := ⟨.jcc .ae (41),2⟩
abbrev i153 : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rcx, disp := 24}),4⟩
abbrev i157 : Instr := ⟨.bin .and .q (.reg .rdi) (.imm 8),4⟩
abbrev i161 : Instr := ⟨.bin .cmp .q (.reg .rdi) (.imm 0),4⟩
abbrev i165 : Instr := ⟨.jcc .e (20),2⟩
abbrev i167 : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rax, disp := 208}),7⟩
abbrev i174 : Instr := ⟨.bin .cmp .q (.reg .rdi) (.imm 1),4⟩
abbrev i178 : Instr := ⟨.jcc .e (90),2⟩
abbrev i180 : Instr := ⟨.mov .d (.reg .rdi) (.imm 1),5⟩
abbrev i185 : Instr := ⟨.jmp (.rel (12)),2⟩
abbrev i187 : Instr := ⟨.mov .d (.reg .rdi) (.imm 0),5⟩
abbrev i192 : Instr := ⟨.jmp (.rel (5)),2⟩
abbrev i194 : Instr := ⟨.mov .d (.reg .rdi) (.imm 2),5⟩
abbrev i199 : Instr := ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rax, disp := 64}),4⟩
abbrev i203 : Instr := ⟨.jcc .ae (29),2⟩
abbrev i205 : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rax, disp := 256}),7⟩
abbrev i212 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rax, disp := 80}),4⟩
abbrev i216 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 18446744073709551615),4⟩
abbrev i220 : Instr := ⟨.jcc .e (78),2⟩
abbrev i222 (pr : Preset) : Instr := ⟨.imulr .q .rax (.reg .rax) (some (if pr = .mainnet then 576 else 328)),7⟩
abbrev i229 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r8),3⟩
abbrev i232 : Instr := ⟨.jmp (.rel (-35)),2⟩
abbrev i234 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r8),3⟩
abbrev i237 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i240 : Instr := ⟨.jcc .ne (28),2⟩
abbrev i242 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i246 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 2),4⟩
abbrev i250 : Instr := ⟨.jcc .ae (5),2⟩
abbrev i252 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rdi),3⟩
abbrev i255 : Instr := ⟨.jcc .ne (13),2⟩
abbrev i257 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 16}),4⟩
abbrev i261 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rax),3⟩
abbrev i264 : Instr := ⟨.jcc .ae (4),2⟩
abbrev i266 : Instr := ⟨.bin .or .q (.reg .r10) (.imm 1),4⟩
abbrev i270 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 32),4⟩
abbrev i274 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 2),4⟩
abbrev i278 : Instr := ⟨.jmp (.rel (-237)),5⟩
abbrev i283 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i286 : Instr := ⟨.jcc .ne (6),2⟩
abbrev i288 : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .r11),3⟩
abbrev i291 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i293 : Instr := ⟨.ret,1⟩
abbrev i294 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩
abbrev i299 : Instr := ⟨.ret,1⟩
abbrev i300 : Instr := ⟨.mov .d (.reg .rax) (.imm 33),5⟩
abbrev i305 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c,0x8b,0x87,0x8,0x1,0x0,0x0]),
   (7, i7, [0x49,0x1,0xf8]),
   (10, i10, [0x4c,0x8b,0xe]),
   (13, i13, [0x4d,0x1,0xc1]),
   (16, i16, [0x4d,0x8b,0x49,0x40]),
   (20, i20, [0x48,0x8b,0x8f,0x18,0x1,0x0,0x0]),
   (27, i27, [0x48,0x1,0xf9]),
   (30, i30, [0x4c,0x8b,0x97,0x20,0x1,0x0,0x0]),
   (37, i37, [0x4d,0x1,0xd2]),
   (40, i40, [0x41,0xbb,0x0,0x0,0x0,0x0]),
   (46, i46, [0x49,0x83,0xfa,0x2]),
   (50, i50, [0xf,0x82,0xe3,0x0,0x0,0x0]),
   (56, i56, [0x48,0x8b,0x41,0x18]),
   (60, i60, [0x48,0x83,0xe0,0x3]),
   (64, i64, [0x48,0x83,0xf8,0x1]),
   (68, i68, [0xf,0x85,0xc4,0x0,0x0,0x0]),
   (74, i74, [0x48,0x8b,0x41,0x8]),
   (78, i78, [0x48,0x83,0xf8,0xff]),
   (82, i82, [0xf,0x84,0xb6,0x0,0x0,0x0]),
   (88, i88 pr, if pr = .mainnet then [0x48,0x69,0xc0,0x40,0x2,0x0,0x0] else [0x48,0x69,0xc0,0x48,0x1,0x0,0x0]),
   (95, i95, [0x4c,0x1,0xc0]),
   (98, i98, [0x48,0x8b,0x7e,0x8]),
   (102, i102, [0x48,0x83,0xff,0x3]),
   (106, i106, [0x74,0x3b]),
   (108, i108, [0x48,0x8b,0xb8,0x8,0x1,0x0,0x0]),
   (115, i115, [0x48,0x83,0xff,0xff]),
   (119, i119, [0x74,0x17]),
   (121, i121 pr, if pr = .mainnet then [0x48,0x69,0xff,0x40,0x2,0x0,0x0] else [0x48,0x69,0xff,0x48,0x1,0x0,0x0]),
   (128, i128, [0x4c,0x1,0xc7]),
   (131, i131, [0x48,0x8b,0xbf,0xd0,0x0,0x0,0x0]),
   (138, i138, [0x48,0x83,0xff,0x1]),
   (142, i142, [0x74,0x7e]),
   (144, i144, [0x48,0x8b,0x78,0x40]),
   (148, i148, [0x48,0x3b,0x39]),
   (151, i151, [0x73,0x29]),
   (153, i153, [0x48,0x8b,0x79,0x18]),
   (157, i157, [0x48,0x83,0xe7,0x8]),
   (161, i161, [0x48,0x83,0xff,0x0]),
   (165, i165, [0x74,0x14]),
   (167, i167, [0x48,0x8b,0xb8,0xd0,0x0,0x0,0x0]),
   (174, i174, [0x48,0x83,0xff,0x1]),
   (178, i178, [0x74,0x5a]),
   (180, i180, [0xbf,0x1,0x0,0x0,0x0]),
   (185, i185, [0xeb,0xc]),
   (187, i187, [0xbf,0x0,0x0,0x0,0x0]),
   (192, i192, [0xeb,0x5]),
   (194, i194, [0xbf,0x2,0x0,0x0,0x0]),
   (199, i199, [0x4c,0x3b,0x48,0x40]),
   (203, i203, [0x73,0x1d]),
   (205, i205, [0x48,0x8b,0xb8,0x0,0x1,0x0,0x0]),
   (212, i212, [0x48,0x8b,0x40,0x50]),
   (216, i216, [0x48,0x83,0xf8,0xff]),
   (220, i220, [0x74,0x4e]),
   (222, i222 pr, if pr = .mainnet then [0x48,0x69,0xc0,0x40,0x2,0x0,0x0] else [0x48,0x69,0xc0,0x48,0x1,0x0,0x0]),
   (229, i229, [0x4c,0x1,0xc0]),
   (232, i232, [0xeb,0xdd]),
   (234, i234, [0x4c,0x29,0xc0]),
   (237, i237, [0x48,0x3b,0x6]),
   (240, i240, [0x75,0x1c]),
   (242, i242, [0x48,0x8b,0x46,0x8]),
   (246, i246, [0x48,0x83,0xf8,0x2]),
   (250, i250, [0x73,0x5]),
   (252, i252, [0x48,0x39,0xf8]),
   (255, i255, [0x75,0xd]),
   (257, i257, [0x48,0x8b,0x41,0x10]),
   (261, i261, [0x49,0x1,0xc3]),
   (264, i264, [0x73,0x4]),
   (266, i266, [0x49,0x83,0xca,0x1]),
   (270, i270, [0x48,0x83,0xc1,0x20]),
   (274, i274, [0x49,0x83,0xea,0x2]),
   (278, i278, [0xe9,0x13,0xff,0xff,0xff]),
   (283, i283, [0x4d,0x85,0xd2]),
   (286, i286, [0x75,0x6]),
   (288, i288, [0x4c,0x89,0x1a]),
   (291, i291, [0x31,0xc0]),
   (293, i293, [0xc3]),
   (294, i294, [0xb8,0x4,0x0,0x0,0x0]),
   (299, i299, [0xc3]),
   (300, i300, [0xb8,0x21,0x0,0x0,0x0]),
   (305, i305, [0xc3])]

theorem encodingMatches (d : Preset) : (program d).flatMap (·.2.2) = (imageBytes d).data.toList := by cases d <;> rfl

def instrAt (d : Preset) (offset : Nat) : Option Instr :=
  ((program d).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (d : Preset) : (imageBytes d).size = 306 := by cases d <;> rfl

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes a.preset).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes a.preset) (instrAt a.preset) e.base
  loaded : e.loaded = bytesLoaded (imageBytes a.preset) e.base
  placed : e.base.toNat + 306 ≤ 2^64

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


end Lantern.X86_64.AttestationScore
