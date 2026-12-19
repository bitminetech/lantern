import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternProofs.UpgradeSize
import LanternModels.X86_64.lantern_upgrade_sizeImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.UpgradeSize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpgradeSize Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev contract := spec
abbrev stepBound (_ : Memory) (a : Args) := budget a

def displacement (e : Env) (a : Args) := addr a.table - (e.base+7)

def byte (d : Val) (j : Nat) := (d >>> (8*j)).toNat.toUInt8

def imageBytes (d : Val) : ByteArray := ⟨(((lantern_upgrade_size.bytes0.data.set!
  3 (byte d 0)).set! 4 (byte d 1)).set! 5 (byte d 2)).set! 6 (byte d 3)⟩

abbrev i0 (d : Val) : Instr := ⟨.lea .q .rcx { ripRel := true, disp := d }, 7⟩
abbrev i1 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rcx }), 3⟩
abbrev i2 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩
abbrev i3 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rcx }), 3⟩
abbrev i4 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
abbrev i5 : Instr := ⟨.jcc .e (102),2⟩
abbrev i6 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rax, disp := (8) }), 4⟩
abbrev i8 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rcx, disp := (8) }), 4⟩
abbrev i11 : Instr := ⟨.mov .q (.reg .r9) (.reg .r10), 3⟩
abbrev i12 : Instr := ⟨.imulr .q .r9 (.reg .r11) none, 4⟩
abbrev i24 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rcx, disp := (16) }), 4⟩
abbrev i25 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rsi), 3⟩
abbrev i26 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rax }), 3⟩
abbrev i27 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rcx, disp := (40) }), 4⟩
abbrev i28 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩
abbrev i29 : Instr := ⟨.jcc .b (190),6⟩
abbrev i30 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rcx, disp := (24) }), 4⟩
abbrev i31 : Instr := ⟨.imulr .q .r10 (.reg .r11) none, 4⟩
abbrev i32 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .r10), 3⟩
abbrev i33 : Instr := ⟨.jcc .b (173),6⟩
abbrev i34 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rcx, disp := (32) }), 4⟩
abbrev i35 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩
abbrev i36 : Instr := ⟨.cmov .b .q .r9 (.reg .rax), 4⟩
abbrev i37 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 7), 4⟩
abbrev i38 : Instr := ⟨.jcc .b (152),6⟩
abbrev i39 : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 3), 4⟩
abbrev i40 : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 3), 4⟩
abbrev i41 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩
abbrev i42 : Instr := ⟨.jcc .b (135),6⟩
abbrev i43 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 48), 4⟩
abbrev i44 : Instr := ⟨.jmp (.rel (-110)),2⟩
abbrev i132 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i133 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i134 : Instr := ⟨.jcc .e (114),2⟩
abbrev i135 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi),3⟩
abbrev i136 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rax, disp := 8}),4⟩
abbrev i137 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rax}),3⟩
abbrev i138 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i139 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 16}),4⟩
abbrev i140 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i141 : Instr := ⟨.jcc .e (62),2⟩
abbrev i142 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi),3⟩
abbrev i143 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rax}),3⟩
abbrev i144 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax),3⟩
abbrev i145 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rcx, disp := 24}),4⟩
abbrev i146 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i147 : Instr := ⟨.jcc .e (74),2⟩
abbrev i148 : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 104}) (.imm 18446744073709551615),5⟩
abbrev i149 : Instr := ⟨.jcc .e (11),2⟩
abbrev i150 : Instr := ⟨.bin .cmp .b (.mem {base := some .rsi, disp := 48}) (.imm 2),4⟩
abbrev i151 : Instr := ⟨.jcc .ne (14),2⟩
abbrev i152 : Instr := ⟨.bin .cmp .q (.reg .r11) (.mem {base := some .rdi}),3⟩
abbrev i153 : Instr := ⟨.jcc .ae (9),2⟩
abbrev i154 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 192),7⟩
abbrev i155 : Instr := ⟨.jcc .b (53),2⟩
abbrev i156 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 128),7⟩
abbrev i157 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 8),4⟩
abbrev i158 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i159 : Instr := ⟨.jmp (.rel (-49)),2⟩
abbrev i160 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev i161 : Instr := ⟨.jcc .e (25),2⟩
abbrev i162 : Instr := ⟨.bin .cmp .b (.mem {base := some .rsi, disp := 48}) (.imm 176),4⟩
abbrev i163 : Instr := ⟨.jcc .ne (6),2⟩
abbrev i164 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 96),4⟩
abbrev i165 : Instr := ⟨.jcc .b (19),2⟩
abbrev i166 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 192),7⟩
abbrev i167 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1),4⟩
abbrev i168 : Instr := ⟨.jmp (.rel (-30)),2⟩
abbrev i45 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .r8), 3⟩
abbrev i46 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i47 : Instr := ⟨.ret, 1⟩
abbrev i48 : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
abbrev i49 : Instr := ⟨.ret, 1⟩

def program (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0,i0 d,[0x48,0x8d,0x0d,byte d 0,byte d 1,byte d 2,byte d 3]),
   (7, i1, [0x4c,0x8b,0x1]),
   (10, i2, [0x48,0x83,0xc1,0x8]),
   (14, i3, [0x48,0x8b,0x1]),
   (17, i4, [0x48,0x85,0xc0]),
   (20, i5, [0x74,0x66]),
   (22, i6, [0x48,0x1,0xf8]),
   (25, i7, [0x4c,0x8b,0x50,0x8]),
   (29, i8, [0x4c,0x8b,0x59,0x8]),
   (33, i11, [0x4d,0x89,0xd1]),
   (36, i12, [0x4d,0xf,0xaf,0xcb]),
   (40, i24, [0x48,0x8b,0x41,0x10]),
   (44, i25, [0x48,0x1,0xf0]),
   (47, i26, [0x4c,0x8b,0x10]),
   (50, i27, [0x4c,0x8b,0x59,0x28]),
   (54, i28, [0x4d,0x39,0xd3]),
   (57, i29, [0xf,0x82,0xbe,0x0,0x0,0x0]),
   (63, i30, [0x4c,0x8b,0x59,0x18]),
   (67, i31, [0x4d,0xf,0xaf,0xd3]),
   (71, i32, [0x4d,0x1,0xd1]),
   (74, i33, [0xf,0x82,0xad,0x0,0x0,0x0]),
   (80, i34, [0x48,0x8b,0x41,0x20]),
   (84, i35, [0x49,0x39,0xc1]),
   (87, i36, [0x4c,0xf,0x42,0xc8]),
   (91, i37, [0x49,0x83,0xc1,0x7]),
   (95, i38, [0xf,0x82,0x98,0x0,0x0,0x0]),
   (101, i39, [0x49,0xc1,0xe9,0x3]),
   (105, i40, [0x49,0xc1,0xe1,0x3]),
   (109, i41, [0x4d,0x1,0xc8]),
   (112, i42, [0xf,0x82,0x87,0x0,0x0,0x0]),
   (118, i43, [0x48,0x83,0xc1,0x30]),
   (122, i44, [0xeb,0x92]),
   (124, i132, [0x48,0x8b,0x41,0x8]),
   (128, i133, [0x48,0x85,0xc0]),
   (131, i134, [0x74,0x72]),
   (133, i135, [0x48,0x1,0xf8]),
   (136, i136, [0x4c,0x8b,0x50,0x8]),
   (140, i137, [0x48,0x8b,0x30]),
   (143, i138, [0x48,0x1,0xfe]),
   (146, i139, [0x48,0x8b,0x41,0x10]),
   (150, i140, [0x48,0x85,0xc0]),
   (153, i141, [0x74,0x3e]),
   (155, i142, [0x48,0x1,0xf8]),
   (158, i143, [0x48,0x8b,0x0]),
   (161, i144, [0x48,0x1,0xc7]),
   (164, i145, [0x4c,0x8b,0x59,0x18]),
   (168, i146, [0x4d,0x85,0xd2]),
   (171, i147, [0x74,0x4a]),
   (173, i148, [0x48,0x83,0x7e,0x68,0xff]),
   (178, i149, [0x74,0xb]),
   (180, i150, [0x80,0x7e,0x30,0x2]),
   (184, i151, [0x75,0xe]),
   (186, i152, [0x4c,0x3b,0x1f]),
   (189, i153, [0x73,0x9]),
   (191, i154, [0x49,0x81,0xc0,0xc0,0x0,0x0,0x0]),
   (198, i155, [0x72,0x35]),
   (200, i156, [0x48,0x81,0xc6,0x80,0x0,0x0,0x0]),
   (207, i157, [0x48,0x83,0xc7,0x8]),
   (211, i158, [0x49,0x83,0xea,0x1]),
   (215, i159, [0xeb,0xcf]),
   (217, i160, [0x4d,0x85,0xd2]),
   (220, i161, [0x74,0x19]),
   (222, i162, [0x80,0x7e,0x30,0xb0]),
   (226, i163, [0x75,0x6]),
   (228, i164, [0x49,0x83,0xc0,0x60]),
   (232, i165, [0x72,0x13]),
   (234, i166, [0x48,0x81,0xc6,0xc0,0x0,0x0,0x0]),
   (241, i167, [0x49,0x83,0xea,0x1]),
   (245, i168, [0xeb,0xe2]),
   (247, i45, [0x4c,0x89,0x2]),
   (250, i46, [0x31,0xc0]),
   (252, i47, [0xc3]),
   (253, i48, [0xb8,0x4,0x0,0x0,0x0]),
   (258, i49, [0xc3])]

theorem encodingMatches (d : Val) : (program d).flatMap (·.2.2) = (imageBytes d).data.toList := by rfl

def instrAt (d : Val) (offset : Nat) : Option Instr :=
  ((program d).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (d : Val) : (imageBytes d).size = 259 := by rfl

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes (displacement e a)).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes (displacement e a)) (instrAt (displacement e a)) e.base
  loaded : e.loaded = bytesLoaded (imageBytes (displacement e a)) e.base
  placed : e.base.toNat + 259 ≤ 2^64
  signed : ((displacement e a).truncate 32).signExtend 64 = displacement e a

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


end Lantern.X86_64.UpgradeSize
