import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternProofs.StateRelocationAccess
import LanternModels.X86_64.lantern_beacon_state_copyImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.BeaconStateCopy

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Proofs.BeaconStateCopy Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev contract := spec
abbrev stepBound (_ : Memory) (a : Args) := budget a .x86_64

def displacement (e : Env) (a : Args) := addr a.table - (e.base+7)

def byte (d : Val) (j : Nat) := (d >>> (8*j)).toNat.toUInt8

def imageBytes (d : Val) : ByteArray := ⟨(((lantern_beacon_state_copy.bytes0.data.set!
  3 (byte d 0)).set! 4 (byte d 1)).set! 5 (byte d 2)).set! 6 (byte d 3)⟩

abbrev i0 (d : Val) : Instr := ⟨.lea .q .rcx { ripRel := true, disp := d }, 7⟩
abbrev i1 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rcx }), 3⟩
abbrev i2 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩
abbrev i514 : Instr := ⟨.bin .cmp .q (.mem {base := some .rdx}) (.reg .r8),3⟩
abbrev i517 : Instr := ⟨.jcc .b (41),2⟩
abbrev i519 : Instr := ⟨.mov .q (.reg .r10) (.reg .rdi),3⟩
abbrev i522 : Instr := ⟨.mov .q (.reg .r11) (.reg .rsi),3⟩
abbrev i525 : Instr := ⟨.mov .q (.reg .rax) (.reg .rcx),3⟩
abbrev i528 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i531 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 8),4⟩
abbrev i535 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rdx),3⟩
abbrev i538 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 8),4⟩
abbrev i542 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r8),3⟩
abbrev i545 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 8),4⟩
abbrev i549 : Instr := ⟨.repstrop .rep .movs .b,2⟩
abbrev i551 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax),3⟩
abbrev i554 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r11),3⟩
abbrev i557 : Instr := ⟨.mov .q (.reg .rdi) (.reg .r10),3⟩
abbrev i3 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rcx }), 3⟩
abbrev i4 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
abbrev i5 : Instr := ⟨.jcc .e (186),6⟩
abbrev i6 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rax, disp := (8) }), 4⟩
abbrev i8 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rcx, disp := (8) }), 4⟩
abbrev i9 : Instr := ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩
abbrev i10 : Instr := ⟨.jcc .e (9),2⟩
abbrev i11 : Instr := ⟨.mov .q (.reg .r9) (.reg .r10), 3⟩
abbrev i12 : Instr := ⟨.imulr .q .r9 (.reg .r11) none, 4⟩
abbrev i13 : Instr := ⟨.jmp (.rel (29)),2⟩
abbrev i14 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rax }), 3⟩
abbrev i15 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
abbrev i16 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
abbrev i17 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
abbrev i18 : Instr := ⟨.jcc .e (15),2⟩
abbrev i19 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rax }), 3⟩
abbrev i20 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .r11), 3⟩
abbrev i21 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11), 3⟩
abbrev i22 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩
abbrev i23 : Instr := ⟨.jmp (.rel (-20)),2⟩
abbrev i626 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}),3⟩
abbrev i629 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r8),3⟩
abbrev i632 : Instr := ⟨.jcc .b (53),2⟩
abbrev i634 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r9),3⟩
abbrev i637 : Instr := ⟨.jcc .b (48),2⟩
abbrev i639 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i642 : Instr := ⟨.mov .q (.mem {base := some .rdx,index := some .rax}) (.reg .r8),4⟩
abbrev i646 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9),3⟩
abbrev i649 : Instr := ⟨.jcc .e (36),2⟩
abbrev i651 : Instr := ⟨.mov .q (.reg .r10) (.reg .rdi),3⟩
abbrev i654 : Instr := ⟨.mov .q (.reg .r11) (.reg .rsi),3⟩
abbrev i657 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi,index := some .rax}),4⟩
abbrev i661 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .r10),3⟩
abbrev i664 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rdx),3⟩
abbrev i667 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r8),3⟩
abbrev i670 : Instr := ⟨.mov .q (.reg .rax) (.reg .rcx),3⟩
abbrev i673 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r9),3⟩
abbrev i676 : Instr := ⟨.repstrop .rep .movs .b,2⟩
abbrev i678 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax),3⟩
abbrev i681 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r11),3⟩
abbrev i684 : Instr := ⟨.mov .q (.reg .rdi) (.reg .r10),3⟩
abbrev i24 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rcx, disp := (16) }), 4⟩
abbrev i25 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rsi), 3⟩
abbrev i26 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rax }), 3⟩
abbrev i27 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rcx, disp := (40) }), 4⟩
abbrev i28 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩
abbrev i29 : Instr := ⟨.jcc .b (66),2⟩
abbrev i30 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rcx, disp := (24) }), 4⟩
abbrev i31 : Instr := ⟨.imulr .q .r10 (.reg .r11) none, 4⟩
abbrev i32 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .r10), 3⟩
abbrev i33 : Instr := ⟨.jcc .b (53),2⟩
abbrev i34 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rcx, disp := (32) }), 4⟩
abbrev i35 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩
abbrev i36 : Instr := ⟨.cmov .b .q .r9 (.reg .rax), 4⟩
abbrev i37 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 7), 4⟩
abbrev i38 : Instr := ⟨.jcc .b (36),2⟩
abbrev i39 : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 3), 4⟩
abbrev i40 : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 3), 4⟩
abbrev i41 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩
abbrev i42 : Instr := ⟨.jcc .b (23),2⟩
abbrev i43 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 48), 4⟩
abbrev i44 : Instr := ⟨.jmp (.rel (-198)),5⟩
abbrev i758 : Instr := ⟨.bin .cmp .q (.mem {base := some .rdx}) (.reg .r8),3⟩
abbrev i761 : Instr := ⟨.jcc .b (3),2⟩
abbrev i46 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i47 : Instr := ⟨.ret, 1⟩
abbrev i766 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i771 : Instr := ⟨.ret,1⟩
abbrev i48 : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
abbrev i49 : Instr := ⟨.ret, 1⟩

def program (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0,i0 d,[0x48,0x8d,0x0d,byte d 0,byte d 1,byte d 2,byte d 3]),
   (7, i1, [0x4c,0x8b,0x1]),
   (10, i2, [0x48,0x83,0xc1,0x8]),
   (14, i514, [0x4c,0x39,0x2]),
   (17, i517, [0x72,0x29]),
   (19, i519, [0x49,0x89,0xfa]),
   (22, i522, [0x49,0x89,0xf3]),
   (25, i525, [0x48,0x89,0xc8]),
   (28, i528, [0x48,0x89,0xfe]),
   (31, i531, [0x48,0x83,0xc6,0x8]),
   (35, i535, [0x48,0x89,0xd7]),
   (38, i538, [0x48,0x83,0xc7,0x8]),
   (42, i542, [0x4c,0x89,0xc1]),
   (45, i545, [0x48,0x83,0xe9,0x8]),
   (49, i549, [0xf3,0xa4]),
   (51, i551, [0x48,0x89,0xc1]),
   (54, i554, [0x4c,0x89,0xde]),
   (57, i557, [0x4c,0x89,0xd7]),
   (60, i3, [0x48,0x8b,0x1]),
   (63, i4, [0x48,0x85,0xc0]),
   (66, i5, [0xf,0x84,0xba,0x0,0x0,0x0]),
   (72, i6, [0x48,0x1,0xf8]),
   (75, i7, [0x4c,0x8b,0x50,0x8]),
   (79, i8, [0x4c,0x8b,0x59,0x8]),
   (83, i9, [0x4d,0x85,0xdb]),
   (86, i10, [0x74,0x9]),
   (88, i11, [0x4d,0x89,0xd1]),
   (91, i12, [0x4d,0xf,0xaf,0xcb]),
   (95, i13, [0xeb,0x1d]),
   (97, i14, [0x48,0x8b,0x0]),
   (100, i15, [0x48,0x1,0xf8]),
   (103, i16, [0x45,0x31,0xc9]),
   (106, i17, [0x4d,0x85,0xd2]),
   (109, i18, [0x74,0xf]),
   (111, i19, [0x4c,0x8b,0x18]),
   (114, i20, [0x4d,0x1,0xd9]),
   (117, i21, [0x4c,0x1,0xd8]),
   (120, i22, [0x49,0x83,0xea,0x1]),
   (124, i23, [0xeb,0xec]),
   (126, i626, [0x48,0x8b,0x2]),
   (129, i629, [0x4c,0x29,0xc0]),
   (132, i632, [0x72,0x35]),
   (134, i634, [0x4c,0x39,0xc8]),
   (137, i637, [0x72,0x30]),
   (139, i639, [0x48,0x8b,0x1]),
   (142, i642, [0x4c,0x89,0x4,0x2]),
   (146, i646, [0x4d,0x85,0xc9]),
   (149, i649, [0x74,0x24]),
   (151, i651, [0x49,0x89,0xfa]),
   (154, i654, [0x49,0x89,0xf3]),
   (157, i657, [0x48,0x8b,0x34,0x7]),
   (161, i661, [0x4c,0x1,0xd6]),
   (164, i664, [0x48,0x89,0xd7]),
   (167, i667, [0x4c,0x1,0xc7]),
   (170, i670, [0x48,0x89,0xc8]),
   (173, i673, [0x4c,0x89,0xc9]),
   (176, i676, [0xf3,0xa4]),
   (178, i678, [0x48,0x89,0xc1]),
   (181, i681, [0x4c,0x89,0xde]),
   (184, i684, [0x4c,0x89,0xd7]),
   (187, i24, [0x48,0x8b,0x41,0x10]),
   (191, i25, [0x48,0x1,0xf0]),
   (194, i26, [0x4c,0x8b,0x10]),
   (197, i27, [0x4c,0x8b,0x59,0x28]),
   (201, i28, [0x4d,0x39,0xd3]),
   (204, i29, [0x72,0x42]),
   (206, i30, [0x4c,0x8b,0x59,0x18]),
   (210, i31, [0x4d,0xf,0xaf,0xd3]),
   (214, i32, [0x4d,0x1,0xd1]),
   (217, i33, [0x72,0x35]),
   (219, i34, [0x48,0x8b,0x41,0x20]),
   (223, i35, [0x49,0x39,0xc1]),
   (226, i36, [0x4c,0xf,0x42,0xc8]),
   (230, i37, [0x49,0x83,0xc1,0x7]),
   (234, i38, [0x72,0x24]),
   (236, i39, [0x49,0xc1,0xe9,0x3]),
   (240, i40, [0x49,0xc1,0xe1,0x3]),
   (244, i41, [0x4d,0x1,0xc8]),
   (247, i42, [0x72,0x17]),
   (249, i43, [0x48,0x83,0xc1,0x30]),
   (253, i44, [0xe9,0x3a,0xff,0xff,0xff]),
   (258, i758, [0x4c,0x39,0x2]),
   (261, i761, [0x72,0x3]),
   (263, i46, [0x31,0xc0]),
   (265, i47, [0xc3]),
   (266, i766, [0xb8,0x1,0x0,0x0,0x0]),
   (271, i771, [0xc3]),
   (272, i48, [0xb8,0x4,0x0,0x0,0x0]),
   (277, i49, [0xc3])]

theorem encodingMatches (d : Val) : (program d).flatMap (·.2.2) = (imageBytes d).data.toList := by rfl

def instrAt (d : Val) (offset : Nat) : Option Instr :=
  ((program d).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (d : Val) : (imageBytes d).size = 278 := by rfl

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes (displacement e a)).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes (displacement e a)) (instrAt (displacement e a)) e.base
  loaded : e.loaded = bytesLoaded (imageBytes (displacement e a)) e.base
  placed : e.base.toNat + 278 ≤ 2^64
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


end Lantern.X86_64.BeaconStateCopy
