import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternProofs.StateCopySize
import LanternModels.X86_64.lantern_beacon_state_copy_sizeImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.StateCopySize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCopySize Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev contract := spec
abbrev stepBound (_ : Memory) (a : Args) := budget a

def displacement (e : Env) (a : Args) := addr a.table - (e.base+7)

def byte (d : Val) (j : Nat) := (d >>> (8*j)).toNat.toUInt8

def imageBytes (d : Val) : ByteArray := ⟨(((lantern_beacon_state_copy_size.bytes0.data.set!
  3 (byte d 0)).set! 4 (byte d 1)).set! 5 (byte d 2)).set! 6 (byte d 3)⟩

abbrev i0 (d : Val) : Instr := ⟨.lea .q .rcx { ripRel := true, disp := d }, 7⟩
abbrev i1 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rcx }), 3⟩
abbrev i2 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩
abbrev i3 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rcx }), 3⟩
abbrev i4 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
abbrev i5 : Instr := ⟨.jcc .e (125), 2⟩
abbrev i6 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rax, disp := (8) }), 4⟩
abbrev i8 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rcx, disp := (8) }), 4⟩
abbrev i9 : Instr := ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩
abbrev i10 : Instr := ⟨.jcc .e (9), 2⟩
abbrev i11 : Instr := ⟨.mov .q (.reg .r9) (.reg .r10), 3⟩
abbrev i12 : Instr := ⟨.imulr .q .r9 (.reg .r11) none, 4⟩
abbrev i13 : Instr := ⟨.jmp (.rel (29)), 2⟩
abbrev i14 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rax }), 3⟩
abbrev i15 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
abbrev i16 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
abbrev i17 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
abbrev i18 : Instr := ⟨.jcc .e (15), 2⟩
abbrev i19 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rax }), 3⟩
abbrev i20 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .r11), 3⟩
abbrev i21 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11), 3⟩
abbrev i22 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩
abbrev i23 : Instr := ⟨.jmp (.rel (-20)), 2⟩
abbrev i24 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rcx, disp := (16) }), 4⟩
abbrev i25 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rsi), 3⟩
abbrev i26 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rax }), 3⟩
abbrev i27 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rcx, disp := (40) }), 4⟩
abbrev i28 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩
abbrev i29 : Instr := ⟨.jcc .b (58), 2⟩
abbrev i30 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rcx, disp := (24) }), 4⟩
abbrev i31 : Instr := ⟨.imulr .q .r10 (.reg .r11) none, 4⟩
abbrev i32 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .r10), 3⟩
abbrev i33 : Instr := ⟨.jcc .b (45), 2⟩
abbrev i34 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rcx, disp := (32) }), 4⟩
abbrev i35 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩
abbrev i36 : Instr := ⟨.cmov .b .q .r9 (.reg .rax), 4⟩
abbrev i37 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 7), 4⟩
abbrev i38 : Instr := ⟨.jcc .b (28), 2⟩
abbrev i39 : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 3), 4⟩
abbrev i40 : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 3), 4⟩
abbrev i41 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩
abbrev i42 : Instr := ⟨.jcc .b (15), 2⟩
abbrev i43 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 48), 4⟩
abbrev i44 : Instr := ⟨.jmp (.rel (-133)), 5⟩
abbrev i45 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .r8), 3⟩
abbrev i46 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i47 : Instr := ⟨.ret, 1⟩
abbrev i48 : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
abbrev i49 : Instr := ⟨.ret, 1⟩

def program (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0,i0 d,[0x48,0x8d,0x0d,byte d 0,byte d 1,byte d 2,byte d 3]),
   (7, i1, [0x4c, 0x8b, 0x01]),
   (10, i2, [0x48, 0x83, 0xc1, 0x08]),
   (14, i3, [0x48, 0x8b, 0x01]),
   (17, i4, [0x48, 0x85, 0xc0]),
   (20, i5, [0x74, 0x7d]),
   (22, i6, [0x48, 0x01, 0xf8]),
   (25, i7, [0x4c, 0x8b, 0x50, 0x08]),
   (29, i8, [0x4c, 0x8b, 0x59, 0x08]),
   (33, i9, [0x4d, 0x85, 0xdb]),
   (36, i10, [0x74, 0x09]),
   (38, i11, [0x4d, 0x89, 0xd1]),
   (41, i12, [0x4d, 0x0f, 0xaf, 0xcb]),
   (45, i13, [0xeb, 0x1d]),
   (47, i14, [0x48, 0x8b, 0x00]),
   (50, i15, [0x48, 0x01, 0xf8]),
   (53, i16, [0x45, 0x31, 0xc9]),
   (56, i17, [0x4d, 0x85, 0xd2]),
   (59, i18, [0x74, 0x0f]),
   (61, i19, [0x4c, 0x8b, 0x18]),
   (64, i20, [0x4d, 0x01, 0xd9]),
   (67, i21, [0x4c, 0x01, 0xd8]),
   (70, i22, [0x49, 0x83, 0xea, 0x01]),
   (74, i23, [0xeb, 0xec]),
   (76, i24, [0x48, 0x8b, 0x41, 0x10]),
   (80, i25, [0x48, 0x01, 0xf0]),
   (83, i26, [0x4c, 0x8b, 0x10]),
   (86, i27, [0x4c, 0x8b, 0x59, 0x28]),
   (90, i28, [0x4d, 0x39, 0xd3]),
   (93, i29, [0x72, 0x3a]),
   (95, i30, [0x4c, 0x8b, 0x59, 0x18]),
   (99, i31, [0x4d, 0x0f, 0xaf, 0xd3]),
   (103, i32, [0x4d, 0x01, 0xd1]),
   (106, i33, [0x72, 0x2d]),
   (108, i34, [0x48, 0x8b, 0x41, 0x20]),
   (112, i35, [0x49, 0x39, 0xc1]),
   (115, i36, [0x4c, 0x0f, 0x42, 0xc8]),
   (119, i37, [0x49, 0x83, 0xc1, 0x07]),
   (123, i38, [0x72, 0x1c]),
   (125, i39, [0x49, 0xc1, 0xe9, 0x03]),
   (129, i40, [0x49, 0xc1, 0xe1, 0x03]),
   (133, i41, [0x4d, 0x01, 0xc8]),
   (136, i42, [0x72, 0x0f]),
   (138, i43, [0x48, 0x83, 0xc1, 0x30]),
   (142, i44, [0xe9, 0x7b, 0xff, 0xff, 0xff]),
   (147, i45, [0x4c, 0x89, 0x02]),
   (150, i46, [0x31, 0xc0]),
   (152, i47, [0xc3]),
   (153, i48, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (158, i49, [0xc3])]

theorem encodingMatches (d : Val) : (program d).flatMap (·.2.2) = (imageBytes d).data.toList := by rfl

def instrAt (d : Val) (offset : Nat) : Option Instr :=
  ((program d).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (d : Val) : (imageBytes d).size = 159 := by rfl

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes (displacement e a)).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes (displacement e a)) (instrAt (displacement e a)) e.base
  loaded : e.loaded = bytesLoaded (imageBytes (displacement e a)) e.base
  placed : e.base.toNat + 159 ≤ 2^64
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


end Lantern.X86_64.StateCopySize
