import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternProofs.SlotsRoom.Math
import LanternModels.X86_64.lantern_slots_roomImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.SlotsRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SlotsRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev contract := spec
abbrev stepBound (_ : Memory) (a : Args) := budget a

def displacement (e : Env) (a : Args) := addr a.table - (e.base+7)

def byte (d : Val) (j : Nat) := (d >>> (8*j)).toNat.toUInt8

def imageBytes (d : Val) : ByteArray := ⟨(((lantern_slots_room.bytes0.data.set!
  3 (byte d 0)).set! 4 (byte d 1)).set! 5 (byte d 2)).set! 6 (byte d 3)⟩

abbrev i0 (d : Val) : Instr := ⟨.lea .q .r10 { ripRel := true, disp := d }, 7⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdx}),3⟩
abbrev i10 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i13 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rax),3⟩
abbrev i16 : Instr := ⟨.jcc .b (237),6⟩
abbrev i22 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}),3⟩
abbrev i25 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i29 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10}),3⟩
abbrev i32 : Instr := ⟨.mov .q (.reg .r11) (.reg .rsi),3⟩
abbrev i35 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx),3⟩
abbrev i38 : Instr := ⟨.shift .shr .q (.reg .r11) .cl,3⟩
abbrev i41 : Instr := ⟨.shift .shr .q (.reg .rax) .cl,3⟩
abbrev i44 : Instr := ⟨.bin .sub .q (.reg .r11) (.reg .rax),3⟩
abbrev i47 : Instr := ⟨.jcc .ae (3),2⟩
abbrev i49 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11),3⟩
abbrev i52 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 8}),4⟩
abbrev i56 : Instr := ⟨.shift .shr .q (.reg .rsi) .cl,3⟩
abbrev i59 : Instr := ⟨.shift .shr .q (.reg .rdx) .cl,3⟩
abbrev i62 : Instr := ⟨.bin .sub .q (.reg .rsi) (.reg .rdx),3⟩
abbrev i65 : Instr := ⟨.jcc .ae (2),2⟩
abbrev i67 : Instr := ⟨.bin .xor .d (.reg .rsi) (.reg .rsi),2⟩
abbrev i69 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 16),4⟩
abbrev i73 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10}),3⟩
abbrev i76 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
abbrev i79 : Instr := ⟨.jcc .e (69),2⟩
abbrev i81 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r10, disp := 32}),4⟩
abbrev i85 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rsi),3⟩
abbrev i88 : Instr := ⟨.jcc .b (165),6⟩
abbrev i94 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 8}),4⟩
abbrev i98 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i101 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}),3⟩
abbrev i104 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i107 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx}),3⟩
abbrev i110 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rdx),3⟩
abbrev i113 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i117 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 16}),4⟩
abbrev i121 : Instr := ⟨.imulr .q .rdx (.reg .rcx) none,4⟩
abbrev i125 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rdx),3⟩
abbrev i128 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 24}),4⟩
abbrev i132 : Instr := ⟨.imulr .q .rcx (.reg .rsi) none,4⟩
abbrev i136 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩
abbrev i139 : Instr := ⟨.jcc .b (118),2⟩
abbrev i141 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r11),3⟩
abbrev i144 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 40),4⟩
abbrev i148 : Instr := ⟨.jmp (.rel (-77)),2⟩
abbrev i150 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 8}),4⟩
abbrev i154 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i157 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}),3⟩
abbrev i160 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r10, disp := 16}),4⟩
abbrev i164 : Instr := ⟨.imulr .q .rax (.reg .r11) none,4⟩
abbrev i168 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx),3⟩
abbrev i171 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 24}),4⟩
abbrev i175 : Instr := ⟨.imulr .q .rax (.reg .rcx) none,4⟩
abbrev i179 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 32}),4⟩
abbrev i183 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx),3⟩
abbrev i186 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rax),3⟩
abbrev i189 : Instr := ⟨.jcc .b (68),2⟩
abbrev i191 : Instr := ⟨.bin .test .q (.reg .r11) (.reg .r11),3⟩
abbrev i194 : Instr := ⟨.jcc .e (57),2⟩
abbrev i196 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 40}),4⟩
abbrev i200 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
abbrev i203 : Instr := ⟨.jcc .e (48),2⟩
abbrev i205 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i208 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx}),3⟩
abbrev i211 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rcx, disp := 16}),4⟩
abbrev i215 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 24}),4⟩
abbrev i219 : Instr := ⟨.mov .q (.reg .r9) (.reg .rsi),3⟩
abbrev i222 : Instr := ⟨.bin .sub .q (.reg .r9) (.reg .rdx),3⟩
abbrev i225 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i228 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i231 : Instr := ⟨.jcc .e (20),2⟩
abbrev i233 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}),3⟩
abbrev i236 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rcx),3⟩
abbrev i239 : Instr := ⟨.jcc .b (18),2⟩
abbrev i241 : Instr := ⟨.bin .sub .q (.reg .r9) (.reg .rcx),3⟩
abbrev i244 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rcx),3⟩
abbrev i247 : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 1),4⟩
abbrev i251 : Instr := ⟨.jmp (.rel (-25)),2⟩
abbrev i253 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .r11),3⟩
abbrev i256 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i258 : Instr := ⟨.ret,1⟩
abbrev i259 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i264 : Instr := ⟨.ret,1⟩

def program (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0,i0 d,[0x4c,0x8d,0x15,byte d 0,byte d 1,byte d 2,byte d 3]),
   (7, i7, [0x4c,0x8b,0xa]),
   (10, i10, [0x48,0x8b,0x1]),
   (13, i13, [0x49,0x39,0xc1]),
   (16, i16, [0xf,0x82,0xed,0x0,0x0,0x0]),
   (22, i22, [0x48,0x8b,0x36]),
   (25, i25, [0x48,0x8b,0x57,0x30]),
   (29, i29, [0x49,0x8b,0xa]),
   (32, i32, [0x49,0x89,0xf3]),
   (35, i35, [0x48,0x89,0xd0]),
   (38, i38, [0x49,0xd3,0xeb]),
   (41, i41, [0x48,0xd3,0xe8]),
   (44, i44, [0x49,0x29,0xc3]),
   (47, i47, [0x73,0x3]),
   (49, i49, [0x45,0x31,0xdb]),
   (52, i52, [0x49,0x8b,0x4a,0x8]),
   (56, i56, [0x48,0xd3,0xee]),
   (59, i59, [0x48,0xd3,0xea]),
   (62, i62, [0x48,0x29,0xd6]),
   (65, i65, [0x73,0x2]),
   (67, i67, [0x31,0xf6]),
   (69, i69, [0x49,0x83,0xc2,0x10]),
   (73, i73, [0x49,0x8b,0xa]),
   (76, i76, [0x48,0x85,0xc9]),
   (79, i79, [0x74,0x45]),
   (81, i81, [0x49,0x8b,0x42,0x20]),
   (85, i85, [0x48,0x39,0xf0]),
   (88, i88, [0xf,0x82,0xa5,0x0,0x0,0x0]),
   (94, i94, [0x49,0x8b,0x52,0x8]),
   (98, i98, [0x48,0x1,0xfa]),
   (101, i101, [0x48,0x8b,0x2]),
   (104, i104, [0x48,0x1,0xf9]),
   (107, i107, [0x48,0x8b,0x11]),
   (110, i110, [0x48,0x29,0xd0]),
   (113, i113, [0x48,0x8b,0x51,0x8]),
   (117, i117, [0x49,0x8b,0x4a,0x10]),
   (121, i121, [0x48,0xf,0xaf,0xd1]),
   (125, i125, [0x48,0x29,0xd0]),
   (128, i128, [0x49,0x8b,0x4a,0x18]),
   (132, i132, [0x48,0xf,0xaf,0xce]),
   (136, i136, [0x48,0x39,0xc8]),
   (139, i139, [0x72,0x76]),
   (141, i141, [0x4c,0x89,0xde]),
   (144, i144, [0x49,0x83,0xc2,0x28]),
   (148, i148, [0xeb,0xb3]),
   (150, i150, [0x49,0x8b,0x4a,0x8]),
   (154, i154, [0x48,0x1,0xf9]),
   (157, i157, [0x48,0x8b,0x9]),
   (160, i160, [0x49,0x8b,0x42,0x10]),
   (164, i164, [0x49,0xf,0xaf,0xc3]),
   (168, i168, [0x48,0x1,0xc8]),
   (171, i171, [0x49,0x8b,0x4a,0x18]),
   (175, i175, [0x48,0xf,0xaf,0xc1]),
   (179, i179, [0x49,0x8b,0x4a,0x20]),
   (183, i183, [0x48,0x1,0xc8]),
   (186, i186, [0x49,0x39,0xc1]),
   (189, i189, [0x72,0x44]),
   (191, i191, [0x4d,0x85,0xdb]),
   (194, i194, [0x74,0x39]),
   (196, i196, [0x49,0x8b,0x4a,0x28]),
   (200, i200, [0x48,0x85,0xc9]),
   (203, i203, [0x74,0x30]),
   (205, i205, [0x48,0x1,0xf9]),
   (208, i208, [0x48,0x8b,0x11]),
   (211, i211, [0x48,0x8b,0x71,0x10]),
   (215, i215, [0x48,0x8b,0x41,0x18]),
   (219, i219, [0x49,0x89,0xf1]),
   (222, i222, [0x49,0x29,0xd1]),
   (225, i225, [0x48,0x1,0xfe]),
   (228, i228, [0x48,0x85,0xc0]),
   (231, i231, [0x74,0x14]),
   (233, i233, [0x48,0x8b,0xe]),
   (236, i236, [0x49,0x39,0xc9]),
   (239, i239, [0x72,0x12]),
   (241, i241, [0x49,0x29,0xc9]),
   (244, i244, [0x48,0x1,0xce]),
   (247, i247, [0x48,0x83,0xe8,0x1]),
   (251, i251, [0xeb,0xe7]),
   (253, i253, [0x4d,0x89,0x18]),
   (256, i256, [0x31,0xc0]),
   (258, i258, [0xc3]),
   (259, i259, [0xb8,0x1,0x0,0x0,0x0]),
   (264, i264, [0xc3])]

theorem encodingMatches (d : Val) : (program d).flatMap (·.2.2) = (imageBytes d).data.toList := by rfl

def instrAt (d : Val) (offset : Nat) : Option Instr :=
  ((program d).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (d : Val) : (imageBytes d).size = 265 := by rfl

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes (displacement e a)).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes (displacement e a)) (instrAt (displacement e a)) e.base
  loaded : e.loaded = bytesLoaded (imageBytes (displacement e a)) e.base
  placed : e.base.toNat + 265 ≤ 2^64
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


end Lantern.X86_64.SlotsRoom
