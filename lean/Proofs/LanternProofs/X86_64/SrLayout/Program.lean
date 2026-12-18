import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternProofs.SrLayout
import LanternModels.X86_64.lantern_sr_layoutImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.SrLayout

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SrLayout Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev contract := spec
abbrev imageBytes := lantern_sr_layout.bytes0
abbrev stepBound (_ : Memory) (a : Args) := budget a

abbrev i0 : Instr := ⟨.push .q (.reg .rbx), 1⟩
abbrev i1 : Instr := ⟨.push .q (.reg .rbp), 1⟩
abbrev i2 : Instr := ⟨.push .q (.reg .r12), 2⟩
abbrev i3 : Instr := ⟨.push .q (.reg .r13), 2⟩
abbrev i4 : Instr := ⟨.push .q (.reg .r14), 2⟩
abbrev i5 : Instr := ⟨.push .q (.reg .r15), 2⟩
abbrev i6 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .rbx) (.mem { base := some .rdi }), 3⟩
abbrev i8 : Instr := ⟨.mov .q (.reg .rbp) (.reg .rcx), 3⟩
abbrev i9 : Instr := ⟨.mov .q (.reg .r15) (.reg .rdx), 3⟩
abbrev i10 : Instr := ⟨.mov .q (.reg .r13) (.mem { base := some .rsi }), 3⟩
abbrev i11 : Instr := ⟨.lea .q .r14 { base := some .rsi, index := some .r13 }, 4⟩
abbrev i12 : Instr := ⟨.lea .q .r12 { base := some .rsi, disp := (24) }, 4⟩
abbrev i13 : Instr := ⟨.lea .q .r9 { base := some .rcx, disp := (-24) }, 4⟩
abbrev i14 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r12, disp := (16) }), 5⟩
abbrev i15 : Instr := ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩
abbrev i16 : Instr := ⟨.jcc .ne (15), 2⟩
abbrev i17 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r12 }), 4⟩
abbrev i18 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩
abbrev i19 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .r12, disp := (8) }), 5⟩
abbrev i20 : Instr := ⟨.shift .shr .q (.reg .rdi) .cl, 3⟩
abbrev i21 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .r12, disp := (32) }), 5⟩
abbrev i22 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i23 : Instr := ⟨.bin .sub .q (.reg .rdi) (.reg .rcx), 3⟩
abbrev i24 : Instr := ⟨.cmov .b .q .rdi (.reg .rax), 4⟩
abbrev i25 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .r12, disp := (40) }), 5⟩
abbrev i26 : Instr := ⟨.bin .cmp .q (.reg .rdi) (.reg .rcx), 3⟩
abbrev i27 : Instr := ⟨.cmov .a .q .rdi (.reg .rcx), 4⟩
abbrev i28 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .r12, disp := (24) }), 5⟩
abbrev i29 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩
abbrev i30 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
abbrev i31 : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
abbrev i32 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rcx), 3⟩
abbrev i33 : Instr := ⟨.lea .q .rax { base := some .rcx, disp := (63) }, 4⟩
abbrev i34 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 6), 4⟩
abbrev i35 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩
abbrev i36 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩
abbrev i37 : Instr := ⟨.jcc .be (9), 2⟩
abbrev i38 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩
abbrev i39 : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 1), 3⟩
abbrev i40 : Instr := ⟨.jmp (.rel (-29)), 2⟩
abbrev i41 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩
abbrev i42 : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 5), 4⟩
abbrev i43 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .r13), 3⟩
abbrev i44 : Instr := ⟨.lea .q .r13 { base := some .rdx, index := some .r8, scale := .s8 }, 4⟩
abbrev i45 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i46 : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
abbrev i47 : Instr := ⟨.jcc .e (13), 2⟩
abbrev i48 : Instr := ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
abbrev i49 : Instr := ⟨.mov .q (.reg .r10) (.reg .rdi), 3⟩
abbrev i50 : Instr := ⟨.imulr .q .r10 (.reg .rsi) none, 4⟩
abbrev i51 : Instr := ⟨.bin .add .q (.reg .r13) (.reg .r10), 3⟩
abbrev i52 : Instr := ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩
abbrev i53 : Instr := ⟨.jcc .e (58), 2⟩
abbrev i54 : Instr := ⟨.mov .q (.mem { base := some .rbp }) (.reg .rdi), 4⟩
abbrev i55 : Instr := ⟨.mov .q (.mem { base := some .rbp, disp := (8) }) (.imm 0), 8⟩
abbrev i56 : Instr := ⟨.mov .q (.mem { base := some .rbp, disp := (16) }) (.reg .rcx), 4⟩
abbrev i57 : Instr := ⟨.mov .q (.mem { base := some .rbp, disp := (24) }) (.reg .rdx), 4⟩
abbrev i58 : Instr := ⟨.mov .q (.mem { base := some .rbp, disp := (32) }) (.reg .rax), 4⟩
abbrev i59 : Instr := ⟨.mov .q (.mem { base := some .rbp, disp := (40) }) (.reg .rsi), 4⟩
abbrev i60 : Instr := ⟨.bin .add .q (.reg .rbp) (.imm 48), 4⟩
abbrev i61 : Instr := ⟨.lea .q .rax { base := some .r9, index := some .rdx }, 4⟩
abbrev i62 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
abbrev i63 : Instr := ⟨.jcc .e (17), 2⟩
abbrev i64 : Instr := ⟨.mov .q (.mem { base := some .rax }) (.imm 0), 7⟩
abbrev i65 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 8), 4⟩
abbrev i66 : Instr := ⟨.bin .sub .q (.reg .r8) (.imm 1), 4⟩
abbrev i67 : Instr := ⟨.jmp (.rel (-22)), 2⟩
abbrev i68 : Instr := ⟨.bin .add .q (.reg .r12) (.imm 48), 4⟩
abbrev i69 : Instr := ⟨.bin .cmp .q (.reg .r12) (.reg .r14), 3⟩
abbrev i70 : Instr := ⟨.jcc .ne (-203), 6⟩
abbrev i71 : Instr := ⟨.mov .q (.mem { base := some .r15 }) (.reg .r13), 3⟩
abbrev i72 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i73 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
abbrev i74 : Instr := ⟨.pop .q (.reg .r15), 2⟩
abbrev i75 : Instr := ⟨.pop .q (.reg .r14), 2⟩
abbrev i76 : Instr := ⟨.pop .q (.reg .r13), 2⟩
abbrev i77 : Instr := ⟨.pop .q (.reg .r12), 2⟩
abbrev i78 : Instr := ⟨.pop .q (.reg .rbp), 1⟩
abbrev i79 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
abbrev i80 : Instr := ⟨.ret, 1⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x53]),
   (1, i1, [0x55]),
   (2, i2, [0x41, 0x54]),
   (4, i3, [0x41, 0x55]),
   (6, i4, [0x41, 0x56]),
   (8, i5, [0x41, 0x57]),
   (10, i6, [0x48, 0x83, 0xec, 0x28]),
   (14, i7, [0x48, 0x8b, 0x1f]),
   (17, i8, [0x48, 0x89, 0xcd]),
   (20, i9, [0x49, 0x89, 0xd7]),
   (23, i10, [0x4c, 0x8b, 0x2e]),
   (26, i11, [0x4e, 0x8d, 0x34, 0x2e]),
   (30, i12, [0x4c, 0x8d, 0x66, 0x18]),
   (34, i13, [0x4c, 0x8d, 0x49, 0xe8]),
   (38, i14, [0x49, 0x8b, 0x7c, 0x24, 0x10]),
   (43, i15, [0x48, 0x85, 0xff]),
   (46, i16, [0x75, 0x0f]),
   (48, i17, [0x49, 0x8b, 0x3c, 0x24]),
   (52, i18, [0x48, 0x01, 0xdf]),
   (55, i19, [0x49, 0x8b, 0x4c, 0x24, 0x08]),
   (60, i20, [0x48, 0xd3, 0xef]),
   (63, i21, [0x49, 0x8b, 0x4c, 0x24, 0x20]),
   (68, i22, [0x31, 0xc0]),
   (70, i23, [0x48, 0x29, 0xcf]),
   (73, i24, [0x48, 0x0f, 0x42, 0xf8]),
   (77, i25, [0x49, 0x8b, 0x4c, 0x24, 0x28]),
   (82, i26, [0x48, 0x39, 0xcf]),
   (85, i27, [0x48, 0x0f, 0x47, 0xf9]),
   (89, i28, [0x49, 0x8b, 0x74, 0x24, 0x18]),
   (94, i29, [0x48, 0x89, 0xf9]),
   (97, i30, [0x31, 0xd2]),
   (99, i31, [0x45, 0x31, 0xc0]),
   (102, i32, [0x48, 0x01, 0xca]),
   (105, i33, [0x48, 0x8d, 0x41, 0x3f]),
   (109, i34, [0x48, 0xc1, 0xe8, 0x06]),
   (113, i35, [0x49, 0x01, 0xc0]),
   (116, i36, [0x48, 0x83, 0xf9, 0x01]),
   (120, i37, [0x76, 0x09]),
   (122, i38, [0x48, 0x83, 0xc1, 0x01]),
   (126, i39, [0x48, 0xd1, 0xe9]),
   (129, i40, [0xeb, 0xe3]),
   (131, i41, [0x4c, 0x89, 0xe9]),
   (134, i42, [0x48, 0xc1, 0xe2, 0x05]),
   (138, i43, [0x4c, 0x01, 0xea]),
   (141, i44, [0x4e, 0x8d, 0x2c, 0xc2]),
   (145, i45, [0x31, 0xc0]),
   (147, i46, [0x48, 0x85, 0xf6]),
   (150, i47, [0x74, 0x0d]),
   (152, i48, [0x4c, 0x89, 0xe8]),
   (155, i49, [0x49, 0x89, 0xfa]),
   (158, i50, [0x4c, 0x0f, 0xaf, 0xd6]),
   (162, i51, [0x4d, 0x01, 0xd5]),
   (165, i52, [0x48, 0x85, 0xed]),
   (168, i53, [0x74, 0x3a]),
   (170, i54, [0x48, 0x89, 0x7d, 0x00]),
   (174, i55, [0x48, 0xc7, 0x45, 0x08, 0x00, 0x00, 0x00, 0x00]),
   (182, i56, [0x48, 0x89, 0x4d, 0x10]),
   (186, i57, [0x48, 0x89, 0x55, 0x18]),
   (190, i58, [0x48, 0x89, 0x45, 0x20]),
   (194, i59, [0x48, 0x89, 0x75, 0x28]),
   (198, i60, [0x48, 0x83, 0xc5, 0x30]),
   (202, i61, [0x49, 0x8d, 0x04, 0x11]),
   (206, i62, [0x4d, 0x85, 0xc0]),
   (209, i63, [0x74, 0x11]),
   (211, i64, [0x48, 0xc7, 0x00, 0x00, 0x00, 0x00, 0x00]),
   (218, i65, [0x48, 0x83, 0xc0, 0x08]),
   (222, i66, [0x49, 0x83, 0xe8, 0x01]),
   (226, i67, [0xeb, 0xea]),
   (228, i68, [0x49, 0x83, 0xc4, 0x30]),
   (232, i69, [0x4d, 0x39, 0xf4]),
   (235, i70, [0x0f, 0x85, 0x35, 0xff, 0xff, 0xff]),
   (241, i71, [0x4d, 0x89, 0x2f]),
   (244, i72, [0x31, 0xc0]),
   (246, i73, [0x48, 0x83, 0xc4, 0x28]),
   (250, i74, [0x41, 0x5f]),
   (252, i75, [0x41, 0x5e]),
   (254, i76, [0x41, 0x5d]),
   (256, i77, [0x41, 0x5c]),
   (258, i78, [0x5d]),
   (259, i79, [0x5b]),
   (260, i80, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

theorem bodySize : (imageBytes).size = 261 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes).size
  bound : e.bound = 96
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes) (instrAt) e.base
  loaded : e.loaded = bytesLoaded (imageBytes) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic


end Lantern.X86_64.SrLayout
