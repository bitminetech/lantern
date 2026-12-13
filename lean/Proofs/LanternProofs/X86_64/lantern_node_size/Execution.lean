import LanternProofs.NodeSize.Arithmetic
import LanternModels.X86_64.lantern_node_sizeImage
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

abbrev load (dest : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.reg dest) (.mem { base := some .rdi, disp := addr off }), len⟩

abbrev mov32 (dest : GPR) (value : Nat) : Instr :=
  ⟨.mov .d (.reg dest) (.imm (addr value)), 5⟩

abbrev mov64 (dest : GPR) (value : Nat) : Instr :=
  ⟨.mov .q (.reg dest) (.imm (addr value)), 7⟩

abbrev copy (dest src : GPR) : Instr :=
  ⟨.mov .q (.reg dest) (.reg src), 3⟩

abbrev shift (op : ShiftKind) (reg : GPR) (amount : BitVec 8) : Instr :=
  ⟨.shift op .q (.reg reg) (.imm8 amount), 4⟩

abbrev binary (op : BinKind) (dest src : GPR) : Instr :=
  ⟨.bin op .q (.reg dest) (.reg src), 3⟩

abbrev imm (op : BinKind) (dest : GPR) (arg : Val) : Instr :=
  ⟨.bin op .q (.reg dest) (.imm arg), 4⟩

abbrev mulInst : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
abbrev decrementEA : Ea := { base := some .rax, disp := 0xffffffffffffffff#64 }
abbrev decrement : Instr := ⟨.lea .q .rcx decrementEA, 4⟩
abbrev store : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .r8), 3⟩
abbrev success : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev retInst : Instr := ⟨.ret, 1⟩

/-- The complete linked body. Relative operands are signed displacements
from the end of the instruction, including the rel8 and rel32 branches. -/
def program : List (Nat × Instr × List UInt8) :=
  [(0, load .rcx 40 4, [0x48, 0x8b, 0x4f, 0x28]),
   (4, copy .rax .rcx, [0x48, 0x89, 0xc8]),
   (7, shift .shr .rax 32, [0x48, 0xc1, 0xe8, 0x20]),
   (11, ⟨.jcc .ne 485, 6⟩, [0x0f, 0x85, 0xe5, 0x01, 0x00, 0x00]),
   (17, imm .add .rcx 95, [0x48, 0x83, 0xc1, 0x5f]),
   (21, imm .and .rcx (-8), [0x48, 0x83, 0xe1, 0xf8]),
   (25, load .rax 32 4, [0x48, 0x8b, 0x47, 0x20]),
   (29, mulInst, [0x48, 0xf7, 0xe1]),
   (32, ⟨.jcc .b 464, 6⟩, [0x0f, 0x82, 0xd0, 0x01, 0x00, 0x00]),
   (38, copy .r8 .rax, [0x49, 0x89, 0xc0]),
   (41, load .rcx 144 7, [0x48, 0x8b, 0x8f, 0x90, 0x00, 0x00, 0x00]),
   (48, copy .rax .rcx, [0x48, 0x89, 0xc8]),
   (51, shift .shr .rax 32, [0x48, 0xc1, 0xe8, 0x20]),
   (55, ⟨.jcc .ne 441, 6⟩, [0x0f, 0x85, 0xb9, 0x01, 0x00, 0x00]),
   (61, imm .add .rcx 39, [0x48, 0x83, 0xc1, 0x27]),
   (65, imm .and .rcx (-8), [0x48, 0x83, 0xe1, 0xf8]),
   (69, load .rax 136 7, [0x48, 0x8b, 0x87, 0x88, 0x00, 0x00, 0x00]),
   (76, mulInst, [0x48, 0xf7, 0xe1]),
   (79, ⟨.jcc .b 417, 6⟩, [0x0f, 0x82, 0xa1, 0x01, 0x00, 0x00]),
   (85, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (88, ⟨.jcc .b 408, 6⟩, [0x0f, 0x82, 0x98, 0x01, 0x00, 0x00]),
   (94, load .rax 0 3, [0x48, 0x8b, 0x07]),
   (97, mov32 .rcx 248, [0xb9, 0xf8, 0x00, 0x00, 0x00]),
   (102, mulInst, [0x48, 0xf7, 0xe1]),
   (105, ⟨.jcc .b 391, 6⟩, [0x0f, 0x82, 0x87, 0x01, 0x00, 0x00]),
   (111, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (114, ⟨.jcc .b 382, 6⟩, [0x0f, 0x82, 0x7e, 0x01, 0x00, 0x00]),
   (120, load .rax 8 4, [0x48, 0x8b, 0x47, 0x08]),
   (124, mov32 .rcx 48, [0xb9, 0x30, 0x00, 0x00, 0x00]),
   (129, mulInst, [0x48, 0xf7, 0xe1]),
   (132, ⟨.jcc .b 364, 6⟩, [0x0f, 0x82, 0x6c, 0x01, 0x00, 0x00]),
   (138, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (141, ⟨.jcc .b 355, 6⟩, [0x0f, 0x82, 0x63, 0x01, 0x00, 0x00]),
   (147, load .rax 16 4, [0x48, 0x8b, 0x47, 0x10]),
   (151, mov32 .rcx 96, [0xb9, 0x60, 0x00, 0x00, 0x00]),
   (156, mulInst, [0x48, 0xf7, 0xe1]),
   (159, ⟨.jcc .b 337, 6⟩, [0x0f, 0x82, 0x51, 0x01, 0x00, 0x00]),
   (165, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (168, ⟨.jcc .b 328, 6⟩, [0x0f, 0x82, 0x48, 0x01, 0x00, 0x00]),
   (174, load .rax 24 4, [0x48, 0x8b, 0x47, 0x18]),
   (178, mov32 .rcx 240, [0xb9, 0xf0, 0x00, 0x00, 0x00]),
   (183, mulInst, [0x48, 0xf7, 0xe1]),
   (186, ⟨.jcc .b 310, 6⟩, [0x0f, 0x82, 0x36, 0x01, 0x00, 0x00]),
   (192, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (195, ⟨.jcc .b 301, 6⟩, [0x0f, 0x82, 0x2d, 0x01, 0x00, 0x00]),
   (201, load .rax 56 4, [0x48, 0x8b, 0x47, 0x38]),
   (205, mov32 .rcx 96, [0xb9, 0x60, 0x00, 0x00, 0x00]),
   (210, mulInst, [0x48, 0xf7, 0xe1]),
   (213, ⟨.jcc .b 283, 6⟩, [0x0f, 0x82, 0x1b, 0x01, 0x00, 0x00]),
   (219, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (222, ⟨.jcc .b 274, 6⟩, [0x0f, 0x82, 0x12, 0x01, 0x00, 0x00]),
   (228, load .rax 64 4, [0x48, 0x8b, 0x47, 0x40]),
   (232, mov32 .rcx 72, [0xb9, 0x48, 0x00, 0x00, 0x00]),
   (237, mulInst, [0x48, 0xf7, 0xe1]),
   (240, ⟨.jcc .b 256, 6⟩, [0x0f, 0x82, 0x00, 0x01, 0x00, 0x00]),
   (246, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (249, ⟨.jcc .b 247, 6⟩, [0x0f, 0x82, 0xf7, 0x00, 0x00, 0x00]),
   (255, load .rax 96 4, [0x48, 0x8b, 0x47, 0x60]),
   (259, mov32 .rcx 720, [0xb9, 0xd0, 0x02, 0x00, 0x00]),
   (264, mulInst, [0x48, 0xf7, 0xe1]),
   (267, ⟨.jcc .b 229, 6⟩, [0x0f, 0x82, 0xe5, 0x00, 0x00, 0x00]),
   (273, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (276, ⟨.jcc .b 220, 6⟩, [0x0f, 0x82, 0xdc, 0x00, 0x00, 0x00]),
   (282, load .rax 104 4, [0x48, 0x8b, 0x47, 0x68]),
   (286, mov32 .rcx 96, [0xb9, 0x60, 0x00, 0x00, 0x00]),
   (291, mulInst, [0x48, 0xf7, 0xe1]),
   (294, ⟨.jcc .b 202, 6⟩, [0x0f, 0x82, 0xca, 0x00, 0x00, 0x00]),
   (300, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (303, ⟨.jcc .b 193, 6⟩, [0x0f, 0x82, 0xc1, 0x00, 0x00, 0x00]),
   (309, load .rax 112 4, [0x48, 0x8b, 0x47, 0x70]),
   (313, mov32 .rcx 136, [0xb9, 0x88, 0x00, 0x00, 0x00]),
   (318, mulInst, [0x48, 0xf7, 0xe1]),
   (321, ⟨.jcc .b 175, 6⟩, [0x0f, 0x82, 0xaf, 0x00, 0x00, 0x00]),
   (327, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (330, ⟨.jcc .b 166, 6⟩, [0x0f, 0x82, 0xa6, 0x00, 0x00, 0x00]),
   (336, load .rax 120 4, [0x48, 0x8b, 0x47, 0x78]),
   (340, mov32 .rcx 88, [0xb9, 0x58, 0x00, 0x00, 0x00]),
   (345, mulInst, [0x48, 0xf7, 0xe1]),
   (348, ⟨.jcc .b 148, 6⟩, [0x0f, 0x82, 0x94, 0x00, 0x00, 0x00]),
   (354, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (357, ⟨.jcc .b 139, 6⟩, [0x0f, 0x82, 0x8b, 0x00, 0x00, 0x00]),
   (363, load .rax 128 7, [0x48, 0x8b, 0x87, 0x80, 0x00, 0x00, 0x00]),
   (370, mov32 .rcx 280, [0xb9, 0x18, 0x01, 0x00, 0x00]),
   (375, mulInst, [0x48, 0xf7, 0xe1]),
   (378, ⟨.jcc .b 122, 2⟩, [0x72, 0x7a]),
   (380, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (383, ⟨.jcc .b 117, 2⟩, [0x72, 0x75]),
   (385, load .rax 48 4, [0x48, 0x8b, 0x47, 0x30]),
   (389, imm .add .rax 31, [0x48, 0x83, 0xc0, 0x1f]),
   (393, ⟨.jcc .b 107, 2⟩, [0x72, 0x6b]),
   (395, imm .and .rax (-8), [0x48, 0x83, 0xe0, 0xf8]),
   (399, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (402, ⟨.jcc .b 98, 2⟩, [0x72, 0x62]),
   (404, load .rax 72 4, [0x48, 0x8b, 0x47, 0x48]),
   (408, imm .add .rax 31, [0x48, 0x83, 0xc0, 0x1f]),
   (412, ⟨.jcc .b 88, 2⟩, [0x72, 0x58]),
   (414, imm .and .rax (-8), [0x48, 0x83, 0xe0, 0xf8]),
   (418, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (421, ⟨.jcc .b 79, 2⟩, [0x72, 0x4f]),
   (423, load .rax 88 4, [0x48, 0x8b, 0x47, 0x58]),
   (427, binary .test .rax .rax, [0x48, 0x85, 0xc0]),
   (430, ⟨.jcc .e 70, 2⟩, [0x74, 0x46]),
   (432, decrement, [0x48, 0x8d, 0x48, 0xff]),
   (436, binary .test .rax .rcx, [0x48, 0x85, 0xc8]),
   (439, ⟨.jcc .ne 61, 2⟩, [0x75, 0x3d]),
   (441, copy .rcx .rax, [0x48, 0x89, 0xc1]),
   (444, shift .shr .rcx 61, [0x48, 0xc1, 0xe9, 0x3d]),
   (448, ⟨.jcc .ne 52, 2⟩, [0x75, 0x34]),
   (450, shift .shl .rax 3, [0x48, 0xc1, 0xe0, 0x03]),
   (454, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (457, ⟨.jcc .b 43, 2⟩, [0x72, 0x2b]),
   (459, load .rax 80 4, [0x48, 0x8b, 0x47, 0x50]),
   (463, mov32 .rcx 104, [0xb9, 0x68, 0x00, 0x00, 0x00]),
   (468, mulInst, [0x48, 0xf7, 0xe1]),
   (471, ⟨.jcc .b 29, 2⟩, [0x72, 0x1d]),
   (473, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (476, ⟨.jcc .b 24, 2⟩, [0x72, 0x18]),
   (478, imm .add .r8 64, [0x49, 0x83, 0xc0, 0x40]),
   (482, ⟨.jcc .b 18, 2⟩, [0x72, 0x12]),
   (484, mov64 .rax 6272, [0x48, 0xc7, 0xc0, 0x80, 0x18, 0x00, 0x00]),
   (491, binary .add .r8 .rax, [0x49, 0x01, 0xc0]),
   (494, ⟨.jcc .b 6, 2⟩, [0x72, 0x06]),
   (496, store, [0x4c, 0x89, 0x06]),
   (499, success, [0x31, 0xc0]),
   (501, retInst, [0xc3]),
   (502, mov32 .rax 4, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (507, retInst, [0xc3])]

def instrAt (off : Nat) : Option Instr :=
  (program.find? fun row => row.1 == off).map fun row => row.2.1

theorem programEncoding :
    (program.flatMap fun row => row.2.2) = bytes0.data.toList ∧
    (program.map fun row => (row.1, row.2.1.len)) =
      (program.map fun row => (row.1, row.2.2.length)) := by decide

theorem imageSize : bytes0.size = 508 := by decide

abbrev failureOffset : Nat := 502

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = none ∧ v.imageIdx = 0
  offset : e.entryOffset = 0
  size : e.textSize = bytes0.size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded bytes0 e.base
  fetch : e.fetch = fetchAt bytes0 instrAt e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := program.length

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : Cpu}
    (hload : bytesLoaded bytes0 e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt off = some i)
    (hsize : off + i.len ≤ 508) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := { s with regs := s.regs.set r v }
abbrev next (s : Cpu) (k : Val) : Cpu := { s with rip := s.rip + k }

end Lantern.Proofs.X86_64.lantern_node_size
