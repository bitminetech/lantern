import LanternProofs.X86_64.lantern_node_body_item.Body
import LanternProofs.X86_64.lantern_validator_room.Steps
import LanternProofs.NodeLayout
import LanternModels.X86_64.lantern_node_layoutImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_layout

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeLayout Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000


set_option maxRecDepth 30000

abbrev stepBound (_ : Memory) (a : Args) := 155 + 11 * responses a

abbrev imageBytes := lantern_node_layout.bytes0
private abbrev bodyLen := 721

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
open Lantern.Proofs.X86_64.lantern_node_body_item (binReg binImm addStep addImmStep subImmStep clear clearStep
  doTest testFlag cmpReg carryFlag)
open Lantern.Proofs.X86_64.lantern_validator_room (copyReg)

private abbrev scale : Instr := ⟨.shift .shl .q (.reg .r8) (.imm8 3),4⟩
private abbrev product (r : GPR) : Instr := ⟨.imulr .q .rcx (.reg r) none,4⟩
private abbrev literal (r : GPR) (k : Val) (l : Nat) : Instr := ⟨.mov .d (.reg r) (.imm k),l⟩
private abbrev below : Instr := ⟨.jcc .b 700,6⟩
private abbrev empty : Instr := ⟨.jcc .e 30,2⟩
private abbrev again : Instr := ⟨.jmp (.rel (-35)),2⟩
private abbrev isZero : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
private abbrev mask (r : GPR) : Instr := ⟨.bin .and .q (.reg r) (.imm (-8)),4⟩

private def writeWord (r base : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) (.reg r),len⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, readWord .r8 .rsi 0 3, [0x4c,0x8b,0x06]),
   (3, readWord .rax .rdx 0 3, [0x48,0x8b,0x02]),
   (6, binReg .cmp .rax .r8, [0x4c,0x39,0xc0]),
   (9, below, [0x0f,0x82,0xbc,0x02,0x00,0x00]),
   (15, readWord .r8 .rdi 40 4, [0x4c,0x8b,0x47,0x28]),
   (19, binImm .add .r8 95, [0x49,0x83,0xc0,0x5f]),
   (23, mask .r8, [0x49,0x83,0xe0,0xf8]),
   (27, writeWord .r8 .rdx 168 7, [0x4c,0x89,0x82,0xa8,0x00,0x00,0x00]),
   (34, literal .rax 6272 5, [0xb8,0x80,0x18,0x00,0x00]),
   (39, clear .r10, [0x45,0x31,0xd2]),
   (42, writeWord .rax .rdx 64 4, [0x48,0x89,0x42,0x40]),
   (46, writeWord .r10 .rdx 72 4, [0x4c,0x89,0x52,0x48]),
   (50, readWord .rcx .rdi 0 3, [0x48,0x8b,0x0f]),
   (53, literal .r11 248 6, [0x41,0xbb,0xf8,0x00,0x00,0x00]),
   (59, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (63, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (66, writeWord .rax .rdx 80 4, [0x48,0x89,0x42,0x50]),
   (70, writeWord .r10 .rdx 88 4, [0x4c,0x89,0x52,0x58]),
   (74, readWord .rcx .rdi 8 4, [0x48,0x8b,0x4f,0x08]),
   (78, literal .r11 48 6, [0x41,0xbb,0x30,0x00,0x00,0x00]),
   (84, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (88, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (91, writeWord .rax .rdx 96 4, [0x48,0x89,0x42,0x60]),
   (95, writeWord .r10 .rdx 104 4, [0x4c,0x89,0x52,0x68]),
   (99, readWord .rcx .rdi 16 4, [0x48,0x8b,0x4f,0x10]),
   (103, literal .r11 96 6, [0x41,0xbb,0x60,0x00,0x00,0x00]),
   (109, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (113, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (116, writeWord .rax .rdx 120 4, [0x48,0x89,0x42,0x78]),
   (120, writeWord .r10 .rdx 128 7, [0x4c,0x89,0x92,0x80,0x00,0x00,0x00]),
   (127, readWord .rcx .rdi 24 4, [0x48,0x8b,0x4f,0x18]),
   (131, literal .r11 240 6, [0x41,0xbb,0xf0,0x00,0x00,0x00]),
   (137, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (141, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (144, writeWord .rax .rdx 136 7, [0x48,0x89,0x82,0x88,0x00,0x00,0x00]),
   (151, writeWord .r10 .rdx 144 7, [0x4c,0x89,0x92,0x90,0x00,0x00,0x00]),
   (158, readWord .rcx .rdi 32 4, [0x48,0x8b,0x4f,0x20]),
   (162, product .r8, [0x49,0x0f,0xaf,0xc8]),
   (166, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (169, writeWord .rax .rdx 224 7, [0x48,0x89,0x82,0xe0,0x00,0x00,0x00]),
   (176, writeWord .r10 .rdx 232 7, [0x4c,0x89,0x92,0xe8,0x00,0x00,0x00]),
   (183, readWord .rcx .rdi 56 4, [0x48,0x8b,0x4f,0x38]),
   (187, literal .r11 96 6, [0x41,0xbb,0x60,0x00,0x00,0x00]),
   (193, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (197, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (200, writeWord .rax .rdx 256 7, [0x48,0x89,0x82,0x00,0x01,0x00,0x00]),
   (207, writeWord .r10 .rdx 264 7, [0x4c,0x89,0x92,0x08,0x01,0x00,0x00]),
   (214, readWord .rcx .rdi 64 4, [0x48,0x8b,0x4f,0x40]),
   (218, literal .r11 72 6, [0x41,0xbb,0x48,0x00,0x00,0x00]),
   (224, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (228, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (231, writeWord .rax .rdx 3592 7, [0x48,0x89,0x82,0x08,0x0e,0x00,0x00]),
   (238, writeWord .r10 .rdx 3600 7, [0x4c,0x89,0x92,0x10,0x0e,0x00,0x00]),
   (245, readWord .rcx .rdi 96 4, [0x48,0x8b,0x4f,0x60]),
   (249, literal .r11 720 6, [0x41,0xbb,0xd0,0x02,0x00,0x00]),
   (255, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (259, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (262, writeWord .rax .rdx 3664 7, [0x48,0x89,0x82,0x50,0x0e,0x00,0x00]),
   (269, writeWord .r10 .rdx 3672 7, [0x4c,0x89,0x92,0x58,0x0e,0x00,0x00]),
   (276, readWord .rcx .rdi 104 4, [0x48,0x8b,0x4f,0x68]),
   (280, literal .r11 96 6, [0x41,0xbb,0x60,0x00,0x00,0x00]),
   (286, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (290, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (293, writeWord .rax .rdx 4240 7, [0x48,0x89,0x82,0x90,0x10,0x00,0x00]),
   (300, writeWord .r10 .rdx 4248 7, [0x4c,0x89,0x92,0x98,0x10,0x00,0x00]),
   (307, readWord .rcx .rdi 112 4, [0x48,0x8b,0x4f,0x70]),
   (311, literal .r11 136 6, [0x41,0xbb,0x88,0x00,0x00,0x00]),
   (317, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (321, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (324, writeWord .rax .rdx 152 7, [0x48,0x89,0x82,0x98,0x00,0x00,0x00]),
   (331, literal .r11 1 6, [0x41,0xbb,0x01,0x00,0x00,0x00]),
   (337, writeWord .r11 .rdx 160 7, [0x4c,0x89,0x9a,0xa0,0x00,0x00,0x00]),
   (344, readWord .rcx .rdi 48 4, [0x48,0x8b,0x4f,0x30]),
   (348, binImm .add .rcx 31, [0x48,0x83,0xc1,0x1f]),
   (352, mask .rcx, [0x48,0x83,0xe1,0xf8]),
   (356, copyReg .r9 .rdx, [0x49,0x89,0xd1]),
   (359, binReg .add .r9 .rax, [0x49,0x01,0xc1]),
   (362, writeWord .rcx .r9 0 3, [0x49,0x89,0x09]),
   (365, literal .r11 24 6, [0x41,0xbb,0x18,0x00,0x00,0x00]),
   (371, writeWord .r11 .r9 8 4, [0x4d,0x89,0x59,0x08]),
   (375, writeWord .r10 .r9 16 4, [0x4d,0x89,0x51,0x10]),
   (379, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (382, writeWord .rax .rdx 408 7, [0x48,0x89,0x82,0x98,0x01,0x00,0x00]),
   (389, literal .r11 1 6, [0x41,0xbb,0x01,0x00,0x00,0x00]),
   (395, writeWord .r11 .rdx 416 7, [0x4c,0x89,0x9a,0xa0,0x01,0x00,0x00]),
   (402, readWord .rcx .rdi 72 4, [0x48,0x8b,0x4f,0x48]),
   (406, binImm .add .rcx 31, [0x48,0x83,0xc1,0x1f]),
   (410, mask .rcx, [0x48,0x83,0xe1,0xf8]),
   (414, copyReg .r9 .rdx, [0x49,0x89,0xd1]),
   (417, binReg .add .r9 .rax, [0x49,0x01,0xc1]),
   (420, writeWord .rcx .r9 0 3, [0x49,0x89,0x09]),
   (423, literal .r11 24 6, [0x41,0xbb,0x18,0x00,0x00,0x00]),
   (429, writeWord .r11 .r9 8 4, [0x4d,0x89,0x59,0x08]),
   (433, writeWord .r10 .r9 16 4, [0x4d,0x89,0x51,0x10]),
   (437, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (440, writeWord .rax .rdx 464 7, [0x48,0x89,0x82,0xd0,0x01,0x00,0x00]),
   (447, literal .r11 1 6, [0x41,0xbb,0x01,0x00,0x00,0x00]),
   (453, writeWord .r11 .rdx 472 7, [0x4c,0x89,0x9a,0xd8,0x01,0x00,0x00]),
   (460, readWord .rcx .rdi 80 4, [0x48,0x8b,0x4f,0x50]),
   (464, literal .r11 104 6, [0x41,0xbb,0x68,0x00,0x00,0x00]),
   (470, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (474, readWord .r8 .rdi 88 4, [0x4c,0x8b,0x47,0x58]),
   (478, scale, [0x49,0xc1,0xe0,0x03]),
   (482, binReg .add .rcx .r8, [0x4c,0x01,0xc1]),
   (485, binImm .add .rcx 64, [0x48,0x83,0xc1,0x40]),
   (489, copyReg .r9 .rdx, [0x49,0x89,0xd1]),
   (492, binReg .add .r9 .rax, [0x49,0x01,0xc1]),
   (495, writeWord .rcx .r9 0 3, [0x49,0x89,0x09]),
   (498, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (501, writeWord .rax .rdx 5688 7, [0x48,0x89,0x82,0x38,0x16,0x00,0x00]),
   (508, writeWord .r10 .rdx 5696 7, [0x4c,0x89,0x92,0x40,0x16,0x00,0x00]),
   (515, readWord .rcx .rdi 120 4, [0x48,0x8b,0x4f,0x78]),
   (519, literal .r11 88 6, [0x41,0xbb,0x58,0x00,0x00,0x00]),
   (525, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (529, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (532, writeWord .rax .rdx 5704 7, [0x48,0x89,0x82,0x48,0x16,0x00,0x00]),
   (539, writeWord .r10 .rdx 5712 7, [0x4c,0x89,0x92,0x50,0x16,0x00,0x00]),
   (546, readWord .rcx .rdi 128 7, [0x48,0x8b,0x8f,0x80,0x00,0x00,0x00]),
   (553, literal .r11 200 6, [0x41,0xbb,0xc8,0x00,0x00,0x00]),
   (559, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (563, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (566, writeWord .rax .rdx 5720 7, [0x48,0x89,0x82,0x58,0x16,0x00,0x00]),
   (573, writeWord .r10 .rdx 5728 7, [0x4c,0x89,0x92,0x60,0x16,0x00,0x00]),
   (580, readWord .rcx .rdi 128 7, [0x48,0x8b,0x8f,0x80,0x00,0x00,0x00]),
   (587, literal .r11 32 6, [0x41,0xbb,0x20,0x00,0x00,0x00]),
   (593, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (597, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (600, writeWord .rax .rdx 5736 7, [0x48,0x89,0x82,0x68,0x16,0x00,0x00]),
   (607, writeWord .r10 .rdx 5744 7, [0x4c,0x89,0x92,0x70,0x16,0x00,0x00]),
   (614, readWord .rcx .rdi 128 7, [0x48,0x8b,0x8f,0x80,0x00,0x00,0x00]),
   (621, literal .r11 48 6, [0x41,0xbb,0x30,0x00,0x00,0x00]),
   (627, product .r11, [0x49,0x0f,0xaf,0xcb]),
   (631, binReg .add .rax .rcx, [0x48,0x01,0xc8]),
   (634, readWord .r8 .rdi 144 7, [0x4c,0x8b,0x87,0x90,0x00,0x00,0x00]),
   (641, binImm .add .r8 39, [0x49,0x83,0xc0,0x27]),
   (645, mask .r8, [0x49,0x83,0xe0,0xf8]),
   (649, writeWord .r8 .rdx 5960 7, [0x4c,0x89,0x82,0x48,0x17,0x00,0x00]),
   (656, writeWord .rax .rdx 5944 7, [0x48,0x89,0x82,0x38,0x17,0x00,0x00]),
   (663, readWord .rcx .rdi 136 7, [0x48,0x8b,0x8f,0x88,0x00,0x00,0x00]),
   (670, writeWord .rcx .rdx 5952 7, [0x48,0x89,0x8a,0x40,0x17,0x00,0x00]),
   (677, isZero, [0x48,0x85,0xc9]),
   (680, empty, [0x74,0x1e]),
   (682, copyReg .r9 .rdx, [0x49,0x89,0xd1]),
   (685, binReg .add .r9 .rax, [0x49,0x01,0xc1]),
   (688, writeWord .r10 .r9 0 3, [0x4d,0x89,0x11]),
   (691, writeWord .r10 .r9 8 4, [0x4d,0x89,0x51,0x08]),
   (695, writeWord .r10 .r9 16 4, [0x4d,0x89,0x51,0x10]),
   (699, writeWord .r10 .r9 24 4, [0x4d,0x89,0x51,0x18]),
   (703, binReg .add .rax .r8, [0x4c,0x01,0xc0]),
   (706, binImm .sub .rcx 1, [0x48,0x83,0xe9,0x01]),
   (710, again, [0xeb,0xdd]),
   (712, zeroStatus, [0x31,0xc0]),
   (714, returnInstr, [0xc3]),
   (715, literal .rax 1 5, [0xb8,0x01,0x00,0x00,0x00]),
   (720, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by
  decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = bodyLen := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = ((imageBytes)).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt ((imageBytes)) ((instrAt)) e.base
  loaded : e.loaded = bytesLoaded ((imageBytes)) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) ((spec).readable m a) ((spec).writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic



structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr off
  memory : s.mem = mem
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .r10 ∧ g ≠ .r11) → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .r10 ∧ g ≠ .r11) → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd => (regs g hg hc hd).trans (h.regs g hg hc hd),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

private theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded ((imageBytes)) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : ((instrAt)) off = some i)
    (fits : off + i.len ≤ ((imageBytes)).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded ((imageBytes)) ((instrAt)) e.base s off i hl pc hi fits (by rw [bodySize] at fits; simp [bodyLen] at fits <;> omega)

abbrev Log := List (Val × Instr)

private def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    (machine).returned e f ∧ ((spec).result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬(spec).writable m a q → f.mem.read q = m q)) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide)


private theorem loaded {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {mem : Mem} (unchanged : ∀ p, ¬Writable a p → mem.read p = m p) :
    bytesLoaded (imageBytes) e.base mem := by
  have hcode : bytesLoaded (imageBytes) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans j.isLt (by decide : (imageBytes).size < 2^64))]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes) e.base s.mem)
    {op : Instr} (found : (instrAt) i = some op)
    (fits : i + op.len ≤ (bodyLen)) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,abi,frame,?_,?_,?_⟩
  · rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 bytes h.pc found (by rw [bodySize]; exact fits)) ?_
    rw [← ht]; exact walk
  · simp only [closes, nr,nc, Bool.false_eq_true,ite_false,closed]
  · rw [obs]
    change accessOf op s ++ accessList _ = _
    rw [acc,data]
  · rw [obs]
    simp only [calls,List.filterMap_cons,nm]
    exact callsTail
  · intro x hx; rw [obs,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact h.sp
    · exact sp _ hx


private theorem done {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i : Nat) (op : (instrAt) i = some returnInstr) (bound : i+1 ≤ (bodyLen))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (status : Val) (zero : s.regs.get .rax = status)
    (ok : result m a status.toNat mem.read ∧ (∀ q, ¬Writable a q → mem.read q = m q)) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have returnWord : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw),ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := returnWord.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans returnWord,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .r10 ∧ g ≠ .r11) := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2)
  have post : (f.regs.get .rax).toNat = status.toNat :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ loaded ha ok.2) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [post,show f.mem = mem from mf.trans p.memory]
    exact ok
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ => g x hx) df (zeroFP h.live),v⟩


private theorem readStep {s : Cpu} (h : s.ms = none) (rd base : GPR) (d len : Nat) :
    step (readWord rd base d len) s = (s.setReg .q rd
      (s.mem.readSize .q (s.regs.get base + addr d))).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset]
  <;> rfl



private theorem writeStep {s : Cpu} (h : s.ms = none) (r base : GPR) (d len : Nat) :
    step (writeWord r base d len) s =
      (s.writeMem .q (s.regs.get base + addr d) (s.regs.get r)).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,writeWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl

private theorem maskStep (s : Cpu) (r : GPR) (h : Live s) :
    step (mask r) s = next {put s r (s.regs.get r &&& (-8#64)) with
      flags := Flags.logic .q (s.regs.get r &&& (-8#64)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q,Cpu.undefBit,Oracle.draw] <;> rfl

private theorem movStep (s : Cpu) (h : Live s) (r : GPR) (v : Val) (l : Nat) :
    step (literal r v l) s = next (put s r (Value.trunc .d v)) l := by
  rw [step_mov_reg_imm .d r v h]
  simp [Value.writeView,Value.trunc,BitVec.and_assoc]

variable {e : Env} {m : Memory} {a : Args}

variable {s : Cpu} {n i : Nat}

private structure Ready (e : Env) (m : Memory) (a : Args) (n i : Nat) (s : Cpu) : Prop where
  cpu : At e s i s.mem
  filled : Filled m a n s.mem.read

private theorem mulExact (x y : Val) : (Value.imulPair .q x y).1 = x*y := by
  let z := Value.sval .q x * Value.sval .q y
  change BitVec.ofNat 64 ((z % (2^128 : Int)).toNat % 2^64) = _
  have mod64 (x : Val) : Value.sval .q x % 2^64 = (x.toNat : Int) := by
    have h := x.isLt
    simp only [Value.sval,uval_q,Size.bits]
    split <;> omega
  have h : (z % (2^128 : Int)).toNat % 2^64 = (x.toNat * y.toNat) % 2^64 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_emod,
      Int.natCast_mul,Int.natCast_pow,show ((2 : Nat) : Int) = 2 from rfl,Int.emod_emod_of_dvd _ (by decide : (2:Int)^64 ∣ 2^128)]
    unfold z
    rw [Int.mul_emod (Value.sval .q x),mod64,mod64]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod]

private theorem Ready.frame (h : Ready e m a n i s) (sized : n = 0 ∨ (need a ≤ a.extent ∧ n ≤ words a)) :
    ∀ p, ¬Writable a p → s.mem.read p = m p := by
  rcases sized with rfl|⟨ok,lim⟩
  · exact fun p _ => h.filled.frame p (by rintro ⟨j,hj,_⟩;omega)
  · exact h.filled.outside ok lim

private theorem node (ha : admitted e m a) (h : Ready e m a n i s) : s.regs.get .rdx = addr a.node :=
  (h.cpu.regs _ (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))

private theorem rd (ha : admitted e m a) (h : Ready e m a n i s)
    (sz : n = 0 ∨ (need a ≤ a.extent ∧ n ≤ words a)) (r b : GPR) (d l p v : Nat)
    (dst : r = .r8 ∨ r = .rax ∨ r = .rcx) (op : instrAt i = some (readWord r b d l))
    (fits : i+l ≤ bodyLen) (ptr : s.regs.get b + addr d = addr p) (fit : Fits p 8)
    (eq : u64At s.mem.read p = v)
    (tr : Log) (acc : List DataAccess)
    (next : ∀ t, Ready e m a n (i+l) t → t.regs.get r = addr v →
      (∀ g, g ≠ r → t.regs.get g = s.regs.get g) → Runs e m a t tr acc) :
    Runs e m a s ((e.base+addr i,readWord r b d l)::tr) (⟨false,addr p,8⟩::acc) := by
  obtain ⟨t,ht⟩ : ∃ t, t = step (readWord r b d l) s := ⟨_,rfl⟩
  have keep : ∀ g, g ≠ r → t.regs.get g = s.regs.get g := by
    intro g hg
    rw [ht,readStep h.cpu.live,Cpu.setRip_regs]
    simp [Cpu.setReg,Regs.get_set_ne _ _ _ _ hg.symm]
  have last : Ready e m a n (i+l) t := by
    rw [ht,readStep h.cpu.live]
    refine ⟨h.cpu.same (len := l) h.cpu.live rfl rfl ?_ rfl rfl,h.filled⟩
    intro g x y z
    rw [← readStep h.cpu.live,← ht]
    apply keep
    rcases dst with rfl|rfl|rfl
    · exact z.1
    · exact x
    · exact y
  have val : t.regs.get r = addr v := by
    rw [ht,readStep h.cpu.live,Cpu.setRip_regs,setReg_q_same,ptr,← eq]
    exact readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit
  refine prepend ha h.cpu (loaded ha (h.frame sz)) op fits ht rfl rfl rfl
    (items := [⟨false,addr p,8⟩]) ?_ (next t last val keep)
  simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,ptr]

private theorem readRoom (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    (h : Ready e m a n i s) (hn : n ≤ 45) (r : GPR) (k : NodeSize.Field) (l : Nat)
    (dst : r = .r8 ∨ r = .rax ∨ r = .rcx)
    (op : instrAt i = some (readWord r .rdi k.offset l)) (fits : i+l ≤ bodyLen)
    (tr : Log) (acc : List DataAccess)
    (next : ∀ t, Ready e m a n (i+l) t → t.regs.get r = addr (a.r k).toNat →
      (∀ g, g ≠ r → t.regs.get g = s.regs.get g) → Runs e m a t tr acc) :
    Runs e m a s ((e.base+addr i,readWord r .rdi k.offset l)::tr) (⟨false,addr (a.room+k.offset),8⟩::acc) := by
  have lim : n ≤ words a := Nat.le_trans hn (Nat.le_add_right ..)
  refine rd ha h (.inr ⟨ok,lim⟩) r .rdi k.offset l _ _ dst op fits ?_ ?_
    (roomRead he h.filled ok lim k) tr acc next
  · rw [h.cpu.regs _ (by decide) (by decide) (by decide),
      show e.cpu.regs.get .rdi = addr a.room from ha.2.argValues 0 (by simp [argsList])]
    exact (BitVec.ofNat_add ..).symm
  · have := he.roomFit;have : k.offset+8 ≤ 152 := NodeSize.fieldFits k;unfold Fits at *;omega

private theorem wr (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    (h : Ready e m a n i s) (r b : GPR) (d l : Nat) (hn : n < words a)
    (op : instrAt i = some (writeWord r b d l)) (fits : i+l ≤ bodyLen)
    (ptr : s.regs.get b + addr d = addr (cell a n))
    (v : s.regs.get r = addr (field a n))
    (tr : Log) (acc : List DataAccess)
    (next : ∀ t, Ready e m a (n+1) (i+l) t → (∀ g, t.regs.get g = s.regs.get g) → Runs e m a t tr acc) :
    Runs e m a s ((e.base+addr i,writeWord r b d l)::tr)
      (⟨true,addr (cell a n),8⟩::acc) := by
  obtain ⟨t,ht⟩ : ∃ t, t = step (writeWord r b d l) s := ⟨_,rfl⟩
  have last : Ready e m a (n+1) (i+l) t := by
    rw [ht,writeStep h.cpu.live]
    refine ⟨⟨h.cpu.live,?_,rfl,h.cpu.regs,h.cpu.direction,h.cpu.fp⟩,?_⟩
    · change s.rip + addr l = _
      rw [h.cpu.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    change Filled _ _ _ (s.mem.writeSize .q _ _).read
    rw [ptr,v]
    exact h.filled.next he ok hn
      ⟨fieldBound he n,(readLE_write8 s.mem _ (addr (field a n)) (cellFit he ok hn)).trans
        (Nat.mod_eq_of_lt (fieldBound he n))⟩
      (writeSize_q_unchanged s.mem _ _ (cellFit he ok hn))
  refine prepend ha h.cpu (loaded ha (h.frame (.inr ⟨ok,Nat.le_of_lt hn⟩))) op fits ht rfl rfl rfl
    (items := [⟨true,addr (cell a n),8⟩]) ?_ (next t last (by rw [ht,writeStep h.cpu.live];exact fun _ => rfl))
  simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset,ptr]

private def Changed (s t : Cpu) (r : GPR) (l : Nat) (v : Val) : Prop :=
  t.ms = s.ms ∧ t.rip = s.rip + addr l ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧
  floatingState t = floatingState s ∧ t.regs = s.regs.set r v

private theorem alu (ha : admitted e m a) (h : Ready e m a n i s)
    (sz : n = 0 ∨ (need a ≤ a.extent ∧ n ≤ words a)) (op : Instr)
    (found : instrAt i = some op) (fits : i+op.len ≤ bodyLen) (r : GPR)
    (dst : r ∈ [.rax,.rcx,.r8,.r9,.r10,.r11]) (v : Val)
    (effect : Changed s (step op s) r op.len v)
    (nr : isReturn op = false) (nc : isCall op = false)
    (nm : callName e s op = none) (ac : accessOf op s = [])
    (tr : Log) (acc : List DataAccess)
    (next : ∀ t, Ready e m a n (i+op.len) t → t.regs.get r = v →
      (∀ g, g ≠ r → t.regs.get g = s.regs.get g) → Runs e m a t tr acc) :
    Runs e m a s ((e.base+addr i,op)::tr) acc := by
  obtain ⟨hl,pc,mem,df,fp,regs⟩ := effect
  have keep : ∀ g, g ≠ r → (step op s).regs.get g = s.regs.get g := by
    intro g hg
    rw [regs,Regs.get_set_ne _ _ _ _ hg.symm]
  have last : Ready e m a n (i+op.len) (step op s) := by
    refine ⟨⟨hl.trans h.cpu.live,?_,rfl,?_,df.trans h.cpu.direction,fp.trans h.cpu.fp⟩,?_⟩
    · rw [pc,h.cpu.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · intro g x y z
      refine Eq.trans (keep g ?_) (h.cpu.regs g x y z)
      intro hg
      subst r
      simp [x,y,z.1,z.2.1,z.2.2.1,z.2.2.2] at dst
    · rw [mem];exact h.filled
  exact prepend ha h.cpu (loaded ha (h.frame sz)) found fits rfl nr nc nm ac
    (next _ last (by rw [regs,Regs.get_set_same]) keep)

private theorem change5 (s : Cpu) (h : Live s) :
    Changed s (step (binImm .add .r8 95) s) .r8 4 (s.regs.get .r8 + addr 95) := by
  rw [addImmStep s .r8 95 h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change6 (s : Cpu) (h : Live s) :
    Changed s (step (mask .r8) s) .r8 4 (s.regs.get .r8 &&& (-8#64)) := by
  rw [maskStep s .r8 h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change8 (s : Cpu) (h : Live s) :
    Changed s (step (literal .rax 6272 5) s) .rax 5 (addr 6272) := by
  rw [movStep s h .rax 6272 5]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change9 (s : Cpu) (h : Live s) :
    Changed s (step (clear .r10) s) .r10 3 (0) := by
  rw [clearStep s .r10 h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change13 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 248 6) s) .r11 6 (addr 248) := by
  rw [movStep s h .r11 248 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change14 (s : Cpu) (h : Live s) :
    Changed s (step (product .r11) s) .rcx 4 (s.regs.get .rcx * s.regs.get .r11) := by
  rw [product,step_imulr .q .rcx _ none h rfl rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by simp [Cpu.readOperand,getReg_q,Value.writeView,mulExact]⟩

private theorem change15 (s : Cpu) (h : Live s) :
    Changed s (step (binReg .add .rax .rcx) s) .rax 3 (s.regs.get .rax + s.regs.get .rcx) := by
  rw [addStep s .rax .rcx h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change19 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 48 6) s) .r11 6 (addr 48) := by
  rw [movStep s h .r11 48 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change25 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 96 6) s) .r11 6 (addr 96) := by
  rw [movStep s h .r11 96 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change31 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 240 6) s) .r11 6 (addr 240) := by
  rw [movStep s h .r11 240 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change37 (s : Cpu) (h : Live s) :
    Changed s (step (product .r8) s) .rcx 4 (s.regs.get .rcx * s.regs.get .r8) := by
  rw [product,step_imulr .q .rcx _ none h rfl rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by simp [Cpu.readOperand,getReg_q,Value.writeView,mulExact]⟩

private theorem change48 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 72 6) s) .r11 6 (addr 72) := by
  rw [movStep s h .r11 72 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change54 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 720 6) s) .r11 6 (addr 720) := by
  rw [movStep s h .r11 720 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change66 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 136 6) s) .r11 6 (addr 136) := by
  rw [movStep s h .r11 136 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change70 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 1 6) s) .r11 6 (addr 1) := by
  rw [movStep s h .r11 1 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change73 (s : Cpu) (h : Live s) :
    Changed s (step (binImm .add .rcx 31) s) .rcx 4 (s.regs.get .rcx + addr 31) := by
  rw [addImmStep s .rcx 31 h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change74 (s : Cpu) (h : Live s) :
    Changed s (step (mask .rcx) s) .rcx 4 (s.regs.get .rcx &&& (-8#64)) := by
  rw [maskStep s .rcx h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change75 (s : Cpu) (h : Live s) :
    Changed s (step (copyReg .r9 .rdx) s) .r9 3 (s.regs.get .rdx) := by
  rw [Lantern.Proofs.X86_64.lantern_validator_room.movStep s .r9 .rdx h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change76 (s : Cpu) (h : Live s) :
    Changed s (step (binReg .add .r9 .rax) s) .r9 3 (s.regs.get .r9 + s.regs.get .rax) := by
  rw [addStep s .r9 .rax h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change78 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 24 6) s) .r11 6 (addr 24) := by
  rw [movStep s h .r11 24 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change99 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 104 6) s) .r11 6 (addr 104) := by
  rw [movStep s h .r11 104 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change102 (s : Cpu) (h : Live s) :
    Changed s (step (scale) s) .r8 4 (s.regs.get .r8 <<< (3:Nat)) := by
  rw [Lantern.Proofs.X86_64.lantern_validator_room.shlStep s .r8 3 3 4 h rfl (by decide)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change103 (s : Cpu) (h : Live s) :
    Changed s (step (binReg .add .rcx .r8) s) .rcx 3 (s.regs.get .rcx + s.regs.get .r8) := by
  rw [addStep s .rcx .r8 h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change104 (s : Cpu) (h : Live s) :
    Changed s (step (binImm .add .rcx 64) s) .rcx 4 (s.regs.get .rcx + addr 64) := by
  rw [addImmStep s .rcx 64 h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change112 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 88 6) s) .r11 6 (addr 88) := by
  rw [movStep s h .r11 88 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change118 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 200 6) s) .r11 6 (addr 200) := by
  rw [movStep s h .r11 200 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change124 (s : Cpu) (h : Live s) :
    Changed s (step (literal .r11 32 6) s) .r11 6 (addr 32) := by
  rw [movStep s h .r11 32 6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change134 (s : Cpu) (h : Live s) :
    Changed s (step (binImm .add .r8 39) s) .r8 4 (s.regs.get .r8 + addr 39) := by
  rw [addImmStep s .r8 39 h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change148 (s : Cpu) (h : Live s) :
    Changed s (step (binReg .add .rax .r8) s) .rax 3 (s.regs.get .rax + s.regs.get .r8) := by
  rw [addStep s .rax .r8 h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change149 (s : Cpu) (h : Live s) :
    Changed s (step (binImm .sub .rcx 1) s) .rcx 4 (s.regs.get .rcx - 1) := by
  rw [subImmStep s .rcx 1 h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem change153 (s : Cpu) (h : Live s) :
    Changed s (step (literal .rax 1 5) s) .rax 5 (addr 1) := by
  rw [movStep s h .rax 1 5]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


private def lastLog (e : Env) : Log :=
  [(e.base + addr 677, isZero), (e.base + addr 680, empty), (e.base + addr 712, zeroStatus), (e.base + addr 714, returnInstr)]

private def roundLog (e : Env) : Log :=
  [(e.base + addr 677, isZero), (e.base + addr 680, empty), (e.base + addr 682, copyReg .r9 .rdx), (e.base + addr 685, binReg .add .r9 .rax),
    (e.base + addr 688, writeWord .r10 .r9 0 3), (e.base + addr 691, writeWord .r10 .r9 8 4), (e.base + addr 695, writeWord .r10 .r9 16 4), (e.base + addr 699, writeWord .r10 .r9 24 4),
    (e.base + addr 703, binReg .add .rax .r8), (e.base + addr 706, binImm .sub .rcx 1), (e.base + addr 710, again)]

private def rounds (e : Env) : Nat → Log
  | 0 => lastLog e
  | n+1 => roundLog e ++ rounds e n

private def fixedLog (e : Env) : Log :=
  [(e.base + addr 15, readWord .r8 .rdi 40 4), (e.base + addr 19, binImm .add .r8 95), (e.base + addr 23, mask .r8), (e.base + addr 27, writeWord .r8 .rdx 168 7),
    (e.base + addr 34, literal .rax 6272 5), (e.base + addr 39, clear .r10), (e.base + addr 42, writeWord .rax .rdx 64 4), (e.base + addr 46, writeWord .r10 .rdx 72 4),
    (e.base + addr 50, readWord .rcx .rdi 0 3), (e.base + addr 53, literal .r11 248 6), (e.base + addr 59, product .r11), (e.base + addr 63, binReg .add .rax .rcx),
    (e.base + addr 66, writeWord .rax .rdx 80 4), (e.base + addr 70, writeWord .r10 .rdx 88 4), (e.base + addr 74, readWord .rcx .rdi 8 4), (e.base + addr 78, literal .r11 48 6),
    (e.base + addr 84, product .r11), (e.base + addr 88, binReg .add .rax .rcx), (e.base + addr 91, writeWord .rax .rdx 96 4), (e.base + addr 95, writeWord .r10 .rdx 104 4),
    (e.base + addr 99, readWord .rcx .rdi 16 4), (e.base + addr 103, literal .r11 96 6), (e.base + addr 109, product .r11), (e.base + addr 113, binReg .add .rax .rcx),
    (e.base + addr 116, writeWord .rax .rdx 120 4), (e.base + addr 120, writeWord .r10 .rdx 128 7), (e.base + addr 127, readWord .rcx .rdi 24 4), (e.base + addr 131, literal .r11 240 6),
    (e.base + addr 137, product .r11), (e.base + addr 141, binReg .add .rax .rcx), (e.base + addr 144, writeWord .rax .rdx 136 7), (e.base + addr 151, writeWord .r10 .rdx 144 7),
    (e.base + addr 158, readWord .rcx .rdi 32 4), (e.base + addr 162, product .r8), (e.base + addr 166, binReg .add .rax .rcx), (e.base + addr 169, writeWord .rax .rdx 224 7),
    (e.base + addr 176, writeWord .r10 .rdx 232 7), (e.base + addr 183, readWord .rcx .rdi 56 4), (e.base + addr 187, literal .r11 96 6), (e.base + addr 193, product .r11),
    (e.base + addr 197, binReg .add .rax .rcx), (e.base + addr 200, writeWord .rax .rdx 256 7), (e.base + addr 207, writeWord .r10 .rdx 264 7), (e.base + addr 214, readWord .rcx .rdi 64 4),
    (e.base + addr 218, literal .r11 72 6), (e.base + addr 224, product .r11), (e.base + addr 228, binReg .add .rax .rcx), (e.base + addr 231, writeWord .rax .rdx 3592 7),
    (e.base + addr 238, writeWord .r10 .rdx 3600 7), (e.base + addr 245, readWord .rcx .rdi 96 4), (e.base + addr 249, literal .r11 720 6), (e.base + addr 255, product .r11),
    (e.base + addr 259, binReg .add .rax .rcx), (e.base + addr 262, writeWord .rax .rdx 3664 7), (e.base + addr 269, writeWord .r10 .rdx 3672 7), (e.base + addr 276, readWord .rcx .rdi 104 4),
    (e.base + addr 280, literal .r11 96 6), (e.base + addr 286, product .r11), (e.base + addr 290, binReg .add .rax .rcx), (e.base + addr 293, writeWord .rax .rdx 4240 7),
    (e.base + addr 300, writeWord .r10 .rdx 4248 7), (e.base + addr 307, readWord .rcx .rdi 112 4), (e.base + addr 311, literal .r11 136 6), (e.base + addr 317, product .r11),
    (e.base + addr 321, binReg .add .rax .rcx), (e.base + addr 324, writeWord .rax .rdx 152 7), (e.base + addr 331, literal .r11 1 6), (e.base + addr 337, writeWord .r11 .rdx 160 7),
    (e.base + addr 344, readWord .rcx .rdi 48 4), (e.base + addr 348, binImm .add .rcx 31), (e.base + addr 352, mask .rcx), (e.base + addr 356, copyReg .r9 .rdx),
    (e.base + addr 359, binReg .add .r9 .rax), (e.base + addr 362, writeWord .rcx .r9 0 3), (e.base + addr 365, literal .r11 24 6), (e.base + addr 371, writeWord .r11 .r9 8 4),
    (e.base + addr 375, writeWord .r10 .r9 16 4), (e.base + addr 379, binReg .add .rax .rcx), (e.base + addr 382, writeWord .rax .rdx 408 7), (e.base + addr 389, literal .r11 1 6),
    (e.base + addr 395, writeWord .r11 .rdx 416 7), (e.base + addr 402, readWord .rcx .rdi 72 4), (e.base + addr 406, binImm .add .rcx 31), (e.base + addr 410, mask .rcx),
    (e.base + addr 414, copyReg .r9 .rdx), (e.base + addr 417, binReg .add .r9 .rax), (e.base + addr 420, writeWord .rcx .r9 0 3), (e.base + addr 423, literal .r11 24 6),
    (e.base + addr 429, writeWord .r11 .r9 8 4), (e.base + addr 433, writeWord .r10 .r9 16 4), (e.base + addr 437, binReg .add .rax .rcx), (e.base + addr 440, writeWord .rax .rdx 464 7),
    (e.base + addr 447, literal .r11 1 6), (e.base + addr 453, writeWord .r11 .rdx 472 7), (e.base + addr 460, readWord .rcx .rdi 80 4), (e.base + addr 464, literal .r11 104 6),
    (e.base + addr 470, product .r11), (e.base + addr 474, readWord .r8 .rdi 88 4), (e.base + addr 478, scale), (e.base + addr 482, binReg .add .rcx .r8),
    (e.base + addr 485, binImm .add .rcx 64), (e.base + addr 489, copyReg .r9 .rdx), (e.base + addr 492, binReg .add .r9 .rax), (e.base + addr 495, writeWord .rcx .r9 0 3),
    (e.base + addr 498, binReg .add .rax .rcx), (e.base + addr 501, writeWord .rax .rdx 5688 7), (e.base + addr 508, writeWord .r10 .rdx 5696 7), (e.base + addr 515, readWord .rcx .rdi 120 4),
    (e.base + addr 519, literal .r11 88 6), (e.base + addr 525, product .r11), (e.base + addr 529, binReg .add .rax .rcx), (e.base + addr 532, writeWord .rax .rdx 5704 7),
    (e.base + addr 539, writeWord .r10 .rdx 5712 7), (e.base + addr 546, readWord .rcx .rdi 128 7), (e.base + addr 553, literal .r11 200 6), (e.base + addr 559, product .r11),
    (e.base + addr 563, binReg .add .rax .rcx), (e.base + addr 566, writeWord .rax .rdx 5720 7), (e.base + addr 573, writeWord .r10 .rdx 5728 7), (e.base + addr 580, readWord .rcx .rdi 128 7),
    (e.base + addr 587, literal .r11 32 6), (e.base + addr 593, product .r11), (e.base + addr 597, binReg .add .rax .rcx), (e.base + addr 600, writeWord .rax .rdx 5736 7),
    (e.base + addr 607, writeWord .r10 .rdx 5744 7), (e.base + addr 614, readWord .rcx .rdi 128 7), (e.base + addr 621, literal .r11 48 6), (e.base + addr 627, product .r11),
    (e.base + addr 631, binReg .add .rax .rcx), (e.base + addr 634, readWord .r8 .rdi 144 7), (e.base + addr 641, binImm .add .r8 39), (e.base + addr 645, mask .r8),
    (e.base + addr 649, writeWord .r8 .rdx 5960 7), (e.base + addr 656, writeWord .rax .rdx 5944 7), (e.base + addr 663, readWord .rcx .rdi 136 7), (e.base + addr 670, writeWord .rcx .rdx 5952 7)]

private def bodyLog (e : Env) (a : Args) : Log := fixedLog e ++ rounds e (responses a)
private def badLog (e : Env) : Log := [(e.base + addr 715, literal .rax 1 5), (e.base + addr 720, returnInstr)]
private def prefixLog (e : Env) : Log := [(e.base + addr 0, readWord .r8 .rsi 0 3), (e.base + addr 3, readWord .rax .rdx 0 3), (e.base + addr 6, binReg .cmp .rax .r8), (e.base + addr 9, below)]

def trace (e : Env) (a : Args) : Log :=
  prefixLog e ++ if a.extent < need a then badLog e else bodyLog e a

private inductive Touch where
  | room (k : NodeSize.Field)
  | write (i : Nat)

private def item (a : Args) : Touch → DataAccess
  | .room k => ⟨false,addr (a.room+k.offset),8⟩
  | .write i => ⟨true,addr (cell a i),8⟩

private def fixedLayout : List Touch :=
  [.room .requestBytes, .write 0, .write 1, .write 2,
    .room .blocks, .write 3, .write 4, .room .checkpoints,
    .write 5, .write 6, .room .powBlocks, .write 7,
    .write 8, .room .peers, .write 9, .write 10,
    .room .streams, .write 11, .write 12, .room .messages,
    .write 13, .write 14, .room .blobs, .write 15,
    .write 16, .room .apiStreams, .write 17, .write 18,
    .room .pool, .write 19, .write 20, .room .proposers,
    .write 21, .write 22, .room .p2pOut, .write 23,
    .write 24, .write 25, .write 26, .write 27,
    .room .engineBytes, .write 28, .write 29, .write 30,
    .write 31, .write 32, .room .dbSlots, .room .dbRoots,
    .write 33, .write 34, .write 35, .room .eth1Blocks,
    .write 36, .write 37, .room .eth1Deposits, .write 38,
    .write 39, .room .eth1Deposits, .write 40, .write 41,
    .room .eth1Deposits, .room .responseBytes, .write 42, .write 43,
    .room .responses, .write 44]

private def responseLayout (j : Nat) : Nat → List Touch
  | 0 => []
  | n+1 => [.write (45+j*4), .write (45+j*4+1), .write (45+j*4+2), .write (45+j*4+3)] ++
      responseLayout (j+1) n

private def retRead (e : Env) : DataAccess := ⟨false,e.cpu.regs.get .rsp,8⟩

private def responseAccess (e : Env) (a : Args) (j n : Nat) :=
  (responseLayout j n).map (item a) ++ [retRead e]

private def layout (a : Args) := fixedLayout ++ responseLayout 0 (responses a)
private def bodyAccess (e : Env) (a : Args) := (layout a).map (item a) ++ [retRead e]

private def accesses (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr a.required,8⟩ :: ⟨false,addr a.node,8⟩ ::
    if a.extent < need a then [retRead e] else bodyAccess e a

private theorem traceLength (e : Env) (m : Memory) (a : Args) :
    (trace e a).length ≤ stepBound m a := by
  have len (n : Nat) : (rounds e n).length = 4 + n*11 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [rounds,List.length_append,ih,show (roundLog e).length = 11 by rfl]
      omega
  rw [trace,List.length_append,show (prefixLog e).length = 4 by rfl]
  unfold stepBound
  split
  · rw [show (badLog e).length = 2 by rfl];omega
  · rw [bodyLog,List.length_append,len,show (fixedLog e).length = 136 by rfl];omega

private theorem branch (ha : admitted e m a) (h : Ready e m a n i s)
    (sz : n = 0 ∨ (need a ≤ a.extent ∧ n ≤ words a))
    (c : Cc) (k delta target dst : Nat)
    (found : instrAt i = some ⟨.jcc c (addr delta), k⟩) (fits : i+k ≤ bodyLen)
    (dist : i+k+delta = target) (within : target < bodyLen)
    (flag : (if c.eval s.flags then target else i+k) = dst)
    (tr : Log) (acc : List DataAccess)
    (next : ∀ t, Ready e m a n dst t → t.regs = s.regs → Runs e m a t tr acc) :
    Runs e m a s ((e.base+addr i,⟨.jcc c (addr delta), k⟩)::tr) acc := by
  have loc : s.rip + addr k + addr delta = e.base + addr target := by
    rw [h.cpu.pc,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add,
      ← Nat.add_assoc,dist]
  have canon : canonical (s.rip + addr k + addr delta) = true := by
    rw [loc];exact ((loaded ha (h.frame sz)).2 ⟨target,by rw [bodySize];exact within⟩).1
  have stepEq : {s with rip := e.base + addr dst} = step ⟨.jcc c (addr delta), k⟩ s := by
    rw [step_jcc c _ h.cpu.live (fun _ => canon),loc,← flag,h.cpu.pc]
    cases c.eval s.flags <;> simp [BitVec.add_assoc,← BitVec.ofNat_add]
  exact prepend ha h.cpu (loaded ha (h.frame sz)) found fits stepEq rfl rfl rfl (items := []) rfl
    (next _ ⟨⟨h.cpu.live,rfl,rfl,h.cpu.regs,h.cpu.direction,h.cpu.fp⟩,h.filled⟩ rfl)

private theorem branchBack (ha : admitted e m a) (h : Ready e m a n 710 s)
    (ok : need a ≤ a.extent) (hn : n ≤ words a)
    (tr : Log) (acc : List DataAccess)
    (next : ∀ t, Ready e m a n 677 t → t.regs = s.regs → Runs e m a t tr acc) :
    Runs e m a s ((e.base+addr 710,again)::tr) acc := by
  have bytes := loaded ha (h.frame (.inr ⟨ok,hn⟩))
  have loc : s.rip + addr 2 + (-35) = e.base + addr 677 := by
    rw [h.cpu.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 2 + (-35)) = true := by
    rw [loc];exact (bytes.2 ⟨677,by rw [bodySize];decide⟩).1
  have stepEq : {s with rip := e.base + addr 677} = step again s := by
    rw [again,step_jmp_rel _ h.cpu.live canon,loc]
  exact prepend ha h.cpu bytes (op := again) rfl (by decide) stepEq rfl rfl rfl (items := []) rfl
    (next _ ⟨⟨h.cpu.live,rfl,rfl,h.cpu.regs,h.cpu.direction,h.cpu.fp⟩,h.filled⟩ rfl)

private theorem dispatch (ha : admitted e m a) (ok : need a ≤ a.extent)
    (h : Ready e m a n 677 s) (hn : n ≤ words a) (dst : Nat)
    (take : (if s.regs.get .rcx = 0 then 712 else 682) = dst)
    (tr : Log) (acc : List DataAccess)
    (next : ∀ t, Ready e m a n dst t → t.regs = s.regs → Runs e m a t tr acc) :
    Runs e m a s ((e.base+addr 677,isZero)::(e.base+addr 680,empty)::tr) acc := by
  let b := Lantern.Proofs.X86_64.lantern_node_body_item.tested s .rcx
  have h' : Ready e m a n 680 b :=
    ⟨h.cpu.same (t := b) (len := 3) h.cpu.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl,h.filled⟩
  have sz : n = 0 ∨ (need a ≤ a.extent ∧ n ≤ words a) := Or.inr ⟨ok,hn⟩
  refine prepend ha h.cpu (loaded ha (h.frame sz)) (op := isZero) rfl (by decide)
    (doTest s .rcx h.cpu.live).symm rfl rfl rfl (items := []) rfl ?_
  refine branch ha h' sz .e 2 30 712 dst rfl (by decide) rfl (by decide) ?_ _ _ next
  simp only [show Cc.e.eval b.flags = _ from testFlag s .rcx,decide_eq_true_eq];exact take

private theorem repeatStores (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    (j n : Nat) (eq : j+n = responses a) (H : Ready e m a (45+j*4) 677 s)
    (ptr : s.regs.get .rax = addr (responseAt a j)) (cnt : s.regs.get .rcx = addr n)
    (stride : s.regs.get .r8 = addr (NodeSize.responseStride a.r)) (clearReg : s.regs.get .r10 = 0) :
    Runs e m a s (rounds e n) (responseAccess e a j n) := by
  have lim : 45+j*4 ≤ words a := by unfold words;omega
  induction n generalizing j s with
  | zero =>
    refine dispatch ha ok H lim 712 (by rw [cnt];rfl) _ _ ?_
    intro b hb _
    have hf : Filled m a (words a) b.mem.read := by rw [words,← eq];exact hb.filled
    obtain ⟨p,z⟩ := zeroed hb.cpu (b := step zeroStatus b) rfl
    exact prepend ha hb.cpu (loaded ha (hb.frame (.inr ⟨ok,lim⟩))) (op := zeroStatus) rfl
      (by decide) rfl rfl rfl rfl (items := []) rfl
      (done ha 714 rfl (by decide) _ p 0 z (hf.finish ok))
  | succ n ih =>
    have room : j < responses a := by omega
    have lt : n+1 < 2^64 := Nat.lt_of_le_of_lt (by omega : n+1 ≤ responses a) (a.r .responses).toBitVec.isLt
    have nz : s.regs.get .rcx ≠ 0 := by
      rw [cnt];intro heq
      have t := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt] at t
      change n+1 = 0 at t;omega
    refine dispatch ha ok H lim 682 (ite_eq_right nz) _ _ ?_
    intro s1 H1 K1
    refine alu ha H1 (.inr ⟨ok,lim⟩) (copyReg .r9 .rdx) rfl (by decide) .r9 (by simp)
      (addr a.node) ?_ rfl rfl rfl rfl _ _ ?_
    · have t := change75 s1 H1.cpu.live
      rw [node ha H1] at t;exact t
    intro s2 H2 V2 K2
    refine alu ha H2 (.inr ⟨ok,lim⟩) (binReg .add .r9 .rax) rfl (by decide) .r9 (by simp)
      (addr (a.node+responseAt a j)) ?_ rfl rfl rfl rfl _ _ ?_
    · have t := change76 s2 H2.cpu.live
      rw [V2,K2 .rax (by decide),K1,ptr,← BitVec.ofNat_add] at t;exact t
    intro s3 H3 V3 K3
    have Z3 : s3.regs.get .r10 = 0 := by rw [K3 _ (by decide),K2 _ (by decide),K1,clearReg]
    refine wr ha he ok H3 .r10 .r9 0 3 (respIndex room (by decide : 0 < 4))
      rfl (by decide) ?_ ?_ _ _ ?_
    · rw [V3]
      change addr (a.node + responseAt a j) + addr 0 = addr (cell a (45+j*4+0))
      rw [← BitVec.ofNat_add,cell,respOffset _ _ _ (by decide),Nat.add_assoc]
    · rw [Z3,fieldResp _ (by omega)];rfl
    intro s4 H4 K4
    refine wr ha he ok H4 .r10 .r9 8 4 (respIndex room (by decide : 1 < 4))
      rfl (by decide) ?_ ?_ _ _ ?_
    · rw [K4,V3]
      change addr (a.node + responseAt a j) + addr 8 = addr (cell a (45+j*4+1))
      rw [← BitVec.ofNat_add,cell,respOffset _ _ _ (by decide),Nat.add_assoc]
    · rw [K4,Z3,fieldResp _ (by omega)];rfl
    intro s5 H5 K5
    refine wr ha he ok H5 .r10 .r9 16 4 (respIndex room (by decide : 2 < 4))
      rfl (by decide) ?_ ?_ _ _ ?_
    · rw [K5,K4,V3]
      change addr (a.node + responseAt a j) + addr 16 = addr (cell a (45+j*4+2))
      rw [← BitVec.ofNat_add,cell,respOffset _ _ _ (by decide),Nat.add_assoc]
    · rw [K5,K4,Z3,fieldResp _ (by omega)];rfl
    intro s6 H6 K6
    refine wr ha he ok H6 .r10 .r9 24 4 (respIndex room (by decide : 3 < 4))
      rfl (by decide) ?_ ?_ _ _ ?_
    · rw [K6,K5,K4,V3]
      change addr (a.node + responseAt a j) + addr 24 = addr (cell a (45+j*4+3))
      rw [← BitVec.ofNat_add,cell,respOffset _ _ _ (by decide),Nat.add_assoc]
    · rw [K6,K5,K4,Z3,fieldResp _ (by omega)];rfl
    intro s7 H7 K7
    have more : 45+j*4+4 ≤ words a := by unfold words;omega
    refine alu ha H7 (.inr ⟨ok,more⟩) (binReg .add .rax .r8) rfl (by decide) .rax (by simp)
      (addr (responseAt a (j+1))) ?_ rfl rfl rfl rfl _ _ ?_
    · have t := change148 s7 H7.cpu.live
      rw [K7,K7,K6,K6,K5,K5,K4,K4,K3 .rax (by decide),K3 .r8 (by decide),K2 .rax (by decide),
        K2 .r8 (by decide),K1,ptr,stride,← BitVec.ofNat_add,← respNext] at t
      exact t
    intro s8 H8 V8 K8
    refine alu ha H8 (.inr ⟨ok,more⟩) (binImm .sub .rcx 1) rfl (by decide) .rcx (by simp)
      (addr n) ?_ rfl rfl rfl rfl _ _ ?_
    · have t := change149 s8 H8.cpu.live
      rw [K8 .rcx (by decide),K7,K6,K5,K4,K3 .rcx (by decide),K2 .rcx (by decide),K1,cnt,
        show addr (n+1) = addr n + 1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel] at t
      exact t
    intro s9 H9 V9 K9
    refine branchBack ha H9 ok more _ _ ?_
    intro s10 H10 K10
    refine ih (j+1) (by omega) ?_ ?_ ?_ ?_ ?_ (by omega)
    · rw [show 45+(j+1)*4 = 45+j*4+4 by omega];exact H10
    · rw [K10,K9 _ (by decide),V8]
    · rw [K10,V9]
    · rw [K10,K9 _ (by decide),K8 _ (by decide),K7,K6,K5,K4,K3 _ (by decide),K2 _ (by decide),K1,stride]
    · rw [K10,K9 _ (by decide),K8 _ (by decide),K7,K6,K5,K4,Z3]

private theorem rootScale (n : Nat) : addr n <<< (3:Nat) = addr (n*8) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  exact (BitVec.ofNat_mul ..).symm

private theorem block133 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s133 : Cpu} (H133 : Ready e m a 42 634 s133)
    (R133_r10 : s133.regs.get .r10 = 0)
    (R133_rax : s133.regs.get .rax = (addr (pos a 17)))
    : Runs e m a s133 ((bodyLog e a).drop 129) ((bodyAccess e a).drop 61) := by
  refine readRoom ha he ok H133 (by decide) .r8 .responseBytes 7 (by simp) rfl (by decide) _ _ ?_
  intro s134 H134 R134_r8 K134
  have R134_r10 := (K134 .r10 (by decide)).trans R133_r10
  have R134_rax := (K134 .rax (by decide)).trans R133_rax
  refine alu ha H134 (.inr ⟨ok,by unfold words;omega⟩) (binImm .add .r8 39) rfl (by decide) .r8 (by simp)
    ((addr (a.r .responseBytes).toNat) + addr 39) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change134 s134 H134.cpu.live
    rw [R134_r8] at t
    exact t
  intro s135 H135 R135_r8 K135
  have R135_r10 := (K135 .r10 (by decide)).trans R134_r10
  have R135_rax := (K135 .rax (by decide)).trans R134_rax
  refine alu ha H135 (.inr ⟨ok,by unfold words;omega⟩) (mask .r8) rfl (by decide) .r8 (by simp)
    (addr (NodeSize.responseStride a.r)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change6 s135 H135.cpu.live
    rw [R135_r8,responseWord a] at t
    exact t
  intro s136 H136 R136_r8 K136
  have R136_r10 := (K136 .r10 (by decide)).trans R135_r10
  have R136_rax := (K136 .rax (by decide)).trans R135_rax
  refine wr ha he ok H136 .r8 .rdx 5960 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H136,← BitVec.ofNat_add];rfl
  · exact R136_r8
  intro s137 H137 K137
  have R137_r10 := (K137 .r10).trans R136_r10
  have R137_r8 := (K137 .r8).trans R136_r8
  have R137_rax := (K137 .rax).trans R136_rax
  refine wr ha he ok H137 .rax .rdx 5944 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H137,← BitVec.ofNat_add];rfl
  · exact R137_rax
  intro s138 H138 K138
  have R138_r10 := (K138 .r10).trans R137_r10
  have R138_r8 := (K138 .r8).trans R137_r8
  have R138_rax := (K138 .rax).trans R137_rax
  refine readRoom ha he ok H138 (by decide) .rcx .responses 7 (by simp) rfl (by decide) _ _ ?_
  intro s139 H139 R139_rcx K139
  have R139_r10 := (K139 .r10 (by decide)).trans R138_r10
  have R139_r8 := (K139 .r8 (by decide)).trans R138_r8
  have R139_rax := (K139 .rax (by decide)).trans R138_rax
  refine wr ha he ok H139 .rcx .rdx 5952 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H139,← BitVec.ofNat_add];rfl
  · exact R139_rcx
  intro s140 H140 K140
  have R140_r10 := (K140 .r10).trans R139_r10
  have R140_r8 := (K140 .r8).trans R139_r8
  have R140_rax := (K140 .rax).trans R139_rax
  have R140_rcx := (K140 .rcx).trans R139_rcx
  exact repeatStores ha he ok 0 (responses a) (Nat.zero_add _) H140
    (by rw [responseAt,Nat.zero_mul,Nat.add_zero];exact R140_rax) R140_rcx R140_r8 R140_r10

private theorem block121 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s121 : Cpu} (H121 : Ready e m a 38 566 s121)
    (R121_r10 : s121.regs.get .r10 = 0)
    (R121_rax : s121.regs.get .rax = (addr (pos a 15)))
    : Runs e m a s121 ((bodyLog e a).drop 117) ((bodyAccess e a).drop 55) := by
  refine wr ha he ok H121 .rax .rdx 5720 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H121,← BitVec.ofNat_add];rfl
  · exact R121_rax
  intro s122 H122 K122
  have R122_r10 := (K122 .r10).trans R121_r10
  have R122_rax := (K122 .rax).trans R121_rax
  refine wr ha he ok H122 .r10 .rdx 5728 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H122,← BitVec.ofNat_add];rfl
  · exact R122_r10
  intro s123 H123 K123
  have R123_r10 := (K123 .r10).trans R122_r10
  have R123_rax := (K123 .rax).trans R122_rax
  refine readRoom ha he ok H123 (by decide) .rcx .eth1Deposits 7 (by simp) rfl (by decide) _ _ ?_
  intro s124 H124 R124_rcx K124
  have R124_r10 := (K124 .r10 (by decide)).trans R123_r10
  have R124_rax := (K124 .rax (by decide)).trans R123_rax
  refine alu ha H124 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 32 6) rfl (by decide) .r11 (by simp)
    (addr 32) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change124 s124 H124.cpu.live
    exact t
  intro s125 H125 R125_r11 K125
  have R125_r10 := (K125 .r10 (by decide)).trans R124_r10
  have R125_rax := (K125 .rax (by decide)).trans R124_rax
  have R125_rcx := (K125 .rcx (by decide)).trans R124_rcx
  refine alu ha H125 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 15)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s125 H125.cpu.live
    rw [R125_rcx,R125_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s126 H126 R126_rcx K126
  have R126_r10 := (K126 .r10 (by decide)).trans R125_r10
  have R126_rax := (K126 .rax (by decide)).trans R125_rax
  refine alu ha H126 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 16)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s126 H126.cpu.live
    rw [R126_rax,R126_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s127 H127 R127_rax K127
  have R127_r10 := (K127 .r10 (by decide)).trans R126_r10
  refine wr ha he ok H127 .rax .rdx 5736 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H127,← BitVec.ofNat_add];rfl
  · exact R127_rax
  intro s128 H128 K128
  have R128_r10 := (K128 .r10).trans R127_r10
  have R128_rax := (K128 .rax).trans R127_rax
  refine wr ha he ok H128 .r10 .rdx 5744 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H128,← BitVec.ofNat_add];rfl
  · exact R128_r10
  intro s129 H129 K129
  have R129_r10 := (K129 .r10).trans R128_r10
  have R129_rax := (K129 .rax).trans R128_rax
  refine readRoom ha he ok H129 (by decide) .rcx .eth1Deposits 7 (by simp) rfl (by decide) _ _ ?_
  intro s130 H130 R130_rcx K130
  have R130_r10 := (K130 .r10 (by decide)).trans R129_r10
  have R130_rax := (K130 .rax (by decide)).trans R129_rax
  refine alu ha H130 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 48 6) rfl (by decide) .r11 (by simp)
    (addr 48) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change19 s130 H130.cpu.live
    exact t
  intro s131 H131 R131_r11 K131
  have R131_r10 := (K131 .r10 (by decide)).trans R130_r10
  have R131_rax := (K131 .rax (by decide)).trans R130_rax
  have R131_rcx := (K131 .rcx (by decide)).trans R130_rcx
  refine alu ha H131 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 16)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s131 H131.cpu.live
    rw [R131_rcx,R131_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s132 H132 R132_rcx K132
  have R132_r10 := (K132 .r10 (by decide)).trans R131_r10
  have R132_rax := (K132 .rax (by decide)).trans R131_rax
  refine alu ha H132 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 17)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s132 H132.cpu.live
    rw [R132_rax,R132_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s133 H133 R133_rax K133
  have R133_r10 := (K133 .r10 (by decide)).trans R132_r10
  exact block133 ha he ok H133 R133_r10 R133_rax

private theorem block109 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s109 : Cpu} (H109 : Ready e m a 34 501 s109)
    (R109_r10 : s109.regs.get .r10 = 0)
    (R109_rax : s109.regs.get .rax = (addr (pos a 13)))
    : Runs e m a s109 ((bodyLog e a).drop 105) ((bodyAccess e a).drop 49) := by
  refine wr ha he ok H109 .rax .rdx 5688 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H109,← BitVec.ofNat_add];rfl
  · exact R109_rax
  intro s110 H110 K110
  have R110_r10 := (K110 .r10).trans R109_r10
  have R110_rax := (K110 .rax).trans R109_rax
  refine wr ha he ok H110 .r10 .rdx 5696 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H110,← BitVec.ofNat_add];rfl
  · exact R110_r10
  intro s111 H111 K111
  have R111_r10 := (K111 .r10).trans R110_r10
  have R111_rax := (K111 .rax).trans R110_rax
  refine readRoom ha he ok H111 (by decide) .rcx .eth1Blocks 4 (by simp) rfl (by decide) _ _ ?_
  intro s112 H112 R112_rcx K112
  have R112_r10 := (K112 .r10 (by decide)).trans R111_r10
  have R112_rax := (K112 .rax (by decide)).trans R111_rax
  refine alu ha H112 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 88 6) rfl (by decide) .r11 (by simp)
    (addr 88) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change112 s112 H112.cpu.live
    exact t
  intro s113 H113 R113_r11 K113
  have R113_r10 := (K113 .r10 (by decide)).trans R112_r10
  have R113_rax := (K113 .rax (by decide)).trans R112_rax
  have R113_rcx := (K113 .rcx (by decide)).trans R112_rcx
  refine alu ha H113 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 13)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s113 H113.cpu.live
    rw [R113_rcx,R113_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s114 H114 R114_rcx K114
  have R114_r10 := (K114 .r10 (by decide)).trans R113_r10
  have R114_rax := (K114 .rax (by decide)).trans R113_rax
  refine alu ha H114 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 14)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s114 H114.cpu.live
    rw [R114_rax,R114_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s115 H115 R115_rax K115
  have R115_r10 := (K115 .r10 (by decide)).trans R114_r10
  refine wr ha he ok H115 .rax .rdx 5704 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H115,← BitVec.ofNat_add];rfl
  · exact R115_rax
  intro s116 H116 K116
  have R116_r10 := (K116 .r10).trans R115_r10
  have R116_rax := (K116 .rax).trans R115_rax
  refine wr ha he ok H116 .r10 .rdx 5712 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H116,← BitVec.ofNat_add];rfl
  · exact R116_r10
  intro s117 H117 K117
  have R117_r10 := (K117 .r10).trans R116_r10
  have R117_rax := (K117 .rax).trans R116_rax
  refine readRoom ha he ok H117 (by decide) .rcx .eth1Deposits 7 (by simp) rfl (by decide) _ _ ?_
  intro s118 H118 R118_rcx K118
  have R118_r10 := (K118 .r10 (by decide)).trans R117_r10
  have R118_rax := (K118 .rax (by decide)).trans R117_rax
  refine alu ha H118 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 200 6) rfl (by decide) .r11 (by simp)
    (addr 200) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change118 s118 H118.cpu.live
    exact t
  intro s119 H119 R119_r11 K119
  have R119_r10 := (K119 .r10 (by decide)).trans R118_r10
  have R119_rax := (K119 .rax (by decide)).trans R118_rax
  have R119_rcx := (K119 .rcx (by decide)).trans R118_rcx
  refine alu ha H119 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 14)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s119 H119.cpu.live
    rw [R119_rcx,R119_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s120 H120 R120_rcx K120
  have R120_r10 := (K120 .r10 (by decide)).trans R119_r10
  have R120_rax := (K120 .rax (by decide)).trans R119_rax
  refine alu ha H120 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 15)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s120 H120.cpu.live
    rw [R120_rax,R120_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s121 H121 R121_rax K121
  have R121_r10 := (K121 .r10 (by decide)).trans R120_r10
  exact block121 ha he ok H121 R121_r10 R121_rax

private theorem block98 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s98 : Cpu} (H98 : Ready e m a 33 460 s98)
    (R98_r10 : s98.regs.get .r10 = 0)
    (R98_rax : s98.regs.get .rax = (addr (pos a 12)))
    : Runs e m a s98 ((bodyLog e a).drop 94) ((bodyAccess e a).drop 46) := by
  refine readRoom ha he ok H98 (by decide) .rcx .dbSlots 4 (by simp) rfl (by decide) _ _ ?_
  intro s99 H99 R99_rcx K99
  have R99_r10 := (K99 .r10 (by decide)).trans R98_r10
  have R99_rax := (K99 .rax (by decide)).trans R98_rax
  refine alu ha H99 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 104 6) rfl (by decide) .r11 (by simp)
    (addr 104) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change99 s99 H99.cpu.live
    exact t
  intro s100 H100 R100_r11 K100
  have R100_r10 := (K100 .r10 (by decide)).trans R99_r10
  have R100_rax := (K100 .rax (by decide)).trans R99_rax
  have R100_rcx := (K100 .rcx (by decide)).trans R99_rcx
  refine alu ha H100 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr ((a.r .dbSlots).toNat * 104)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s100 H100.cpu.live
    rw [R100_rcx,R100_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s101 H101 R101_rcx K101
  have R101_r10 := (K101 .r10 (by decide)).trans R100_r10
  have R101_rax := (K101 .rax (by decide)).trans R100_rax
  refine readRoom ha he ok H101 (by decide) .r8 .dbRoots 4 (by simp) rfl (by decide) _ _ ?_
  intro s102 H102 R102_r8 K102
  have R102_r10 := (K102 .r10 (by decide)).trans R101_r10
  have R102_rax := (K102 .rax (by decide)).trans R101_rax
  have R102_rcx := (K102 .rcx (by decide)).trans R101_rcx
  refine alu ha H102 (.inr ⟨ok,by unfold words;omega⟩) (scale) rfl (by decide) .r8 (by simp)
    (addr ((a.r .dbRoots).toNat * 8)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change102 s102 H102.cpu.live
    rw [R102_r8,rootScale] at t
    exact t
  intro s103 H103 R103_r8 K103
  have R103_r10 := (K103 .r10 (by decide)).trans R102_r10
  have R103_rax := (K103 .rax (by decide)).trans R102_rax
  have R103_rcx := (K103 .rcx (by decide)).trans R102_rcx
  refine alu ha H103 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rcx .r8) rfl (by decide) .rcx (by simp)
    (addr ((a.r .dbRoots).toNat * 8 + (a.r .dbSlots).toNat * 104)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change103 s103 H103.cpu.live
    rw [R103_rcx,R103_r8,BitVec.add_comm,← BitVec.ofNat_add] at t
    exact t
  intro s104 H104 R104_rcx K104
  have R104_r10 := (K104 .r10 (by decide)).trans R103_r10
  have R104_rax := (K104 .rax (by decide)).trans R103_rax
  refine alu ha H104 (.inr ⟨ok,by unfold words;omega⟩) (binImm .add .rcx 64) rfl (by decide) .rcx (by simp)
    (addr (width a 12)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change104 s104 H104.cpu.live
    rw [R104_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s105 H105 R105_rcx K105
  have R105_r10 := (K105 .r10 (by decide)).trans R104_r10
  have R105_rax := (K105 .rax (by decide)).trans R104_rax
  refine alu ha H105 (.inr ⟨ok,by unfold words;omega⟩) (copyReg .r9 .rdx) rfl (by decide) .r9 (by simp)
    (addr a.node) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change75 s105 H105.cpu.live
    rw [node ha H105] at t
    exact t
  intro s106 H106 R106_r9 K106
  have R106_r10 := (K106 .r10 (by decide)).trans R105_r10
  have R106_rax := (K106 .rax (by decide)).trans R105_rax
  have R106_rcx := (K106 .rcx (by decide)).trans R105_rcx
  refine alu ha H106 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .r9 .rax) rfl (by decide) .r9 (by simp)
    (addr (a.node + pos a 12)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change76 s106 H106.cpu.live
    rw [R106_r9,R106_rax,← BitVec.ofNat_add] at t
    exact t
  intro s107 H107 R107_r9 K107
  have R107_r10 := (K107 .r10 (by decide)).trans R106_r10
  have R107_rax := (K107 .rax (by decide)).trans R106_rax
  have R107_rcx := (K107 .rcx (by decide)).trans R106_rcx
  refine wr ha he ok H107 .rcx .r9 0 3 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [R107_r9,← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R107_rcx
  intro s108 H108 K108
  have R108_r10 := (K108 .r10).trans R107_r10
  have R108_rax := (K108 .rax).trans R107_rax
  have R108_rcx := (K108 .rcx).trans R107_rcx
  refine alu ha H108 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 13)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s108 H108.cpu.live
    rw [R108_rax,R108_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s109 H109 R109_rax K109
  have R109_r10 := (K109 .r10 (by decide)).trans R108_r10
  exact block109 ha he ok H109 R109_r10 R109_rax

private theorem block86 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s86 : Cpu} (H86 : Ready e m a 28 406 s86)
    (R86_r10 : s86.regs.get .r10 = 0)
    (R86_rax : s86.regs.get .rax = (addr (pos a 11)))
    (R86_rcx : s86.regs.get .rcx = (addr (a.r .engineBytes).toNat))
    : Runs e m a s86 ((bodyLog e a).drop 82) ((bodyAccess e a).drop 41) := by
  refine alu ha H86 (.inr ⟨ok,by unfold words;omega⟩) (binImm .add .rcx 31) rfl (by decide) .rcx (by simp)
    ((addr (a.r .engineBytes).toNat) + addr 31) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change73 s86 H86.cpu.live
    rw [R86_rcx] at t
    exact t
  intro s87 H87 R87_rcx K87
  have R87_r10 := (K87 .r10 (by decide)).trans R86_r10
  have R87_rax := (K87 .rax (by decide)).trans R86_rax
  refine alu ha H87 (.inr ⟨ok,by unfold words;omega⟩) (mask .rcx) rfl (by decide) .rcx (by simp)
    (addr (width a 11)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change74 s87 H87.cpu.live
    rw [R87_rcx,listWord (a.r .engineBytes).toNat] at t
    exact t
  intro s88 H88 R88_rcx K88
  have R88_r10 := (K88 .r10 (by decide)).trans R87_r10
  have R88_rax := (K88 .rax (by decide)).trans R87_rax
  refine alu ha H88 (.inr ⟨ok,by unfold words;omega⟩) (copyReg .r9 .rdx) rfl (by decide) .r9 (by simp)
    (addr a.node) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change75 s88 H88.cpu.live
    rw [node ha H88] at t
    exact t
  intro s89 H89 R89_r9 K89
  have R89_r10 := (K89 .r10 (by decide)).trans R88_r10
  have R89_rax := (K89 .rax (by decide)).trans R88_rax
  have R89_rcx := (K89 .rcx (by decide)).trans R88_rcx
  refine alu ha H89 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .r9 .rax) rfl (by decide) .r9 (by simp)
    (addr (a.node + pos a 11)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change76 s89 H89.cpu.live
    rw [R89_r9,R89_rax,← BitVec.ofNat_add] at t
    exact t
  intro s90 H90 R90_r9 K90
  have R90_r10 := (K90 .r10 (by decide)).trans R89_r10
  have R90_rax := (K90 .rax (by decide)).trans R89_rax
  have R90_rcx := (K90 .rcx (by decide)).trans R89_rcx
  refine wr ha he ok H90 .rcx .r9 0 3 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [R90_r9,← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R90_rcx
  intro s91 H91 K91
  have R91_r10 := (K91 .r10).trans R90_r10
  have R91_r9 := (K91 .r9).trans R90_r9
  have R91_rax := (K91 .rax).trans R90_rax
  have R91_rcx := (K91 .rcx).trans R90_rcx
  refine alu ha H91 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 24 6) rfl (by decide) .r11 (by simp)
    (addr 24) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change78 s91 H91.cpu.live
    exact t
  intro s92 H92 R92_r11 K92
  have R92_r10 := (K92 .r10 (by decide)).trans R91_r10
  have R92_r9 := (K92 .r9 (by decide)).trans R91_r9
  have R92_rax := (K92 .rax (by decide)).trans R91_rax
  have R92_rcx := (K92 .rcx (by decide)).trans R91_rcx
  refine wr ha he ok H92 .r11 .r9 8 4 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [R92_r9,← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R92_r11
  intro s93 H93 K93
  have R93_r10 := (K93 .r10).trans R92_r10
  have R93_r9 := (K93 .r9).trans R92_r9
  have R93_rax := (K93 .rax).trans R92_rax
  have R93_rcx := (K93 .rcx).trans R92_rcx
  refine wr ha he ok H93 .r10 .r9 16 4 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [R93_r9,← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R93_r10
  intro s94 H94 K94
  have R94_r10 := (K94 .r10).trans R93_r10
  have R94_rax := (K94 .rax).trans R93_rax
  have R94_rcx := (K94 .rcx).trans R93_rcx
  refine alu ha H94 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 12)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s94 H94.cpu.live
    rw [R94_rax,R94_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s95 H95 R95_rax K95
  have R95_r10 := (K95 .r10 (by decide)).trans R94_r10
  refine wr ha he ok H95 .rax .rdx 464 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H95,← BitVec.ofNat_add];rfl
  · exact R95_rax
  intro s96 H96 K96
  have R96_r10 := (K96 .r10).trans R95_r10
  have R96_rax := (K96 .rax).trans R95_rax
  refine alu ha H96 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 1 6) rfl (by decide) .r11 (by simp)
    (addr 1) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change70 s96 H96.cpu.live
    exact t
  intro s97 H97 R97_r11 K97
  have R97_r10 := (K97 .r10 (by decide)).trans R96_r10
  have R97_rax := (K97 .rax (by decide)).trans R96_rax
  refine wr ha he ok H97 .r11 .rdx 472 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H97,← BitVec.ofNat_add];rfl
  · exact R97_r11
  intro s98 H98 K98
  have R98_r10 := (K98 .r10).trans R97_r10
  have R98_rax := (K98 .rax).trans R97_rax
  exact block98 ha he ok H98 R98_r10 R98_rax

private theorem block75 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s75 : Cpu} (H75 : Ready e m a 23 356 s75)
    (R75_r10 : s75.regs.get .r10 = 0)
    (R75_rax : s75.regs.get .rax = (addr (pos a 10)))
    (R75_rcx : s75.regs.get .rcx = (addr (width a 10)))
    : Runs e m a s75 ((bodyLog e a).drop 71) ((bodyAccess e a).drop 35) := by
  refine alu ha H75 (.inr ⟨ok,by unfold words;omega⟩) (copyReg .r9 .rdx) rfl (by decide) .r9 (by simp)
    (addr a.node) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change75 s75 H75.cpu.live
    rw [node ha H75] at t
    exact t
  intro s76 H76 R76_r9 K76
  have R76_r10 := (K76 .r10 (by decide)).trans R75_r10
  have R76_rax := (K76 .rax (by decide)).trans R75_rax
  have R76_rcx := (K76 .rcx (by decide)).trans R75_rcx
  refine alu ha H76 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .r9 .rax) rfl (by decide) .r9 (by simp)
    (addr (a.node + pos a 10)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change76 s76 H76.cpu.live
    rw [R76_r9,R76_rax,← BitVec.ofNat_add] at t
    exact t
  intro s77 H77 R77_r9 K77
  have R77_r10 := (K77 .r10 (by decide)).trans R76_r10
  have R77_rax := (K77 .rax (by decide)).trans R76_rax
  have R77_rcx := (K77 .rcx (by decide)).trans R76_rcx
  refine wr ha he ok H77 .rcx .r9 0 3 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [R77_r9,← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R77_rcx
  intro s78 H78 K78
  have R78_r10 := (K78 .r10).trans R77_r10
  have R78_r9 := (K78 .r9).trans R77_r9
  have R78_rax := (K78 .rax).trans R77_rax
  have R78_rcx := (K78 .rcx).trans R77_rcx
  refine alu ha H78 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 24 6) rfl (by decide) .r11 (by simp)
    (addr 24) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change78 s78 H78.cpu.live
    exact t
  intro s79 H79 R79_r11 K79
  have R79_r10 := (K79 .r10 (by decide)).trans R78_r10
  have R79_r9 := (K79 .r9 (by decide)).trans R78_r9
  have R79_rax := (K79 .rax (by decide)).trans R78_rax
  have R79_rcx := (K79 .rcx (by decide)).trans R78_rcx
  refine wr ha he ok H79 .r11 .r9 8 4 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [R79_r9,← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R79_r11
  intro s80 H80 K80
  have R80_r10 := (K80 .r10).trans R79_r10
  have R80_r9 := (K80 .r9).trans R79_r9
  have R80_rax := (K80 .rax).trans R79_rax
  have R80_rcx := (K80 .rcx).trans R79_rcx
  refine wr ha he ok H80 .r10 .r9 16 4 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [R80_r9,← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R80_r10
  intro s81 H81 K81
  have R81_r10 := (K81 .r10).trans R80_r10
  have R81_rax := (K81 .rax).trans R80_rax
  have R81_rcx := (K81 .rcx).trans R80_rcx
  refine alu ha H81 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 11)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s81 H81.cpu.live
    rw [R81_rax,R81_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s82 H82 R82_rax K82
  have R82_r10 := (K82 .r10 (by decide)).trans R81_r10
  refine wr ha he ok H82 .rax .rdx 408 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H82,← BitVec.ofNat_add];rfl
  · exact R82_rax
  intro s83 H83 K83
  have R83_r10 := (K83 .r10).trans R82_r10
  have R83_rax := (K83 .rax).trans R82_rax
  refine alu ha H83 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 1 6) rfl (by decide) .r11 (by simp)
    (addr 1) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change70 s83 H83.cpu.live
    exact t
  intro s84 H84 R84_r11 K84
  have R84_r10 := (K84 .r10 (by decide)).trans R83_r10
  have R84_rax := (K84 .rax (by decide)).trans R83_rax
  refine wr ha he ok H84 .r11 .rdx 416 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H84,← BitVec.ofNat_add];rfl
  · exact R84_r11
  intro s85 H85 K85
  have R85_r10 := (K85 .r10).trans R84_r10
  have R85_rax := (K85 .rax).trans R84_rax
  refine readRoom ha he ok H85 (by decide) .rcx .engineBytes 4 (by simp) rfl (by decide) _ _ ?_
  intro s86 H86 R86_rcx K86
  have R86_r10 := (K86 .r10 (by decide)).trans R85_r10
  have R86_rax := (K86 .rax (by decide)).trans R85_rax
  exact block86 ha he ok H86 R86_r10 R86_rax R86_rcx

private theorem block65 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s65 : Cpu} (H65 : Ready e m a 21 307 s65)
    (R65_r10 : s65.regs.get .r10 = 0)
    (R65_rax : s65.regs.get .rax = (addr (pos a 9)))
    : Runs e m a s65 ((bodyLog e a).drop 61) ((bodyAccess e a).drop 31) := by
  refine readRoom ha he ok H65 (by decide) .rcx .proposers 4 (by simp) rfl (by decide) _ _ ?_
  intro s66 H66 R66_rcx K66
  have R66_r10 := (K66 .r10 (by decide)).trans R65_r10
  have R66_rax := (K66 .rax (by decide)).trans R65_rax
  refine alu ha H66 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 136 6) rfl (by decide) .r11 (by simp)
    (addr 136) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change66 s66 H66.cpu.live
    exact t
  intro s67 H67 R67_r11 K67
  have R67_r10 := (K67 .r10 (by decide)).trans R66_r10
  have R67_rax := (K67 .rax (by decide)).trans R66_rax
  have R67_rcx := (K67 .rcx (by decide)).trans R66_rcx
  refine alu ha H67 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 9)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s67 H67.cpu.live
    rw [R67_rcx,R67_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s68 H68 R68_rcx K68
  have R68_r10 := (K68 .r10 (by decide)).trans R67_r10
  have R68_rax := (K68 .rax (by decide)).trans R67_rax
  refine alu ha H68 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 10)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s68 H68.cpu.live
    rw [R68_rax,R68_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s69 H69 R69_rax K69
  have R69_r10 := (K69 .r10 (by decide)).trans R68_r10
  refine wr ha he ok H69 .rax .rdx 152 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H69,← BitVec.ofNat_add];rfl
  · exact R69_rax
  intro s70 H70 K70
  have R70_r10 := (K70 .r10).trans R69_r10
  have R70_rax := (K70 .rax).trans R69_rax
  refine alu ha H70 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 1 6) rfl (by decide) .r11 (by simp)
    (addr 1) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change70 s70 H70.cpu.live
    exact t
  intro s71 H71 R71_r11 K71
  have R71_r10 := (K71 .r10 (by decide)).trans R70_r10
  have R71_rax := (K71 .rax (by decide)).trans R70_rax
  refine wr ha he ok H71 .r11 .rdx 160 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H71,← BitVec.ofNat_add];rfl
  · exact R71_r11
  intro s72 H72 K72
  have R72_r10 := (K72 .r10).trans R71_r10
  have R72_rax := (K72 .rax).trans R71_rax
  refine readRoom ha he ok H72 (by decide) .rcx .p2pOut 4 (by simp) rfl (by decide) _ _ ?_
  intro s73 H73 R73_rcx K73
  have R73_r10 := (K73 .r10 (by decide)).trans R72_r10
  have R73_rax := (K73 .rax (by decide)).trans R72_rax
  refine alu ha H73 (.inr ⟨ok,by unfold words;omega⟩) (binImm .add .rcx 31) rfl (by decide) .rcx (by simp)
    ((addr (a.r .p2pOut).toNat) + addr 31) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change73 s73 H73.cpu.live
    rw [R73_rcx] at t
    exact t
  intro s74 H74 R74_rcx K74
  have R74_r10 := (K74 .r10 (by decide)).trans R73_r10
  have R74_rax := (K74 .rax (by decide)).trans R73_rax
  refine alu ha H74 (.inr ⟨ok,by unfold words;omega⟩) (mask .rcx) rfl (by decide) .rcx (by simp)
    (addr (width a 10)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change74 s74 H74.cpu.live
    rw [R74_rcx,listWord (a.r .p2pOut).toNat] at t
    exact t
  intro s75 H75 R75_rcx K75
  have R75_r10 := (K75 .r10 (by decide)).trans R74_r10
  have R75_rax := (K75 .rax (by decide)).trans R74_rax
  exact block75 ha he ok H75 R75_r10 R75_rax R75_rcx

private theorem block53 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s53 : Cpu} (H53 : Ready e m a 17 245 s53)
    (R53_r10 : s53.regs.get .r10 = 0)
    (R53_rax : s53.regs.get .rax = (addr (pos a 7)))
    : Runs e m a s53 ((bodyLog e a).drop 49) ((bodyAccess e a).drop 25) := by
  refine readRoom ha he ok H53 (by decide) .rcx .apiStreams 4 (by simp) rfl (by decide) _ _ ?_
  intro s54 H54 R54_rcx K54
  have R54_r10 := (K54 .r10 (by decide)).trans R53_r10
  have R54_rax := (K54 .rax (by decide)).trans R53_rax
  refine alu ha H54 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 720 6) rfl (by decide) .r11 (by simp)
    (addr 720) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change54 s54 H54.cpu.live
    exact t
  intro s55 H55 R55_r11 K55
  have R55_r10 := (K55 .r10 (by decide)).trans R54_r10
  have R55_rax := (K55 .rax (by decide)).trans R54_rax
  have R55_rcx := (K55 .rcx (by decide)).trans R54_rcx
  refine alu ha H55 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 7)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s55 H55.cpu.live
    rw [R55_rcx,R55_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s56 H56 R56_rcx K56
  have R56_r10 := (K56 .r10 (by decide)).trans R55_r10
  have R56_rax := (K56 .rax (by decide)).trans R55_rax
  refine alu ha H56 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 8)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s56 H56.cpu.live
    rw [R56_rax,R56_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s57 H57 R57_rax K57
  have R57_r10 := (K57 .r10 (by decide)).trans R56_r10
  refine wr ha he ok H57 .rax .rdx 3664 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H57,← BitVec.ofNat_add];rfl
  · exact R57_rax
  intro s58 H58 K58
  have R58_r10 := (K58 .r10).trans R57_r10
  have R58_rax := (K58 .rax).trans R57_rax
  refine wr ha he ok H58 .r10 .rdx 3672 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H58,← BitVec.ofNat_add];rfl
  · exact R58_r10
  intro s59 H59 K59
  have R59_r10 := (K59 .r10).trans R58_r10
  have R59_rax := (K59 .rax).trans R58_rax
  refine readRoom ha he ok H59 (by decide) .rcx .pool 4 (by simp) rfl (by decide) _ _ ?_
  intro s60 H60 R60_rcx K60
  have R60_r10 := (K60 .r10 (by decide)).trans R59_r10
  have R60_rax := (K60 .rax (by decide)).trans R59_rax
  refine alu ha H60 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 96 6) rfl (by decide) .r11 (by simp)
    (addr 96) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change25 s60 H60.cpu.live
    exact t
  intro s61 H61 R61_r11 K61
  have R61_r10 := (K61 .r10 (by decide)).trans R60_r10
  have R61_rax := (K61 .rax (by decide)).trans R60_rax
  have R61_rcx := (K61 .rcx (by decide)).trans R60_rcx
  refine alu ha H61 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 8)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s61 H61.cpu.live
    rw [R61_rcx,R61_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s62 H62 R62_rcx K62
  have R62_r10 := (K62 .r10 (by decide)).trans R61_r10
  have R62_rax := (K62 .rax (by decide)).trans R61_rax
  refine alu ha H62 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 9)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s62 H62.cpu.live
    rw [R62_rax,R62_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s63 H63 R63_rax K63
  have R63_r10 := (K63 .r10 (by decide)).trans R62_r10
  refine wr ha he ok H63 .rax .rdx 4240 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H63,← BitVec.ofNat_add];rfl
  · exact R63_rax
  intro s64 H64 K64
  have R64_r10 := (K64 .r10).trans R63_r10
  have R64_rax := (K64 .rax).trans R63_rax
  refine wr ha he ok H64 .r10 .rdx 4248 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H64,← BitVec.ofNat_add];rfl
  · exact R64_r10
  intro s65 H65 K65
  have R65_r10 := (K65 .r10).trans R64_r10
  have R65_rax := (K65 .rax).trans R64_rax
  exact block65 ha he ok H65 R65_r10 R65_rax

private theorem block41 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s41 : Cpu} (H41 : Ready e m a 13 183 s41)
    (R41_r10 : s41.regs.get .r10 = 0)
    (R41_rax : s41.regs.get .rax = (addr (pos a 5)))
    : Runs e m a s41 ((bodyLog e a).drop 37) ((bodyAccess e a).drop 19) := by
  refine readRoom ha he ok H41 (by decide) .rcx .messages 4 (by simp) rfl (by decide) _ _ ?_
  intro s42 H42 R42_rcx K42
  have R42_r10 := (K42 .r10 (by decide)).trans R41_r10
  have R42_rax := (K42 .rax (by decide)).trans R41_rax
  refine alu ha H42 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 96 6) rfl (by decide) .r11 (by simp)
    (addr 96) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change25 s42 H42.cpu.live
    exact t
  intro s43 H43 R43_r11 K43
  have R43_r10 := (K43 .r10 (by decide)).trans R42_r10
  have R43_rax := (K43 .rax (by decide)).trans R42_rax
  have R43_rcx := (K43 .rcx (by decide)).trans R42_rcx
  refine alu ha H43 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 5)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s43 H43.cpu.live
    rw [R43_rcx,R43_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s44 H44 R44_rcx K44
  have R44_r10 := (K44 .r10 (by decide)).trans R43_r10
  have R44_rax := (K44 .rax (by decide)).trans R43_rax
  refine alu ha H44 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 6)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s44 H44.cpu.live
    rw [R44_rax,R44_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s45 H45 R45_rax K45
  have R45_r10 := (K45 .r10 (by decide)).trans R44_r10
  refine wr ha he ok H45 .rax .rdx 256 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H45,← BitVec.ofNat_add];rfl
  · exact R45_rax
  intro s46 H46 K46
  have R46_r10 := (K46 .r10).trans R45_r10
  have R46_rax := (K46 .rax).trans R45_rax
  refine wr ha he ok H46 .r10 .rdx 264 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H46,← BitVec.ofNat_add];rfl
  · exact R46_r10
  intro s47 H47 K47
  have R47_r10 := (K47 .r10).trans R46_r10
  have R47_rax := (K47 .rax).trans R46_rax
  refine readRoom ha he ok H47 (by decide) .rcx .blobs 4 (by simp) rfl (by decide) _ _ ?_
  intro s48 H48 R48_rcx K48
  have R48_r10 := (K48 .r10 (by decide)).trans R47_r10
  have R48_rax := (K48 .rax (by decide)).trans R47_rax
  refine alu ha H48 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 72 6) rfl (by decide) .r11 (by simp)
    (addr 72) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change48 s48 H48.cpu.live
    exact t
  intro s49 H49 R49_r11 K49
  have R49_r10 := (K49 .r10 (by decide)).trans R48_r10
  have R49_rax := (K49 .rax (by decide)).trans R48_rax
  have R49_rcx := (K49 .rcx (by decide)).trans R48_rcx
  refine alu ha H49 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 6)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s49 H49.cpu.live
    rw [R49_rcx,R49_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s50 H50 R50_rcx K50
  have R50_r10 := (K50 .r10 (by decide)).trans R49_r10
  have R50_rax := (K50 .rax (by decide)).trans R49_rax
  refine alu ha H50 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 7)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s50 H50.cpu.live
    rw [R50_rax,R50_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s51 H51 R51_rax K51
  have R51_r10 := (K51 .r10 (by decide)).trans R50_r10
  refine wr ha he ok H51 .rax .rdx 3592 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H51,← BitVec.ofNat_add];rfl
  · exact R51_rax
  intro s52 H52 K52
  have R52_r10 := (K52 .r10).trans R51_r10
  have R52_rax := (K52 .rax).trans R51_rax
  refine wr ha he ok H52 .r10 .rdx 3600 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H52,← BitVec.ofNat_add];rfl
  · exact R52_r10
  intro s53 H53 K53
  have R53_r10 := (K53 .r10).trans R52_r10
  have R53_rax := (K53 .rax).trans R52_rax
  exact block53 ha he ok H53 R53_r10 R53_rax

private theorem block28 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s28 : Cpu} (H28 : Ready e m a 7 116 s28)
    (R28_r10 : s28.regs.get .r10 = 0)
    (R28_r8 : s28.regs.get .r8 = (addr (NodeSize.streamStride a.r)))
    (R28_rax : s28.regs.get .rax = (addr (pos a 3)))
    : Runs e m a s28 ((bodyLog e a).drop 24) ((bodyAccess e a).drop 11) := by
  refine wr ha he ok H28 .rax .rdx 120 4 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H28,← BitVec.ofNat_add];rfl
  · exact R28_rax
  intro s29 H29 K29
  have R29_r10 := (K29 .r10).trans R28_r10
  have R29_r8 := (K29 .r8).trans R28_r8
  have R29_rax := (K29 .rax).trans R28_rax
  refine wr ha he ok H29 .r10 .rdx 128 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H29,← BitVec.ofNat_add];rfl
  · exact R29_r10
  intro s30 H30 K30
  have R30_r10 := (K30 .r10).trans R29_r10
  have R30_r8 := (K30 .r8).trans R29_r8
  have R30_rax := (K30 .rax).trans R29_rax
  refine readRoom ha he ok H30 (by decide) .rcx .peers 4 (by simp) rfl (by decide) _ _ ?_
  intro s31 H31 R31_rcx K31
  have R31_r10 := (K31 .r10 (by decide)).trans R30_r10
  have R31_r8 := (K31 .r8 (by decide)).trans R30_r8
  have R31_rax := (K31 .rax (by decide)).trans R30_rax
  refine alu ha H31 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 240 6) rfl (by decide) .r11 (by simp)
    (addr 240) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change31 s31 H31.cpu.live
    exact t
  intro s32 H32 R32_r11 K32
  have R32_r10 := (K32 .r10 (by decide)).trans R31_r10
  have R32_r8 := (K32 .r8 (by decide)).trans R31_r8
  have R32_rax := (K32 .rax (by decide)).trans R31_rax
  have R32_rcx := (K32 .rcx (by decide)).trans R31_rcx
  refine alu ha H32 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 3)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s32 H32.cpu.live
    rw [R32_rcx,R32_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s33 H33 R33_rcx K33
  have R33_r10 := (K33 .r10 (by decide)).trans R32_r10
  have R33_r8 := (K33 .r8 (by decide)).trans R32_r8
  have R33_rax := (K33 .rax (by decide)).trans R32_rax
  refine alu ha H33 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 4)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s33 H33.cpu.live
    rw [R33_rax,R33_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s34 H34 R34_rax K34
  have R34_r10 := (K34 .r10 (by decide)).trans R33_r10
  have R34_r8 := (K34 .r8 (by decide)).trans R33_r8
  refine wr ha he ok H34 .rax .rdx 136 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H34,← BitVec.ofNat_add];rfl
  · exact R34_rax
  intro s35 H35 K35
  have R35_r10 := (K35 .r10).trans R34_r10
  have R35_r8 := (K35 .r8).trans R34_r8
  have R35_rax := (K35 .rax).trans R34_rax
  refine wr ha he ok H35 .r10 .rdx 144 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H35,← BitVec.ofNat_add];rfl
  · exact R35_r10
  intro s36 H36 K36
  have R36_r10 := (K36 .r10).trans R35_r10
  have R36_r8 := (K36 .r8).trans R35_r8
  have R36_rax := (K36 .rax).trans R35_rax
  refine readRoom ha he ok H36 (by decide) .rcx .streams 4 (by simp) rfl (by decide) _ _ ?_
  intro s37 H37 R37_rcx K37
  have R37_r10 := (K37 .r10 (by decide)).trans R36_r10
  have R37_r8 := (K37 .r8 (by decide)).trans R36_r8
  have R37_rax := (K37 .rax (by decide)).trans R36_rax
  refine alu ha H37 (.inr ⟨ok,by unfold words;omega⟩) (product .r8) rfl (by decide) .rcx (by simp)
    (addr (width a 4)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change37 s37 H37.cpu.live
    rw [R37_rcx,R37_r8,← BitVec.ofNat_mul] at t
    exact t
  intro s38 H38 R38_rcx K38
  have R38_r10 := (K38 .r10 (by decide)).trans R37_r10
  have R38_rax := (K38 .rax (by decide)).trans R37_rax
  refine alu ha H38 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 5)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s38 H38.cpu.live
    rw [R38_rax,R38_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s39 H39 R39_rax K39
  have R39_r10 := (K39 .r10 (by decide)).trans R38_r10
  refine wr ha he ok H39 .rax .rdx 224 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H39,← BitVec.ofNat_add];rfl
  · exact R39_rax
  intro s40 H40 K40
  have R40_r10 := (K40 .r10).trans R39_r10
  have R40_rax := (K40 .rax).trans R39_rax
  refine wr ha he ok H40 .r10 .rdx 232 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H40,← BitVec.ofNat_add];rfl
  · exact R40_r10
  intro s41 H41 K41
  have R41_r10 := (K41 .r10).trans R40_r10
  have R41_rax := (K41 .rax).trans R40_rax
  exact block41 ha he ok H41 R41_r10 R41_rax

private theorem block16 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s16 : Cpu} (H16 : Ready e m a 3 66 s16)
    (R16_r10 : s16.regs.get .r10 = 0)
    (R16_r8 : s16.regs.get .r8 = (addr (NodeSize.streamStride a.r)))
    (R16_rax : s16.regs.get .rax = (addr (pos a 1)))
    : Runs e m a s16 ((bodyLog e a).drop 12) ((bodyAccess e a).drop 5) := by
  refine wr ha he ok H16 .rax .rdx 80 4 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H16,← BitVec.ofNat_add];rfl
  · exact R16_rax
  intro s17 H17 K17
  have R17_r10 := (K17 .r10).trans R16_r10
  have R17_r8 := (K17 .r8).trans R16_r8
  have R17_rax := (K17 .rax).trans R16_rax
  refine wr ha he ok H17 .r10 .rdx 88 4 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H17,← BitVec.ofNat_add];rfl
  · exact R17_r10
  intro s18 H18 K18
  have R18_r10 := (K18 .r10).trans R17_r10
  have R18_r8 := (K18 .r8).trans R17_r8
  have R18_rax := (K18 .rax).trans R17_rax
  refine readRoom ha he ok H18 (by decide) .rcx .checkpoints 4 (by simp) rfl (by decide) _ _ ?_
  intro s19 H19 R19_rcx K19
  have R19_r10 := (K19 .r10 (by decide)).trans R18_r10
  have R19_r8 := (K19 .r8 (by decide)).trans R18_r8
  have R19_rax := (K19 .rax (by decide)).trans R18_rax
  refine alu ha H19 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 48 6) rfl (by decide) .r11 (by simp)
    (addr 48) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change19 s19 H19.cpu.live
    exact t
  intro s20 H20 R20_r11 K20
  have R20_r10 := (K20 .r10 (by decide)).trans R19_r10
  have R20_r8 := (K20 .r8 (by decide)).trans R19_r8
  have R20_rax := (K20 .rax (by decide)).trans R19_rax
  have R20_rcx := (K20 .rcx (by decide)).trans R19_rcx
  refine alu ha H20 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 1)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s20 H20.cpu.live
    rw [R20_rcx,R20_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s21 H21 R21_rcx K21
  have R21_r10 := (K21 .r10 (by decide)).trans R20_r10
  have R21_r8 := (K21 .r8 (by decide)).trans R20_r8
  have R21_rax := (K21 .rax (by decide)).trans R20_rax
  refine alu ha H21 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 2)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s21 H21.cpu.live
    rw [R21_rax,R21_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s22 H22 R22_rax K22
  have R22_r10 := (K22 .r10 (by decide)).trans R21_r10
  have R22_r8 := (K22 .r8 (by decide)).trans R21_r8
  refine wr ha he ok H22 .rax .rdx 96 4 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H22,← BitVec.ofNat_add];rfl
  · exact R22_rax
  intro s23 H23 K23
  have R23_r10 := (K23 .r10).trans R22_r10
  have R23_r8 := (K23 .r8).trans R22_r8
  have R23_rax := (K23 .rax).trans R22_rax
  refine wr ha he ok H23 .r10 .rdx 104 4 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H23,← BitVec.ofNat_add];rfl
  · exact R23_r10
  intro s24 H24 K24
  have R24_r10 := (K24 .r10).trans R23_r10
  have R24_r8 := (K24 .r8).trans R23_r8
  have R24_rax := (K24 .rax).trans R23_rax
  refine readRoom ha he ok H24 (by decide) .rcx .powBlocks 4 (by simp) rfl (by decide) _ _ ?_
  intro s25 H25 R25_rcx K25
  have R25_r10 := (K25 .r10 (by decide)).trans R24_r10
  have R25_r8 := (K25 .r8 (by decide)).trans R24_r8
  have R25_rax := (K25 .rax (by decide)).trans R24_rax
  refine alu ha H25 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 96 6) rfl (by decide) .r11 (by simp)
    (addr 96) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change25 s25 H25.cpu.live
    exact t
  intro s26 H26 R26_r11 K26
  have R26_r10 := (K26 .r10 (by decide)).trans R25_r10
  have R26_r8 := (K26 .r8 (by decide)).trans R25_r8
  have R26_rax := (K26 .rax (by decide)).trans R25_rax
  have R26_rcx := (K26 .rcx (by decide)).trans R25_rcx
  refine alu ha H26 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 2)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s26 H26.cpu.live
    rw [R26_rcx,R26_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s27 H27 R27_rcx K27
  have R27_r10 := (K27 .r10 (by decide)).trans R26_r10
  have R27_r8 := (K27 .r8 (by decide)).trans R26_r8
  have R27_rax := (K27 .rax (by decide)).trans R26_rax
  refine alu ha H27 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 3)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s27 H27.cpu.live
    rw [R27_rax,R27_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s28 H28 R28_rax K28
  have R28_r10 := (K28 .r10 (by decide)).trans R27_r10
  have R28_r8 := (K28 .r8 (by decide)).trans R27_r8
  exact block28 ha he ok H28 R28_r10 R28_r8 R28_rax

private theorem block4 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s4 : Cpu} (H4 : Ready e m a 0 15 s4)
    : Runs e m a s4 ((bodyLog e a).drop 0) ((bodyAccess e a).drop 0) := by
  refine readRoom ha he ok H4 (by decide) .r8 .requestBytes 4 (by simp) rfl (by decide) _ _ ?_
  intro s5 H5 R5_r8 K5
  refine alu ha H5 (.inr ⟨ok,by unfold words;omega⟩) (binImm .add .r8 95) rfl (by decide) .r8 (by simp)
    ((addr (a.r .requestBytes).toNat) + addr 95) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change5 s5 H5.cpu.live
    rw [R5_r8] at t
    exact t
  intro s6 H6 R6_r8 K6
  refine alu ha H6 (.inr ⟨ok,by unfold words;omega⟩) (mask .r8) rfl (by decide) .r8 (by simp)
    (addr (NodeSize.streamStride a.r)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change6 s6 H6.cpu.live
    rw [R6_r8,streamWord a] at t
    exact t
  intro s7 H7 R7_r8 K7
  refine wr ha he ok H7 .r8 .rdx 168 7 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H7,← BitVec.ofNat_add];rfl
  · exact R7_r8
  intro s8 H8 K8
  have R8_r8 := (K8 .r8).trans R7_r8
  refine alu ha H8 (.inr ⟨ok,by unfold words;omega⟩) (literal .rax 6272 5) rfl (by decide) .rax (by simp)
    (addr (pos a 0)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change8 s8 H8.cpu.live
    exact t
  intro s9 H9 R9_rax K9
  have R9_r8 := (K9 .r8 (by decide)).trans R8_r8
  refine alu ha H9 (.inr ⟨ok,by unfold words;omega⟩) (clear .r10) rfl (by decide) .r10 (by simp)
    0 ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change9 s9 H9.cpu.live
    exact t
  intro s10 H10 R10_r10 K10
  have R10_r8 := (K10 .r8 (by decide)).trans R9_r8
  have R10_rax := (K10 .rax (by decide)).trans R9_rax
  refine wr ha he ok H10 .rax .rdx 64 4 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H10,← BitVec.ofNat_add];rfl
  · exact R10_rax
  intro s11 H11 K11
  have R11_r10 := (K11 .r10).trans R10_r10
  have R11_r8 := (K11 .r8).trans R10_r8
  have R11_rax := (K11 .rax).trans R10_rax
  refine wr ha he ok H11 .r10 .rdx 72 4 (by unfold words;omega) rfl (by decide) ?_ ?_ _ _ ?_
  · rw [node ha H11,← BitVec.ofNat_add];rfl
  · exact R11_r10
  intro s12 H12 K12
  have R12_r10 := (K12 .r10).trans R11_r10
  have R12_r8 := (K12 .r8).trans R11_r8
  have R12_rax := (K12 .rax).trans R11_rax
  refine readRoom ha he ok H12 (by decide) .rcx .blocks 3 (by simp) rfl (by decide) _ _ ?_
  intro s13 H13 R13_rcx K13
  have R13_r10 := (K13 .r10 (by decide)).trans R12_r10
  have R13_r8 := (K13 .r8 (by decide)).trans R12_r8
  have R13_rax := (K13 .rax (by decide)).trans R12_rax
  refine alu ha H13 (.inr ⟨ok,by unfold words;omega⟩) (literal .r11 248 6) rfl (by decide) .r11 (by simp)
    (addr 248) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change13 s13 H13.cpu.live
    exact t
  intro s14 H14 R14_r11 K14
  have R14_r10 := (K14 .r10 (by decide)).trans R13_r10
  have R14_r8 := (K14 .r8 (by decide)).trans R13_r8
  have R14_rax := (K14 .rax (by decide)).trans R13_rax
  have R14_rcx := (K14 .rcx (by decide)).trans R13_rcx
  refine alu ha H14 (.inr ⟨ok,by unfold words;omega⟩) (product .r11) rfl (by decide) .rcx (by simp)
    (addr (width a 0)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change14 s14 H14.cpu.live
    rw [R14_rcx,R14_r11,← BitVec.ofNat_mul] at t
    exact t
  intro s15 H15 R15_rcx K15
  have R15_r10 := (K15 .r10 (by decide)).trans R14_r10
  have R15_r8 := (K15 .r8 (by decide)).trans R14_r8
  have R15_rax := (K15 .rax (by decide)).trans R14_rax
  refine alu ha H15 (.inr ⟨ok,by unfold words;omega⟩) (binReg .add .rax .rcx) rfl (by decide) .rax (by simp)
    (addr (pos a 1)) ?_ rfl rfl rfl rfl _ _ ?_
  · have t := change15 s15 H15.cpu.live
    rw [R15_rax,R15_rcx,← BitVec.ofNat_add] at t
    exact t
  intro s16 H16 R16_rax K16
  have R16_r10 := (K16 .r10 (by decide)).trans R15_r10
  have R16_r8 := (K16 .r8 (by decide)).trans R15_r8
  exact block16 ha he ok H16 R16_r10 R16_r8 R16_rax

private theorem untouched (h : Ready e m a 0 i s) : ∀ q, s.mem.read q = m q :=
  fun q => h.filled.frame q (by rintro ⟨j,hj,_⟩;omega)

set_option maxHeartbeats 170000 in
private theorem failReturn (ha : admitted e m a) (h : Ready e m a 0 715 s)
    (small : a.extent < need a) : Runs e m a s (badLog e) [retRead e] := by
  refine alu ha h (.inl rfl) (literal .rax 1 5) rfl (by decide) .rax (by simp) 1
    (change153 s h.cpu.live) rfl rfl rfl rfl _ _ ?_
  intro b hb v _
  exact done ha 720 rfl (by decide) b hb.cpu 1 v (failure small (untouched hb))

private theorem start (ha : admitted e m a) (he : Entry m a) (tr : Log) (acc : List DataAccess)
    (nextBranch : ∀ s3, Ready e m a 0 9 s3 → Cc.b.eval s3.flags = decide (a.extent < need a) →
      Runs e m a s3 ((e.base + addr 9,below)::tr) acc) :
    Runs e m a e.cpu (prefixLog e ++ tr) (⟨false,addr a.required,8⟩::⟨false,addr a.node,8⟩::acc) := by
  let s0 := e.cpu
  have H0 : Ready e m a 0 0 s0 :=
    ⟨⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,
      ha.2.direction,rfl⟩,initial a ha.2.memory⟩
  simp only [prefixLog,List.cons_append,List.nil_append]
  refine rd ha H0 (.inl rfl) .r8 .rsi 0 3 a.required (need a) (by simp) rfl (by decide)
    ?_ he.requiredFit ?_ _ _ ?_
  · rw [show s0.regs.get .rsi = addr a.required from ha.2.argValues 1 (by simp [argsList])]
    exact BitVec.add_zero _
  · rw [funext (untouched H0),he.requiredEq]
  intro s1 H1 R1 _
  have fit : Fits a.node 8 := by have := he.nodeFit;have := he.header;unfold Fits at *;omega
  refine rd ha H1 (.inl rfl) .rax .rdx 0 3 a.node a.extent (by simp) rfl (by decide) ?_
    fit ?_ _ _ ?_
  · rw [node ha H1];exact BitVec.add_zero _
  · rw [funext (untouched H1),he.sizeEq]
  intro s2 H2 R2 K2
  let s3 := next {s2 with flags := Flags.sub .q (s2.regs.get .rax) (s2.regs.get .r8) s2.flags} 3
  have H3 : Ready e m a 0 9 s3 :=
    ⟨H2.cpu.same (t := s3) (len := 3) H2.cpu.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl,H2.filled⟩
  have flag : Cc.b.eval s3.flags = decide (a.extent < need a) := by
    have hcap : a.extent < 2^64 := he.sizeEq ▸ SeenSize.u64At_lt m a.node
    change Cc.b.eval (Flags.sub .q (s2.regs.get .rax) (s2.regs.get .r8) s2.flags) = _
    rw [carryFlag,R2,K2 .r8 (by decide),R1,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show need a < 2^64 from he.valid.2),Nat.mod_eq_of_lt hcap]
  refine prepend ha H2.cpu (loaded ha (H2.frame (.inl rfl))) (op := binReg .cmp .rax .r8)
    rfl (by decide) (t := s3) (cmpReg .rax .r8 s2 H2.cpu.live).symm rfl rfl rfl (items := []) rfl ?_
  exact nextBranch s3 H3 flag

set_option maxHeartbeats 400000 in
theorem execution (ha : machine.admissible e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e a) (accesses e a) := by
  change admitted e m a at ha
  unfold trace accesses
  by_cases small : a.extent < need a
  · rw [ite_eq_left small,ite_eq_left small]
    refine start ha he (badLog e) [retRead e] ?_
    intro s3 H3 flag
    refine branch ha H3 (.inl rfl) .b 6 700 715 715 rfl (by decide) rfl (by decide)
      (by rw [flag,decide_eq_true small];rfl) _ _ ?_
    exact fun _ h _ => failReturn ha h small
  · rw [ite_eq_right small,ite_eq_right small]
    refine start ha he (bodyLog e a) (bodyAccess e a) ?_
    intro s3 H3 flag
    refine branch ha H3 (.inl rfl) .b 6 700 715 15 rfl (by decide) rfl (by decide)
      (by rw [flag,decide_eq_false small];rfl) _ _ ?_
    exact fun _ h _ => block4 ha he (Nat.le_of_not_lt small) h

set_option maxHeartbeats 350000
private def limit : Touch → Nat
  | .room _ => 0
  | .write n => n+1

private theorem fixedBound : ∀ v ∈ fixedLayout, limit v ≤ 45 := by decide +kernel

private theorem responseBound (j n : Nat) (v : Touch) (hv : v ∈ responseLayout j n) :
    limit v ≤ 45 + (j+n)*4 := by
  induction n generalizing j with
  | zero => exact (List.not_mem_nil hv).elim
  | succ n ih =>
    rw [responseLayout,List.mem_append] at hv
    rcases hv with hv|hv
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl <;> simp only [limit] <;> omega
    have := ih (j+1) hv
    omega

private theorem checked (a : Args) (v : Touch) (hv : v ∈ layout a) : limit v ≤ words a := by
  rcases List.mem_append.mp hv with h|h
  · exact Nat.le_trans (fixedBound v h) (Nat.le_add_right ..)
  have := responseBound 0 (responses a) v h
  unfold words;omega

attribute [local irreducible] cell trace

private theorem accessInside {p n off len : Nat} {w : Bool} {q : Val}
    (fit : Fits p n) (limit : off+len ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) len).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' : j < len := List.mem_range.mp hj
  have hjn : off+j < n := by omega
  simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add fit hjn

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then (spec).writable m a q else (spec).readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  have hstack (hx : x = retRead e) : False := by
    subst x
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hr := codeRetAddr e him j (List.mem_range.mp hj)
    simp [retRead,hr] at outside
  rw [accesses,List.mem_cons,List.mem_cons] at hraw
  rcases hraw with rfl|rfl|hraw
  · rw [← hwrite]
    exact Or.inr (Or.inl (accessInside (w := false) he.requiredFit (by decide : 0+8 ≤ 8) hp))
  · rw [← hwrite]
    have fit : Fits a.node 8 := by have := he.header;have := he.nodeFit;unfold Fits at *;omega
    exact Or.inr (Or.inr (accessInside (w := false) fit (by decide : 0+8 ≤ 8) hp))
  split at hraw
  next => exact (hstack (List.mem_singleton.mp hraw)).elim
  next ok =>
    rcases List.mem_append.mp hraw with hx|hx
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      rw [← hwrite]
      have valid := checked a v hv
      cases v with
      | room k =>
        exact Or.inl (accessInside (w := false) he.roomFit (NodeSize.fieldFits k) hp)
      | write n =>
        have hn : n < words a := valid
        have large := Nat.le_of_not_lt ok
        exact cellInside large hn (accessInside (w := true) (cellFit he large hn) (by decide : 0+8 ≤ 8) hp)
    exact (hstack (List.mem_singleton.mp hx)).elim

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem equal : (spec).Equal .x86_64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, habi, ⟨hres,hframe⟩, hacc, hc, hsp⟩ := execution ha he
  refine ⟨⟨f, project e f (trace e a), ⟨trace e a, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := hres
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => hframe q hq
            rollback := fun h q _ => by
              change (f.regs.get .rax).toNat ≠ 0 at h
              have hh := hres.2
              rw [ite_eq_right h] at hh
              exact congrFun hh q
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by intro h;unfold trace prefixLog at h;cases h)]
                        exact Nat.le_refl _
            steps := traceLength e m a }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

private theorem sameTrace {e f : Env} (a : Args) (hb : e.base = f.base) : trace e a = trace f a := by
  have eq (n : Nat) : rounds e n = rounds f n := by
    induction n with
    | zero => simp only [rounds,lastLog,hb]
    | succ n ih => simp only [rounds,roundLog,hb,ih]
  simp only [trace,prefixLog,bodyLog,badLog,fixedLog,hb,eq]

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, hacc₁, hc₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, hacc₂, hc₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ a = accesses e₂ a := by
    simp only [accesses,bodyAccess,retRead,hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  refine ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl, ?_⟩
  exact congrArg List.length (sameTrace a hpub.1)

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.NodeLayout.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  rw [sameTrace a hpub.1]

set_option maxHeartbeats 7000000 in

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20038, 0x28000, 0x30000, 6392, fun k => if k = .dbRoots then 1 else 0⟩
  let mem : Mem := (((mkCodeMem base imageBytes).writeSize .q (addr 0x20090) 1).writeSize .q
    (addr 0x28000) 6392).writeSize .q (addr 0x30000) 6392
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.room)).set .rsi (addr args.required)).set .rdx (addr args.node)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    case roomEq =>
      funext k
      apply UInt64.toNat_inj.1
      rw [NodeSize.decodeField]
      cases k <;> decide +kernel
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
  have hload : bytesLoaded (imageBytes) base mem := by
    have h := mkCodeMem_bytesLoaded base imageBytes (by rw [bodySize];decide) (by rw [bodySize];decide)
    refine ⟨h.1, fun k => ⟨(h.2 k).1, ?_⟩⟩
    have hi : k.val < 721 := k.isLt
    have low : (base + addr k.val).toNat < 0x20000 := by
      rw [BitVec.toNat_add,show base.toNat = 0x1000 from rfl,BitVec.toNat_ofNat]
      omega
    unfold mem
    rw [writeSize_q_unchanged _ _ _ (by unfold Fits;decide) (base + addr k.val) (by unfold Within;omega),
      writeSize_q_unchanged _ _ _ (by unfold Fits;decide) (base + addr k.val) (by unfold Within;omega),
      writeSize_q_unchanged _ _ _ (by unfold Fits;decide) (base + addr k.val) (by unfold Within;omega)]
    exact (h.2 k).2
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; unfold bodyLen; bv_omega
      · change ¬(Within 0x20038 152 p ∨ Within 0x28000 8 p ∨ Within 0x30000 8 p); unfold Within; omega
      · change ¬(Within 0x30000 6392 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 6392 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_node_layout
