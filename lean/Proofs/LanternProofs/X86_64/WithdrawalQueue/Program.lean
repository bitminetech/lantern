import LanternReference.WithdrawalQueue
import LanternModels.X86_64.lantern_update_pending_partial_withdrawalsImage
import LanternModels.X86_64.lantern_update_builder_pending_withdrawalsImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.WithdrawalQueue

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.WithdrawalQueue Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



def imageBytes (p : Variant) := match p with
  | .mainPartial => lantern_update_pending_partial_withdrawals.bytes0
  | .mainPartialG => lantern_update_pending_partial_withdrawals.bytes1
  | .smallPartial => lantern_update_pending_partial_withdrawals.bytes2
  | .smallPartialG => lantern_update_pending_partial_withdrawals.bytes3
  | .mainBuilder => lantern_update_builder_pending_withdrawals.bytes0
  | .smallBuilder => lantern_update_builder_pending_withdrawals.bytes1

abbrev stepBound (_m : Memory) (a : Args) := 16 + 14 * remaining a
def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev bodyEnd (p : Variant) := if builder p then 85 else 69
abbrev readAt (dest base : GPR) (off n : Nat) : Instr :=
  ⟨.mov .q (.reg dest) (.mem {base := some base,disp := addr off}), n⟩
abbrev storeAt (base : GPR) (off : Nat) (value : Operand) (n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) value,n⟩
abbrev op0 := readAt .rax .rsi 0 3
def op3 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
def op6 (p : Variant) : Instr := ⟨.jcc .e (addr (bodyEnd p+20)),2⟩
abbrev op8 (p : Variant) := readAt .rcx .rdi (offset p+8) 7
def op15 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩
def op18 (p : Variant) : Instr := ⟨.jcc .ae (addr (bodyEnd p-3)),2⟩
def op20 : Instr := ⟨.bin .sub .q (.reg .rcx) (.reg .rax),3⟩
abbrev op23 (p : Variant) := storeAt .rdi (offset p+8) (.reg .rcx) 7
abbrev op30 (p : Variant) := readAt .r8 .rdi (offset p) 7
def op37 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi),3⟩
def op40 (p : Variant) : Instr := ⟨.imulr .q .rsi (.reg .rax) (some (addr (stride p))),4⟩
def op44 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .r8),3⟩
def increment (r : GPR) (p : Variant) : Instr := ⟨.bin .add .q (.reg r) (.imm (addr (stride p))),4⟩
def decrement : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1),4⟩
def back (p : Variant) : Instr := ⟨.jcc .ne (-(addr (bodyEnd p-33))),2⟩
abbrev clear (p : Variant) := storeAt .rdi (offset p+8) (.imm 0) 11

def length (p : Variant) := bodyEnd p + 31
theorem small (p : Variant) : length p ≤ 116 := by cases p <;> decide

def program (p : Variant) : List (Nat × Instr × List UInt8) := match p with
  | .mainPartial =>
    [(0, op0, [0x48, 0x8b, 0x6]),
     (3, op3, [0x48, 0x85, 0xc0]),
     (6, op6 .mainPartial, [0x74, 0x59]),
     (8, op8 .mainPartial, [0x48, 0x8b, 0x8f, 0xd0, 0xc2, 0x29, 0x0]),
     (15, op15, [0x48, 0x39, 0xc8]),
     (18, op18 .mainPartial, [0x73, 0x42]),
     (20, op20, [0x48, 0x29, 0xc1]),
     (23, op23 .mainPartial, [0x48, 0x89, 0x8f, 0xd0, 0xc2, 0x29, 0x0]),
     (30, op30 .mainPartial, [0x4c, 0x8b, 0x87, 0xc8, 0xc2, 0x29, 0x0]),
     (37, op37, [0x49, 0x1, 0xf8]),
     (40, op40 .mainPartial, [0x48, 0x6b, 0xf0, 0x18]),
     (44, op44, [0x4c, 0x1, 0xc6]),
     (47, readAt .rax .rsi 0 3, [0x48, 0x8b, 0x6]),
     (50, storeAt .r8 0 (.reg .rax) 3, [0x49, 0x89, 0x0]),
     (53, readAt .rax .rsi 8 4, [0x48, 0x8b, 0x46, 0x8]),
     (57, storeAt .r8 8 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x8]),
     (61, readAt .rax .rsi 16 4, [0x48, 0x8b, 0x46, 0x10]),
     (65, storeAt .r8 16 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x10]),
     (69, increment .rsi .mainPartial, [0x48, 0x83, 0xc6, 0x18]),
     (73, increment .r8 .mainPartial, [0x49, 0x83, 0xc0, 0x18]),
     (77, decrement, [0x48, 0x83, 0xe9, 0x1]),
     (81, back .mainPartial, [0x75, 0xdc]),
     (83, zeroStatus, [0x31, 0xc0]),
     (85, returnInstr, [0xc3]),
     (86, clear .mainPartial, [0x48, 0xc7, 0x87, 0xd0, 0xc2, 0x29, 0x0, 0x0, 0x0, 0x0, 0x0]),
     (97, zeroStatus, [0x31, 0xc0]),
     (99, returnInstr, [0xc3])]
  | .mainPartialG =>
    [(0, op0, [0x48, 0x8b, 0x6]),
     (3, op3, [0x48, 0x85, 0xc0]),
     (6, op6 .mainPartialG, [0x74, 0x59]),
     (8, op8 .mainPartialG, [0x48, 0x8b, 0x8f, 0xe0, 0xc2, 0x29, 0x0]),
     (15, op15, [0x48, 0x39, 0xc8]),
     (18, op18 .mainPartialG, [0x73, 0x42]),
     (20, op20, [0x48, 0x29, 0xc1]),
     (23, op23 .mainPartialG, [0x48, 0x89, 0x8f, 0xe0, 0xc2, 0x29, 0x0]),
     (30, op30 .mainPartialG, [0x4c, 0x8b, 0x87, 0xd8, 0xc2, 0x29, 0x0]),
     (37, op37, [0x49, 0x1, 0xf8]),
     (40, op40 .mainPartialG, [0x48, 0x6b, 0xf0, 0x18]),
     (44, op44, [0x4c, 0x1, 0xc6]),
     (47, readAt .rax .rsi 0 3, [0x48, 0x8b, 0x6]),
     (50, storeAt .r8 0 (.reg .rax) 3, [0x49, 0x89, 0x0]),
     (53, readAt .rax .rsi 8 4, [0x48, 0x8b, 0x46, 0x8]),
     (57, storeAt .r8 8 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x8]),
     (61, readAt .rax .rsi 16 4, [0x48, 0x8b, 0x46, 0x10]),
     (65, storeAt .r8 16 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x10]),
     (69, increment .rsi .mainPartialG, [0x48, 0x83, 0xc6, 0x18]),
     (73, increment .r8 .mainPartialG, [0x49, 0x83, 0xc0, 0x18]),
     (77, decrement, [0x48, 0x83, 0xe9, 0x1]),
     (81, back .mainPartialG, [0x75, 0xdc]),
     (83, zeroStatus, [0x31, 0xc0]),
     (85, returnInstr, [0xc3]),
     (86, clear .mainPartialG, [0x48, 0xc7, 0x87, 0xe0, 0xc2, 0x29, 0x0, 0x0, 0x0, 0x0, 0x0]),
     (97, zeroStatus, [0x31, 0xc0]),
     (99, returnInstr, [0xc3])]
  | .smallPartial =>
    [(0, op0, [0x48, 0x8b, 0x6]),
     (3, op3, [0x48, 0x85, 0xc0]),
     (6, op6 .smallPartial, [0x74, 0x59]),
     (8, op8 .smallPartial, [0x48, 0x8b, 0x8f, 0xd0, 0x28, 0x0, 0x0]),
     (15, op15, [0x48, 0x39, 0xc8]),
     (18, op18 .smallPartial, [0x73, 0x42]),
     (20, op20, [0x48, 0x29, 0xc1]),
     (23, op23 .smallPartial, [0x48, 0x89, 0x8f, 0xd0, 0x28, 0x0, 0x0]),
     (30, op30 .smallPartial, [0x4c, 0x8b, 0x87, 0xc8, 0x28, 0x0, 0x0]),
     (37, op37, [0x49, 0x1, 0xf8]),
     (40, op40 .smallPartial, [0x48, 0x6b, 0xf0, 0x18]),
     (44, op44, [0x4c, 0x1, 0xc6]),
     (47, readAt .rax .rsi 0 3, [0x48, 0x8b, 0x6]),
     (50, storeAt .r8 0 (.reg .rax) 3, [0x49, 0x89, 0x0]),
     (53, readAt .rax .rsi 8 4, [0x48, 0x8b, 0x46, 0x8]),
     (57, storeAt .r8 8 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x8]),
     (61, readAt .rax .rsi 16 4, [0x48, 0x8b, 0x46, 0x10]),
     (65, storeAt .r8 16 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x10]),
     (69, increment .rsi .smallPartial, [0x48, 0x83, 0xc6, 0x18]),
     (73, increment .r8 .smallPartial, [0x49, 0x83, 0xc0, 0x18]),
     (77, decrement, [0x48, 0x83, 0xe9, 0x1]),
     (81, back .smallPartial, [0x75, 0xdc]),
     (83, zeroStatus, [0x31, 0xc0]),
     (85, returnInstr, [0xc3]),
     (86, clear .smallPartial, [0x48, 0xc7, 0x87, 0xd0, 0x28, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
     (97, zeroStatus, [0x31, 0xc0]),
     (99, returnInstr, [0xc3])]
  | .smallPartialG =>
    [(0, op0, [0x48, 0x8b, 0x6]),
     (3, op3, [0x48, 0x85, 0xc0]),
     (6, op6 .smallPartialG, [0x74, 0x59]),
     (8, op8 .smallPartialG, [0x48, 0x8b, 0x8f, 0xe0, 0x28, 0x0, 0x0]),
     (15, op15, [0x48, 0x39, 0xc8]),
     (18, op18 .smallPartialG, [0x73, 0x42]),
     (20, op20, [0x48, 0x29, 0xc1]),
     (23, op23 .smallPartialG, [0x48, 0x89, 0x8f, 0xe0, 0x28, 0x0, 0x0]),
     (30, op30 .smallPartialG, [0x4c, 0x8b, 0x87, 0xd8, 0x28, 0x0, 0x0]),
     (37, op37, [0x49, 0x1, 0xf8]),
     (40, op40 .smallPartialG, [0x48, 0x6b, 0xf0, 0x18]),
     (44, op44, [0x4c, 0x1, 0xc6]),
     (47, readAt .rax .rsi 0 3, [0x48, 0x8b, 0x6]),
     (50, storeAt .r8 0 (.reg .rax) 3, [0x49, 0x89, 0x0]),
     (53, readAt .rax .rsi 8 4, [0x48, 0x8b, 0x46, 0x8]),
     (57, storeAt .r8 8 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x8]),
     (61, readAt .rax .rsi 16 4, [0x48, 0x8b, 0x46, 0x10]),
     (65, storeAt .r8 16 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x10]),
     (69, increment .rsi .smallPartialG, [0x48, 0x83, 0xc6, 0x18]),
     (73, increment .r8 .smallPartialG, [0x49, 0x83, 0xc0, 0x18]),
     (77, decrement, [0x48, 0x83, 0xe9, 0x1]),
     (81, back .smallPartialG, [0x75, 0xdc]),
     (83, zeroStatus, [0x31, 0xc0]),
     (85, returnInstr, [0xc3]),
     (86, clear .smallPartialG, [0x48, 0xc7, 0x87, 0xe0, 0x28, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
     (97, zeroStatus, [0x31, 0xc0]),
     (99, returnInstr, [0xc3])]
  | .mainBuilder =>
    [(0, op0, [0x48, 0x8b, 0x6]),
     (3, op3, [0x48, 0x85, 0xc0]),
     (6, op6 .mainBuilder, [0x74, 0x69]),
     (8, op8 .mainBuilder, [0x48, 0x8b, 0x8f, 0x18, 0xd7, 0x29, 0x0]),
     (15, op15, [0x48, 0x39, 0xc8]),
     (18, op18 .mainBuilder, [0x73, 0x52]),
     (20, op20, [0x48, 0x29, 0xc1]),
     (23, op23 .mainBuilder, [0x48, 0x89, 0x8f, 0x18, 0xd7, 0x29, 0x0]),
     (30, op30 .mainBuilder, [0x4c, 0x8b, 0x87, 0x10, 0xd7, 0x29, 0x0]),
     (37, op37, [0x49, 0x1, 0xf8]),
     (40, op40 .mainBuilder, [0x48, 0x6b, 0xf0, 0x28]),
     (44, op44, [0x4c, 0x1, 0xc6]),
     (47, readAt .rax .rsi 0 3, [0x48, 0x8b, 0x6]),
     (50, storeAt .r8 0 (.reg .rax) 3, [0x49, 0x89, 0x0]),
     (53, readAt .rax .rsi 8 4, [0x48, 0x8b, 0x46, 0x8]),
     (57, storeAt .r8 8 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x8]),
     (61, readAt .rax .rsi 16 4, [0x48, 0x8b, 0x46, 0x10]),
     (65, storeAt .r8 16 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x10]),
     (69, readAt .rax .rsi 24 4, [0x48, 0x8b, 0x46, 0x18]),
     (73, storeAt .r8 24 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x18]),
     (77, readAt .rax .rsi 32 4, [0x48, 0x8b, 0x46, 0x20]),
     (81, storeAt .r8 32 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x20]),
     (85, increment .rsi .mainBuilder, [0x48, 0x83, 0xc6, 0x28]),
     (89, increment .r8 .mainBuilder, [0x49, 0x83, 0xc0, 0x28]),
     (93, decrement, [0x48, 0x83, 0xe9, 0x1]),
     (97, back .mainBuilder, [0x75, 0xcc]),
     (99, zeroStatus, [0x31, 0xc0]),
     (101, returnInstr, [0xc3]),
     (102, clear .mainBuilder, [0x48, 0xc7, 0x87, 0x18, 0xd7, 0x29, 0x0, 0x0, 0x0, 0x0, 0x0]),
     (113, zeroStatus, [0x31, 0xc0]),
     (115, returnInstr, [0xc3])]
  | .smallBuilder =>
    [(0, op0, [0x48, 0x8b, 0x6]),
     (3, op3, [0x48, 0x85, 0xc0]),
     (6, op6 .smallBuilder, [0x74, 0x69]),
     (8, op8 .smallBuilder, [0x48, 0x8b, 0x8f, 0x20, 0x2d, 0x0, 0x0]),
     (15, op15, [0x48, 0x39, 0xc8]),
     (18, op18 .smallBuilder, [0x73, 0x52]),
     (20, op20, [0x48, 0x29, 0xc1]),
     (23, op23 .smallBuilder, [0x48, 0x89, 0x8f, 0x20, 0x2d, 0x0, 0x0]),
     (30, op30 .smallBuilder, [0x4c, 0x8b, 0x87, 0x18, 0x2d, 0x0, 0x0]),
     (37, op37, [0x49, 0x1, 0xf8]),
     (40, op40 .smallBuilder, [0x48, 0x6b, 0xf0, 0x28]),
     (44, op44, [0x4c, 0x1, 0xc6]),
     (47, readAt .rax .rsi 0 3, [0x48, 0x8b, 0x6]),
     (50, storeAt .r8 0 (.reg .rax) 3, [0x49, 0x89, 0x0]),
     (53, readAt .rax .rsi 8 4, [0x48, 0x8b, 0x46, 0x8]),
     (57, storeAt .r8 8 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x8]),
     (61, readAt .rax .rsi 16 4, [0x48, 0x8b, 0x46, 0x10]),
     (65, storeAt .r8 16 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x10]),
     (69, readAt .rax .rsi 24 4, [0x48, 0x8b, 0x46, 0x18]),
     (73, storeAt .r8 24 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x18]),
     (77, readAt .rax .rsi 32 4, [0x48, 0x8b, 0x46, 0x20]),
     (81, storeAt .r8 32 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x20]),
     (85, increment .rsi .smallBuilder, [0x48, 0x83, 0xc6, 0x28]),
     (89, increment .r8 .smallBuilder, [0x49, 0x83, 0xc0, 0x28]),
     (93, decrement, [0x48, 0x83, 0xe9, 0x1]),
     (97, back .smallBuilder, [0x75, 0xcc]),
     (99, zeroStatus, [0x31, 0xc0]),
     (101, returnInstr, [0xc3]),
     (102, clear .smallBuilder, [0x48, 0xc7, 0x87, 0x20, 0x2d, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
     (113, zeroStatus, [0x31, 0xc0]),
     (115, returnInstr, [0xc3])]

theorem encodingMatches (p : Variant) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Variant) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (p : Variant) : (imageBytes p).size = length p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Variant) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.version ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs => (regs g hg hc hd he8 h10 hs).trans (h.regs g hg hc hd he8 h10 hs),
    direction.trans h.direction, fp.trans h.fp⟩

theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    {p : Variant} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have z := bodySize p;have := small p;omega)

theorem codeRetAddr (e : Env) {p : Variant} (h : Image e p) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    Post m a (f.regs.get .rax).toNat f.mem.read ∧
    machine.returned e f ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes a.version) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


theorem writeWord {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes a.version) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes a.version) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.version).size := j.isLt; have := bodySize a.version;have := small a.version;omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.version) e.base s.mem)
    {op : Instr} (found : instrAt a.version i = some op)
    (fits : i + op.len ≤ length a.version) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,?_,?_,?_⟩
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


theorem done {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (i : Nat) (op : instrAt a.version i = some returnInstr) (bound : i+1 ≤ length a.version)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes a.version) e.base mem)
    (ok : Post m a (s.regs.get .rax).toNat mem.read) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2,ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have nr : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (gf g nr).trans ?_
    apply p.regs <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have post : Post m a (f.regs.get .rax).toNat f.mem.read := by
    rw [show f.regs.get .rax = _ from gf .rax (by decide),show f.mem = _ from mf.trans p.memory]
    exact ok
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ bytes) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

theorem i66Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

theorem i66Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i66Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem loadStep {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (readAt .rax .rsi i n) s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr (i)))).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


theorem storeStep {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (storeAt .r8 i (.reg .rax) n) s =
      (s.writeMem .q (s.regs.get .r8 + addr i) (s.regs.get .rax)).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


structure Ready (e : Env) (m : Memory) (a : Args) (z i pc left : Nat) (s : Cpu) : Prop where
  atPC : At e s pc s.mem
  bytes : bytesLoaded (imageBytes a.version) e.base s.mem
  base : s.regs.get .rsi = addr (src a+z)
  out : s.regs.get .r8 = addr (dst a+z)
  counter : s.regs.get .rcx = addr left
  copied : Copied m a s.mem.read (z+i)

theorem setReady (n : Nat) {e : Env} {s : Cpu} {pc : Nat} (h : At e s pc s.mem) (v : Val) :
    At e ((s.setReg .q .rax v).setRip (s.rip+addr n)) (pc+n) s.mem := by
  refine h.same (len := n) h.live rfl rfl ?_ rfl rfl
  intro g hrax _ _ _ _ _
  cases g <;> first | rfl | exact (hrax rfl).elim

theorem writtenRax (n : Nat) (s : Cpu) (v : Val) :
    ((s.setReg .q .rax v).setRip (s.rip+addr n)).regs.get .rax = v := rfl

theorem pair {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ok : a.processed < a.count) (ha : admitted e m a)
    {s : Cpu} {z i pc left : Nat} (h : Ready e m a z i pc left s) (n : Nat)
    (le : z+i+8 ≤ span a) (bound : pc+n+n ≤ length a.version)
    (op : instrAt a.version pc = some (readAt .rax .rsi i n))
    (op' : instrAt a.version (pc+n) = some (storeAt .r8 i (.reg .rax) n)) :
    ∃ b, Ready e m a z (i+8) (pc+n+n) left b ∧ ∀ l acc, Runs e m a b l acc →
      Runs e m a s ((e.base+addr pc,readAt .rax .rsi i n)::(e.base+addr (pc+n),storeAt .r8 i (.reg .rax) n)::l)
        (⟨false,addr (src a+(z+i)),8⟩::⟨true,addr (dst a+(z+i)),8⟩::acc) := by
  have H := h.atPC
  have hr := sizes he
  have hs := srcLayout he ok
  have spanFit := spanBound a
  have hf : Fits (src a+(z+i)) 8 := by unfold Fits;omega
  have ho : Fits (dst a+(z+i)) 8 := by unfold Fits;omega
  have loc : s.regs.get .rsi + addr (i) = addr (src a+(z+i)) := by
    rw [h.base,← BitVec.ofNat_add,Nat.add_assoc]
  have value : s.mem.readSize .q (s.regs.get .rsi + addr (i)) =
      addr (u64At m (src a+(z+i))) := by
    rw [loc,readSize_q_eq_ofNat_u64At s.mem s.mem.read _ (fun _ => rfl) hf]
    rw [equalWord ok h.copied le]
  obtain ⟨t,hl⟩ : ∃ t, t = step (readAt .rax .rsi i n) s := ⟨_,rfl⟩
  have eq : t = (s.setReg .q .rax (addr (u64At m (src a+(z+i))))).setRip (s.rip+addr n) := by
    rw [hl,loadStep _ _ H.live,value]
  have T : At e t (pc+n) s.mem := by rw [eq]; exact setReady n H _
  have vt : t.regs.get .rax = addr (u64At m (src a+(z+i))) := by
    rw [eq]; exact writtenRax n _ _
  have out : t.regs.get .r8 + addr i = addr (dst a+(z+i)) := by
    rw [eq]
    change s.regs.get .r8 + addr i = _
    rw [h.out,← BitVec.ofNat_add,Nat.add_assoc]
  obtain ⟨b,hb⟩ : ∃ b, b = step (storeAt .r8 i (.reg .rax) n) t := ⟨_,rfl⟩
  have B : At e b (pc+n+n) b.mem := by
    rw [hb,storeStep _ _ T.live]
    exact ⟨T.live,by rw [Cpu.setRip_rip,T.pc,BitVec.add_assoc];exact congrArg _ (BitVec.ofNat_add ..).symm,
      rfl,T.regs,T.direction,T.fp⟩
  have bm : b.mem = s.mem.writeSize .q (addr (dst a+(z+i))) (addr (u64At m (src a+(z+i)))) := by
    rw [hb,storeStep _ _ T.live,out,vt]
    exact congrArg (fun mem : Mem => mem.writeSize .q _ _) T.memory
  obtain ⟨img,w⟩ := writeWord ha h.bytes (dst a+(z+i)) (u64At m (src a+(z+i))) ho (GetCurrentEpoch.u64At_lt _ _) (allow le)
  refine ⟨b,⟨B,by rw [bm];exact img,by rw [hb,storeStep _ _ T.live,eq];exact h.base,
    by rw [hb,storeStep _ _ T.live,eq];exact h.out,by rw [hb,storeStep _ _ T.live,eq];exact h.counter,
    by rw [bm];exact extend he h.copied le w⟩,?_⟩
  intro l acc rest
  have a1 : accessOf (readAt .rax .rsi i n) s = [⟨false,addr (src a+(z+i)),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readAt,Ea.addr,Ea.offset,loc]
  have a2 : accessOf (storeAt .r8 i (.reg .rax) n) t = [⟨true,addr (dst a+(z+i)),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,storeAt,Ea.addr,Ea.offset,out]
  have last := prepend ha T (T.memory.symm ▸ h.bytes) op' bound hb rfl rfl rfl a2 rest
  exact prepend ha H h.bytes op (by change pc+n ≤ length a.version;omega) hl rfl rfl rfl a1 last



abbrev Enc (p : Variant) (pc : Nat) (op : Instr) :=
  instrAt p pc = some op ∧ pc+op.len ≤ length p

theorem enc0 (p : Variant) : Enc p 0 (op0) := by cases p <;> decide
theorem enc3 (p : Variant) : Enc p 3 (op3) := by cases p <;> decide
theorem enc6 (p : Variant) : Enc p 6 (op6 p) := by cases p <;> decide
theorem enc8 (p : Variant) : Enc p 8 (op8 p) := by cases p <;> decide
theorem enc15 (p : Variant) : Enc p 15 (op15) := by cases p <;> decide
theorem enc18 (p : Variant) : Enc p 18 (op18 p) := by cases p <;> decide
theorem enc20 (p : Variant) : Enc p 20 (op20) := by cases p <;> decide
theorem enc23 (p : Variant) : Enc p 23 (op23 p) := by cases p <;> decide
theorem enc30 (p : Variant) : Enc p 30 (op30 p) := by cases p <;> decide
theorem enc37 (p : Variant) : Enc p 37 (op37) := by cases p <;> decide
theorem enc40 (p : Variant) : Enc p 40 (op40 p) := by cases p <;> decide
theorem enc44 (p : Variant) : Enc p 44 (op44) := by cases p <;> decide
theorem tail0 (p : Variant) : Enc p (bodyEnd p+0) (increment .rsi p) := by cases p <;> decide
theorem tail4 (p : Variant) : Enc p (bodyEnd p+4) (increment .r8 p) := by cases p <;> decide
theorem tail8 (p : Variant) : Enc p (bodyEnd p+8) (decrement) := by cases p <;> decide
theorem tail12 (p : Variant) : Enc p (bodyEnd p+12) (back p) := by cases p <;> decide
theorem tail14 (p : Variant) : Enc p (bodyEnd p+14) (zeroStatus) := by cases p <;> decide
theorem tail16 (p : Variant) : Enc p (bodyEnd p+16) (returnInstr) := by cases p <;> decide
theorem tail17 (p : Variant) : Enc p (bodyEnd p+17) (clear p) := by cases p <;> decide
theorem tail28 (p : Variant) : Enc p (bodyEnd p+28) (zeroStatus) := by cases p <;> decide
theorem tail30 (p : Variant) : Enc p (bodyEnd p+30) (returnInstr) := by cases p <;> decide

theorem pair0 (p : Variant) :
    instrAt p 47 = some (readAt .rax .rsi 0 3) ∧
    instrAt p 50 = some (storeAt .r8 0 (.reg .rax) 3) ∧
    53 ≤ length p := by cases p <;> decide

theorem pair1 (p : Variant) :
    instrAt p 53 = some (readAt .rax .rsi 8 4) ∧
    instrAt p 57 = some (storeAt .r8 8 (.reg .rax) 4) ∧
    61 ≤ length p := by cases p <;> decide

theorem pair2 (p : Variant) :
    instrAt p 61 = some (readAt .rax .rsi 16 4) ∧
    instrAt p 65 = some (storeAt .r8 16 (.reg .rax) 4) ∧
    69 ≤ length p := by cases p <;> decide

theorem pair3 (p : Variant) (h : builder p = true) :
    instrAt p 69 = some (readAt .rax .rsi 24 4) ∧
    instrAt p 73 = some (storeAt .r8 24 (.reg .rax) 4) ∧
    77 ≤ length p := by cases p <;> revert h <;> decide

theorem pair4 (p : Variant) (h : builder p = true) :
    instrAt p 77 = some (readAt .rax .rsi 32 4) ∧
    instrAt p 81 = some (storeAt .r8 32 (.reg .rax) 4) ∧
    85 ≤ length p := by cases p <;> revert h <;> decide

end Lantern.X86_64.WithdrawalQueue
