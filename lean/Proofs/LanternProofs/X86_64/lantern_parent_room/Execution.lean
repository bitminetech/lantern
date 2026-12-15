import LanternReference.ParentRoom
import LanternModels.X86_64.lantern_parent_roomImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_parent_room

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ParentRoom Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

abbrev fromView (off : Word) : Operand := .mem {base := some .rdi, disp := off}
abbrev zero (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g), 2⟩
abbrev load (g : GPR) (off : Word) (len : Nat) : Instr := ⟨.mov .q (.reg g) (fromView off), len⟩
abbrev binReg (b : BinKind) (d s : GPR) : Instr := ⟨.bin b .q (.reg d) (.reg s), 3⟩
abbrev binImm (b : BinKind) (d : GPR) (x : Word) : Instr := ⟨.bin b .q (.reg d) (.imm x), 4⟩
abbrev branch (c : Cc) (delta : Word) : Instr := ⟨.jcc c delta, 2⟩
abbrev movCount : Instr := ⟨.mov .d (.reg .rcx) (.imm 64), 5⟩
abbrev moveBit : Instr := ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩
abbrev takeBit : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 63), 4⟩
abbrev publish : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rdx), 3⟩
abbrev retInst : Instr := ⟨.ret, 1⟩
abbrev subtractGenesis : Instr := ⟨.bin .sub .q (.reg .rax) (fromView 8), 4⟩
abbrev testDuration : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩

abbrev clear (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g),3⟩
abbrev literal (g : GPR) (v : Word) (k : Nat) : Instr := ⟨.mov .d (.reg g) (.imm v),k⟩
abbrev fixed (op : ShiftKind) (g : GPR) (v : BitVec 8) (k : Nat) : Instr := ⟨.shift op .q (.reg g) (.imm8 v),k⟩
abbrev dynamicR : Instr := ⟨.shift .shr .q (.reg .r8) .cl,3⟩
abbrev dynamic : Instr := ⟨.shift .shl .q (.reg .r8) .cl,3⟩
abbrev copyReg (d s : GPR) : Instr := ⟨.mov .q (.reg d) (.reg s),3⟩
abbrev storeWord (r : GPR) (d : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsi, disp := addr d}) (.reg r),4⟩

def program (_ : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, literal .rax 0 5, [0xb8, 0x00, 0x00, 0x00, 0x00]),
   (5, load .rcx 0 3, [0x48, 0x8b, 0x0f]),
   (8, load .rdx 16 4, [0x48, 0x8b, 0x57, 0x10]),
   (12, binReg .sub .rdx .rcx, [0x48, 0x29, 0xca]),
   (15, fixed .shr .rdx 3 4, [0x48, 0xc1, 0xea, 0x03]),
   (19, load .r8 8 4, [0x4c, 0x8b, 0x47, 0x08]),
   (23, load .rcx 88 4, [0x48, 0x8b, 0x4f, 0x58]),
   (27, binReg .add .r8 .rcx, [0x49, 0x01, 0xc8]),
   (30, load .rcx 104 4, [0x48, 0x8b, 0x4f, 0x68]),
   (34, binReg .add .r8 .rcx, [0x49, 0x01, 0xc8]),
   (37, copyReg .rcx .r8, [0x4c, 0x89, 0xc1]),
   (40, fixed .shl .r8 1 3, [0x49, 0xd1, 0xe0]),
   (43, binReg .add .r8 .rcx, [0x49, 0x01, 0xc8]),
   (46, fixed .shl .r8 3 4, [0x49, 0xc1, 0xe0, 0x03]),
   (50, binReg .sub .rdx .r8, [0x4c, 0x29, 0xc2]),
   (53, binReg .or .rax .rdx, [0x48, 0x09, 0xd0]),
   (56, load .rcx 16 4, [0x48, 0x8b, 0x4f, 0x10]),
   (60, load .rdx 32 4, [0x48, 0x8b, 0x57, 0x20]),
   (64, binReg .sub .rdx .rcx, [0x48, 0x29, 0xca]),
   (67, fixed .shr .rdx 3 4, [0x48, 0xc1, 0xea, 0x03]),
   (71, load .r8 24 4, [0x4c, 0x8b, 0x47, 0x18]),
   (75, load .rcx 96 4, [0x48, 0x8b, 0x4f, 0x60]),
   (79, binReg .add .r8 .rcx, [0x49, 0x01, 0xc8]),
   (82, copyReg .rcx .r8, [0x4c, 0x89, 0xc1]),
   (85, fixed .shl .r8 1 3, [0x49, 0xd1, 0xe0]),
   (88, binReg .add .r8 .rcx, [0x49, 0x01, 0xc8]),
   (91, binReg .sub .rdx .r8, [0x4c, 0x29, 0xc2]),
   (94, binReg .or .rax .rdx, [0x48, 0x09, 0xd0]),
   (97, load .rcx 32 4, [0x48, 0x8b, 0x4f, 0x20]),
   (101, load .rdx 48 4, [0x48, 0x8b, 0x57, 0x30]),
   (105, binReg .sub .rdx .rcx, [0x48, 0x29, 0xca]),
   (108, fixed .shr .rdx 3 4, [0x48, 0xc1, 0xea, 0x03]),
   (112, load .r8 40 4, [0x4c, 0x8b, 0x47, 0x28]),
   (116, load .rcx 104 4, [0x48, 0x8b, 0x4f, 0x68]),
   (120, binReg .add .r8 .rcx, [0x49, 0x01, 0xc8]),
   (123, fixed .shl .r8 1 3, [0x49, 0xd1, 0xe0]),
   (126, binReg .sub .rdx .r8, [0x4c, 0x29, 0xc2]),
   (129, binReg .or .rax .rdx, [0x48, 0x09, 0xd0]),
   (132, load .rcx 48 4, [0x48, 0x8b, 0x4f, 0x30]),
   (136, load .rdx 64 4, [0x48, 0x8b, 0x57, 0x40]),
   (140, binReg .sub .rdx .rcx, [0x48, 0x29, 0xca]),
   (143, fixed .shr .rdx 3 4, [0x48, 0xc1, 0xea, 0x03]),
   (147, load .r8 56 4, [0x4c, 0x8b, 0x47, 0x38]),
   (151, load .rcx 112 4, [0x48, 0x8b, 0x4f, 0x70]),
   (155, binReg .add .r8 .rcx, [0x49, 0x01, 0xc8]),
   (158, copyReg .rcx .r8, [0x4c, 0x89, 0xc1]),
   (161, fixed .shl .r8 1 3, [0x49, 0xd1, 0xe0]),
   (164, binReg .add .r8 .rcx, [0x49, 0x01, 0xc8]),
   (167, fixed .shl .r8 2 4, [0x49, 0xc1, 0xe0, 0x02]),
   (171, binReg .sub .rdx .r8, [0x4c, 0x29, 0xc2]),
   (174, binReg .or .rax .rdx, [0x48, 0x09, 0xd0]),
   (177, load .rcx 64 4, [0x48, 0x8b, 0x4f, 0x40]),
   (181, load .rdx 80 4, [0x48, 0x8b, 0x57, 0x50]),
   (185, binReg .sub .rdx .rcx, [0x48, 0x29, 0xca]),
   (188, fixed .shr .rdx 3 4, [0x48, 0xc1, 0xea, 0x03]),
   (192, load .r8 72 4, [0x4c, 0x8b, 0x47, 0x48]),
   (196, binImm .add .r8 1, [0x49, 0x83, 0xc0, 0x01]),
   (200, copyReg .rcx .r8, [0x4c, 0x89, 0xc1]),
   (203, fixed .shl .r8 2 4, [0x49, 0xc1, 0xe0, 0x02]),
   (207, binReg .add .r8 .rcx, [0x49, 0x01, 0xc8]),
   (210, binReg .sub .rdx .r8, [0x4c, 0x29, 0xc2]),
   (213, binReg .or .rax .rdx, [0x48, 0x09, 0xd0]),
   (216, fixed .shr .rax 63 4, [0x48, 0xc1, 0xe8, 0x3f]),
   (220, retInst, [0xc3])]

def bytes : Preset → ByteArray
  | .mainnet => lantern_parent_room.bytes0
  | .minimal => lantern_parent_room.bytes0

theorem size (p : Preset) : (bytes p).size = 221 := by cases p <;> decide
theorem encodingMatches (p : Preset) :
    (program p).flatMap (fun row => row.2.2) = (bytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  (((program p).find? fun row => row.1 == off).map fun row => row.2.1)

structure Match (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  text : e.textSize = (bytes p).size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded (bytes p) e.base
  fetch : e.fetch = fetchAt (bytes p) (instrAt p) e.base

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

def stepBound (_ : Memory) (_ : Args) : Nat := 64

abbrev get (s : Cpu) (g : GPR) : Word := s.regs.get g
abbrev put (s : Cpu) (r : GPR) (v : Word) : Cpu := {s with regs := s.regs.set r v}
abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}

def xorZero (s : Cpu) (r : GPR) : Cpu :=
  next {put s r 0 with
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 2

theorem zeroStep (s : Cpu) (g : GPR) (h : Live s) : step (zero g) s = xorZero s g := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, xorZero, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

def xorClear (s : Cpu) (r : GPR) : Cpu :=
  next {put s r 0 with
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3

theorem clearStep (s : Cpu) (g : GPR) (h : Live s) : step (clear g) s = xorClear s g := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, xorClear, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

theorem loadStep (s : Cpu) (d : GPR) (off : Word) (k : Nat) (h : Live s) :
    step (load d off k) s = next (put s d (s.mem.readSize .q (get s .rdi + off))) k := by
  rw [step_mov_reg_mem .q d _ h rfl]
  simp [fromView, Ea.addr, Ea.offset, Value.writeView]

def subResult (s : Cpu) (d : GPR) (x : Word) (k : Nat) : Cpu :=
  next {put s d (get s d - x) with flags := Flags.sub .q (get s d) x s.flags} k

def addResult (s : Cpu) (d : GPR) (x : Word) (k : Nat) : Cpu :=
  next {put s d (get s d + x) with flags := Flags.add .q (get s d) x s.flags} k

theorem subStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (binReg .sub d r) s = subResult s d (get s r) 3 := by
  rw [step_sub_reg_reg _ _ _ h, getReg_q, getReg_q]
  simp [subResult, Flags.subResult, Value.writeView]

theorem addStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (binReg .add d r) s = addResult s d (get s r) 3 := by
  rw [step_add_reg_reg _ _ _ h, getReg_q, getReg_q]
  simp [addResult, Flags.addResult, Value.writeView]

theorem returnStep (s : Cpu) (h : Live s) (ret : Word)
    (hr : s.mem.readSize .q (get s .rsp) = ret) (hc : canonical ret = true) :
    step retInst s = {put s .rsp (get s .rsp + 8) with rip := ret} := by
  rw [step_ret_taken h (by simpa [Cpu.readMem, hr] using hc)]
  simp [Cpu.readMem, hr, Cpu.setReg, Value.writeView]

end Lantern.Proofs.X86_64.lantern_parent_room
