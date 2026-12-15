import LanternReference.BlockScratch
import LanternModels.X86_64.lantern_block_scratchImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_block_scratch

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockScratch Lantern.Models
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
abbrev publish : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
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
  [(0, load .rdx 0 3, [0x48, 0x8b, 0x17]),
   (3, fixed .shl .rdx 3 4, [0x48, 0xc1, 0xe2, 0x03]),
   (7, copyReg .rax .rdx, [0x48, 0x89, 0xd0]),
   (10, fixed .shl .rax 2 4, [0x48, 0xc1, 0xe0, 0x02]),
   (14, binReg .add .rax .rdx, [0x48, 0x01, 0xd0]),
   (17, fixed .shl .rax 1 3, [0x48, 0xd1, 0xe0]),
   (20, load .rcx 8 4, [0x48, 0x8b, 0x4f, 0x08]),
   (24, binReg .add .rax .rcx, [0x48, 0x01, 0xc8]),
   (27, load .rcx 16 4, [0x48, 0x8b, 0x4f, 0x10]),
   (31, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (34, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (37, binReg .sub .rcx .rax, [0x48, 0x29, 0xc1]),
   (40, literal .r10 0 6, [0x41, 0xba, 0x00, 0x00, 0x00, 0x00]),
   (46, binImm .sub .r10 1, [0x49, 0x83, 0xea, 0x01]),
   (50, binReg .sub .r10 .rdx, [0x49, 0x29, 0xd2]),
   (53, copyReg .rdx .rax, [0x48, 0x89, 0xc2]),
   (56, binReg .or .rdx .r10, [0x4c, 0x09, 0xd2]),
   (59, binReg .and .rdx .rcx, [0x48, 0x21, 0xca]),
   (62, binReg .and .r10 .rax, [0x49, 0x21, 0xc2]),
   (65, binReg .or .rdx .r10, [0x4c, 0x09, 0xd2]),
   (68, fixed .shr .rdx 63 4, [0x48, 0xc1, 0xea, 0x3f]),
   (72, binImm .sub .rdx 1, [0x48, 0x83, 0xea, 0x01]),
   (76, binReg .and .rcx .rdx, [0x48, 0x21, 0xd1]),
   (79, binReg .add .rax .rcx, [0x48, 0x01, 0xc8]),
   (82, load .rdx 24 4, [0x48, 0x8b, 0x57, 0x18]),
   (86, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (89, binReg .sub .rcx .rax, [0x48, 0x29, 0xc1]),
   (92, literal .r10 0 6, [0x41, 0xba, 0x00, 0x00, 0x00, 0x00]),
   (98, binImm .sub .r10 1, [0x49, 0x83, 0xea, 0x01]),
   (102, binReg .sub .r10 .rdx, [0x49, 0x29, 0xd2]),
   (105, copyReg .rdx .rax, [0x48, 0x89, 0xc2]),
   (108, binReg .or .rdx .r10, [0x4c, 0x09, 0xd2]),
   (111, binReg .and .rdx .rcx, [0x48, 0x21, 0xca]),
   (114, binReg .and .r10 .rax, [0x49, 0x21, 0xc2]),
   (117, binReg .or .rdx .r10, [0x4c, 0x09, 0xd2]),
   (120, fixed .shr .rdx 63 4, [0x48, 0xc1, 0xea, 0x3f]),
   (124, binImm .sub .rdx 1, [0x48, 0x83, 0xea, 0x01]),
   (128, binReg .and .rcx .rdx, [0x48, 0x21, 0xd1]),
   (131, binReg .add .rax .rcx, [0x48, 0x01, 0xc8]),
   (134, load .rdx 32 4, [0x48, 0x8b, 0x57, 0x20]),
   (138, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (141, binReg .sub .rcx .rax, [0x48, 0x29, 0xc1]),
   (144, literal .r10 0 6, [0x41, 0xba, 0x00, 0x00, 0x00, 0x00]),
   (150, binImm .sub .r10 1, [0x49, 0x83, 0xea, 0x01]),
   (154, binReg .sub .r10 .rdx, [0x49, 0x29, 0xd2]),
   (157, copyReg .rdx .rax, [0x48, 0x89, 0xc2]),
   (160, binReg .or .rdx .r10, [0x4c, 0x09, 0xd2]),
   (163, binReg .and .rdx .rcx, [0x48, 0x21, 0xca]),
   (166, binReg .and .r10 .rax, [0x49, 0x21, 0xc2]),
   (169, binReg .or .rdx .r10, [0x4c, 0x09, 0xd2]),
   (172, fixed .shr .rdx 63 4, [0x48, 0xc1, 0xea, 0x3f]),
   (176, binImm .sub .rdx 1, [0x48, 0x83, 0xea, 0x01]),
   (180, binReg .and .rcx .rdx, [0x48, 0x21, 0xd1]),
   (183, binReg .add .rax .rcx, [0x48, 0x01, 0xc8]),
   (186, load .rdx 40 4, [0x48, 0x8b, 0x57, 0x28]),
   (190, load .rcx 48 4, [0x48, 0x8b, 0x4f, 0x30]),
   (194, binReg .add .rdx .rcx, [0x48, 0x01, 0xca]),
   (197, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (200, binReg .sub .rcx .rax, [0x48, 0x29, 0xc1]),
   (203, literal .r10 0 6, [0x41, 0xba, 0x00, 0x00, 0x00, 0x00]),
   (209, binImm .sub .r10 1, [0x49, 0x83, 0xea, 0x01]),
   (213, binReg .sub .r10 .rdx, [0x49, 0x29, 0xd2]),
   (216, copyReg .rdx .rax, [0x48, 0x89, 0xc2]),
   (219, binReg .or .rdx .r10, [0x4c, 0x09, 0xd2]),
   (222, binReg .and .rdx .rcx, [0x48, 0x21, 0xca]),
   (225, binReg .and .r10 .rax, [0x49, 0x21, 0xc2]),
   (228, binReg .or .rdx .r10, [0x4c, 0x09, 0xd2]),
   (231, fixed .shr .rdx 63 4, [0x48, 0xc1, 0xea, 0x3f]),
   (235, binImm .sub .rdx 1, [0x48, 0x83, 0xea, 0x01]),
   (239, binReg .and .rcx .rdx, [0x48, 0x21, 0xd1]),
   (242, binReg .add .rax .rcx, [0x48, 0x01, 0xc8]),
   (245, publish, [0x48, 0x89, 0x06]),
   (248, zero .rax, [0x31, 0xc0]),
   (250, retInst, [0xc3])]

def bytes : Preset → ByteArray
  | .mainnet => lantern_block_scratch.bytes0
  | .minimal => lantern_block_scratch.bytes0

theorem size (p : Preset) : (bytes p).size = 251 := by cases p <;> decide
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

def stepBound (_ : Memory) (_ : Args) : Nat := 74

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

end Lantern.Proofs.X86_64.lantern_block_scratch
