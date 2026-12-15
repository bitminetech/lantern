import LanternReference.NodeProtocol
import LanternModels.X86_64.lantern_node_protocolImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_node_protocol

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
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
  [(0, load .rax 0 3, [0x48, 0x8b, 0x07]),
   (3, literal .r10 21 6, [0x41, 0xba, 0x15, 0x00, 0x00, 0x00]),
   (9, binReg .sub .r10 .rax, [0x49, 0x29, 0xc2]),
   (12, binReg .or .r10 .rax, [0x49, 0x09, 0xc2]),
   (15, fixed .shr .r10 63 4, [0x49, 0xc1, 0xea, 0x3f]),
   (19, literal .rcx 1 5, [0xb9, 0x01, 0x00, 0x00, 0x00]),
   (24, binReg .sub .r10 .rcx, [0x49, 0x29, 0xca]),
   (27, binReg .and .rax .r10, [0x4c, 0x21, 0xd0]),
   (30, copyReg .rdx .rax, [0x48, 0x89, 0xc2]),
   (33, binImm .add .rdx 1, [0x48, 0x83, 0xc2, 0x01]),
   (37, literal .rcx 0 5, [0xb9, 0x00, 0x00, 0x00, 0x00]),
   (42, binReg .sub .rcx .rax, [0x48, 0x29, 0xc1]),
   (45, fixed .shr .rcx 63 4, [0x48, 0xc1, 0xe9, 0x3f]),
   (49, binReg .sub .rdx .rcx, [0x48, 0x29, 0xca]),
   (52, literal .rcx 3 5, [0xb9, 0x03, 0x00, 0x00, 0x00]),
   (57, binReg .sub .rcx .rax, [0x48, 0x29, 0xc1]),
   (60, fixed .shr .rcx 63 4, [0x48, 0xc1, 0xe9, 0x3f]),
   (64, binReg .sub .rdx .rcx, [0x48, 0x29, 0xca]),
   (67, literal .rcx 5 5, [0xb9, 0x05, 0x00, 0x00, 0x00]),
   (72, binReg .sub .rcx .rax, [0x48, 0x29, 0xc1]),
   (75, fixed .shr .rcx 63 4, [0x48, 0xc1, 0xe9, 0x3f]),
   (79, binReg .sub .rdx .rcx, [0x48, 0x29, 0xca]),
   (82, literal .rcx 8 5, [0xb9, 0x08, 0x00, 0x00, 0x00]),
   (87, binReg .sub .rcx .rax, [0x48, 0x29, 0xc1]),
   (90, fixed .shr .rcx 63 4, [0x48, 0xc1, 0xe9, 0x3f]),
   (94, binReg .sub .rdx .rcx, [0x48, 0x29, 0xca]),
   (97, literal .rcx 9 5, [0xb9, 0x09, 0x00, 0x00, 0x00]),
   (102, binReg .sub .rcx .rax, [0x48, 0x29, 0xc1]),
   (105, fixed .shr .rcx 63 4, [0x48, 0xc1, 0xe9, 0x3f]),
   (109, binReg .sub .rdx .rcx, [0x48, 0x29, 0xca]),
   (112, binReg .and .rdx .r10, [0x4c, 0x21, 0xd2]),
   (115, copyReg .rcx .rax, [0x48, 0x89, 0xc1]),
   (118, fixed .shl .rcx 1 3, [0x48, 0xd1, 0xe1]),
   (121, literal .r8 577 6, [0x41, 0xb8, 0x41, 0x02, 0x00, 0x00]),
   (127, fixed .shl .r8 12 4, [0x49, 0xc1, 0xe0, 0x0c]),
   (131, binImm .add .r8 127, [0x49, 0x83, 0xc0, 0x7f]),
   (135, binImm .add .r8 127, [0x49, 0x83, 0xc0, 0x7f]),
   (139, binImm .add .r8 6, [0x49, 0x83, 0xc0, 0x06]),
   (143, dynamicR, [0x49, 0xd3, 0xe8]),
   (146, literal .rcx 3 5, [0xb9, 0x03, 0x00, 0x00, 0x00]),
   (151, binReg .and .r8 .rcx, [0x49, 0x21, 0xc8]),
   (154, binImm .add .r8 1, [0x49, 0x83, 0xc0, 0x01]),
   (158, binReg .and .r8 .r10, [0x4d, 0x21, 0xd0]),
   (161, copyReg .r9 .r8, [0x4d, 0x89, 0xc1]),
   (164, publish, [0x48, 0x89, 0x16]),
   (167, storeWord .r9 8, [0x4c, 0x89, 0x4e, 0x08]),
   (171, zero .rax, [0x31, 0xc0]),
   (173, retInst, [0xc3])]

def bytes : Preset → ByteArray
  | .mainnet => lantern_node_protocol.bytes0
  | .minimal => lantern_node_protocol.bytes0

theorem size (p : Preset) : (bytes p).size = 174 := by cases p <;> decide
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

def stepBound (_ : Memory) (_ : Args) : Nat := 48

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

end Lantern.Proofs.X86_64.lantern_node_protocol
