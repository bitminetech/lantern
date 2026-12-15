import LanternProofs.E1HexStores
import LanternModels.X86_64.lantern_e1_hexImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_e1_hex

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.E1Hex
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
abbrev retInst : Instr := ⟨.ret, 1⟩
abbrev clear (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g),3⟩
abbrev storeWord (r : GPR) (d : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsi, disp := addr d}) (.reg r),4⟩


abbrev copyReg (d s : GPR) : Instr := ⟨.mov .q (.reg d) (.reg s),3⟩
abbrev storeByte (g : GPR) : Instr := ⟨.mov .b (.mem {base := some .rcx}) (.reg g),2⟩
abbrev shrink : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 4#8),4⟩
abbrev readByteInst : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .r9}),4⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, load .r10 0 3, [0x4c, 0x8b, 0x17]),
   (3, copyReg .r9 .rsi, [0x49, 0x89, 0xf1]),
   (6, copyReg .rcx .rdx, [0x48, 0x89, 0xd1]),
   (9, binImm .cmp .r10 0, [0x49, 0x83, 0xfa, 0x00]),
   (13, branch .e 68, [0x74, 0x44]),
   (15, readByteInst, [0x41, 0x0f, 0xb6, 0x01]),
   (19, copyReg .rdx .rax, [0x48, 0x89, 0xc2]),
   (22, shrink, [0x48, 0xc1, 0xea, 0x04]),
   (26, binImm .cmp .rdx 10, [0x48, 0x83, 0xfa, 0x0a]),
   (30, branch .b 4, [0x72, 0x04]),
   (32, binImm .add .rdx 39, [0x48, 0x83, 0xc2, 0x27]),
   (36, binImm .add .rdx 48, [0x48, 0x83, 0xc2, 0x30]),
   (40, storeByte .rdx, [0x88, 0x11]),
   (42, binImm .add .rcx 1, [0x48, 0x83, 0xc1, 0x01]),
   (46, copyReg .rdx .rax, [0x48, 0x89, 0xc2]),
   (49, binImm .and .rdx 15, [0x48, 0x83, 0xe2, 0x0f]),
   (53, binImm .cmp .rdx 10, [0x48, 0x83, 0xfa, 0x0a]),
   (57, branch .b 4, [0x72, 0x04]),
   (59, binImm .add .rdx 39, [0x48, 0x83, 0xc2, 0x27]),
   (63, binImm .add .rdx 48, [0x48, 0x83, 0xc2, 0x30]),
   (67, storeByte .rdx, [0x88, 0x11]),
   (69, binImm .add .rcx 1, [0x48, 0x83, 0xc1, 0x01]),
   (73, binImm .add .r9 1, [0x49, 0x83, 0xc1, 0x01]),
   (77, binImm .sub .r10 1, [0x49, 0x83, 0xea, 0x01]),
   (81, branch .ne (-68), [0x75, 0xbc]),
   (83, zero .rax, [0x31, 0xc0]),
   (85, retInst, [0xc3])]

def bytes := lantern_e1_hex.bytes0

theorem size : (bytes).size = 86 := by decide
theorem encodingMatches :
    (program).flatMap (fun row => row.2.2) = (bytes).data.toList := by decide

def instrAt (off : Nat) : Option Instr :=
  (((program).find? fun row => row.1 == off).map fun row => row.2.1)

structure Match (e : Env) : Prop where
  offset : e.entryOffset = 0
  text : e.textSize = (bytes).size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded (bytes) e.base
  fetch : e.fetch = fetchAt (bytes) (instrAt) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (a : Args) : Nat := 8+20*a.count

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

theorem carryFlag (x y : Word) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, uval_q]

theorem notZeroFlag (x y : Word) (f : Flags) :
    Cc.ne.eval (Flags.sub .q x y f) = Bool.not ((x - y) == 0) := by
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, trunc_q]

theorem returnStep (s : Cpu) (h : Live s) (ret : Word)
    (hr : s.mem.readSize .q (get s .rsp) = ret) (hc : canonical ret = true) :
    step retInst s = {put s .rsp (get s .rsp + 8) with rip := ret} := by
  rw [step_ret_taken h (by simpa [Cpu.readMem, hr] using hc)]
  simp [Cpu.readMem, hr, Cpu.setReg, Value.writeView]


end Lantern.Proofs.X86_64.lantern_e1_hex
