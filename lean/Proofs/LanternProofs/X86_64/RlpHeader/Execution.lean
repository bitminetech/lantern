import LanternProofs.RlpHeaderStores
import LanternModels.X86_64.lantern_rlp_headImage
import LanternModels.X86_64.lantern_rlp_prefixImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.RlpHeader

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.RlpHeader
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
abbrev initial (p : Bool) : Instr := ⟨.mov .d (.reg .r8) (.imm (if p then 1 else 23)),6⟩
abbrev publish : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .r8),3⟩
abbrev storeByte (g : GPR) : Instr := ⟨.mov .b (.mem {base := some .rcx}) (.reg g),2⟩
abbrev skip : Instr := ⟨.jmp (.rel 24),2⟩
abbrev shrink : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 8#8),4⟩

def program (p : Bool) : List (Nat × Instr × List UInt8) :=
  [(0, load .rax 0 3, [0x48, 0x8b, 0x07]),
   (3, load .rdx 8 4, [0x48, 0x8b, 0x57, 0x08]),
   (7, initial p, [0x41, 0xb8, if p then 0x01 else 0x17, 0x00, 0x00, 0x00]),
   (13, copyReg .rcx .rsi, [0x48, 0x89, 0xf1]),
   (16, binImm .add .rcx 23, [0x48, 0x83, 0xc1, 0x17]),
   (20, binImm .cmp .rax 56, [0x48, 0x83, 0xf8, 0x38]),
   (24, branch .ae 5, [0x73, 0x05]),
   (26, binReg .add .rdx .rax, [0x48, 0x01, 0xc2]),
   (29, skip, [0xeb, 0x18]),
   (31, binImm .add .rdx 55, [0x48, 0x83, 0xc2, 0x37]),
   (35, storeByte .rax, [0x88, 0x01]),
   (37, binImm .sub .rcx 1, [0x48, 0x83, 0xe9, 0x01]),
   (41, binImm (if p then .add else .sub) .r8 1, [0x49, 0x83, if p then 0xc0 else 0xe8, 0x01]),
   (45, binImm .add .rdx 1, [0x48, 0x83, 0xc2, 0x01]),
   (49, shrink, [0x48, 0xc1, 0xe8, 0x08]),
   (53, branch .ne (-20), [0x75, 0xec]),
   (55, storeByte .rdx, [0x88, 0x11]),
   (57, publish, [0x4c, 0x89, 0x06]),
   (60, zero .rax, [0x31, 0xc0]),
   (62, retInst, [0xc3])]

def bytes : Bool → ByteArray
  | true => lantern_rlp_head.bytes0
  | false => lantern_rlp_prefix.bytes0

theorem size (p : Bool) : (bytes p).size = 63 := by cases p <;> decide
theorem encodingMatches (p : Bool) :
    (program p).flatMap (fun row => row.2.2) = (bytes p).data.toList := by cases p <;> decide

def instrAt (p : Bool) (off : Nat) : Option Instr :=
  (((program p).find? fun row => row.1 == off).map fun row => row.2.1)

structure Match (e : Env) (p : Bool) : Prop where
  offset : e.entryOffset = 0
  text : e.textSize = (bytes p).size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded (bytes p) e.base
  fetch : e.fetch = fetchAt (bytes p) (instrAt p) e.base

def admitted (forward : Bool) (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e forward ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine (forward : Bool) : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted forward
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

theorem carryFlag (x y : Word) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, uval_q]

theorem notZeroFlag (x y : Word) (f : Flags) :
    Cc.ne.eval (Flags.sub .q x y f) = Bool.not ((x - y) == 0) := by
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, trunc_q]

theorem publishStep (s : Cpu) (h : Live s) :
    step publish s = next {s with mem := s.mem.writeSize .q (get s .rsi) (get s .r8)} 3 := by
  rw [step_mov_mem_reg .q _ .r8 h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem returnStep (s : Cpu) (h : Live s) (ret : Word)
    (hr : s.mem.readSize .q (get s .rsp) = ret) (hc : canonical ret = true) :
    step retInst s = {put s .rsp (get s .rsp + 8) with rip := ret} := by
  rw [step_ret_taken h (by simpa [Cpu.readMem, hr] using hc)]
  simp [Cpu.readMem, hr, Cpu.setReg, Value.writeView]


end Lantern.Proofs.X86_64.RlpHeader
