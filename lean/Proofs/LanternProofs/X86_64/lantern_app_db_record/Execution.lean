import LanternProofs.AppDbRecordStores
import LanternModels.X86_64.lantern_app_db_recordImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_app_db_record

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.AppDbRecord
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
abbrev copyReg (d s : GPR) : Instr := ⟨.mov .q (.reg d) (.reg s),3⟩
abbrev publish : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx),3⟩
abbrev record (g : GPR) (d : Word) : Instr :=
  ⟨.mov .q (.reg g) (.mem {base := some .rax,disp := d}),4⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, load .r8 0 3, [0x4c, 0x8b, 0x07]),
   (3, load .r9 8 4, [0x4c, 0x8b, 0x4f, 0x08]),
   (7, zero .rcx, [0x31, 0xc9]),
   (9, copyReg .rax .r8, [0x4c, 0x89, 0xc0]),
   (12, binImm .add .rax 80, [0x48, 0x83, 0xc0, 0x50]),
   (16, binReg .cmp .r9 .rax, [0x49, 0x39, 0xc1]),
   (19, branch .b 49, [0x72, 0x31]),
   (21, binReg .sub .r9 .rax, [0x49, 0x29, 0xc1]),
   (24, copyReg .rax .rsi, [0x48, 0x89, 0xf0]),
   (27, binReg .add .rax .r8, [0x4c, 0x01, 0xc0]),
   (30, record .r10 72, [0x4c, 0x8b, 0x50, 0x48]),
   (34, binReg .cmp .r9 .r10, [0x4d, 0x39, 0xd1]),
   (37, branch .b 31, [0x72, 0x1f]),
   (39, record .r9 56, [0x4c, 0x8b, 0x48, 0x38]),
   (43, record .r11 64, [0x4c, 0x8b, 0x58, 0x40]),
   (47, binReg .sub .r9 .r10, [0x4d, 0x29, 0xd1]),
   (50, binImm .sub .r9 24, [0x49, 0x83, 0xe9, 0x18]),
   (54, binImm .sub .r11 24, [0x49, 0x83, 0xeb, 0x18]),
   (58, binReg .or .r9 .r11, [0x4d, 0x09, 0xd9]),
   (61, branch .ne 7, [0x75, 0x07]),
   (63, copyReg .rcx .r8, [0x4c, 0x89, 0xc1]),
   (66, binImm .add .rcx 56, [0x48, 0x83, 0xc1, 0x38]),
   (70, publish, [0x48, 0x89, 0x0a]),
   (73, zero .rax, [0x31, 0xc0]),
   (75, retInst, [0xc3])]

def bytes := lantern_app_db_record.bytes0

theorem size : (bytes).size = 76 := by decide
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

def stepBound (_ : Memory) (_ : Args) : Nat := 32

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
    step publish s = next {s with mem := s.mem.writeSize .q (get s .rdx) (get s .rcx)} 3 := by
  rw [step_mov_mem_reg .q _ .rcx h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem returnStep (s : Cpu) (h : Live s) (ret : Word)
    (hr : s.mem.readSize .q (get s .rsp) = ret) (hc : canonical ret = true) :
    step retInst s = {put s .rsp (get s .rsp + 8) with rip := ret} := by
  rw [step_ret_taken h (by simpa [Cpu.readMem, hr] using hc)]
  simp [Cpu.readMem, hr, Cpu.setReg, Value.writeView]


end Lantern.Proofs.X86_64.lantern_app_db_record
