import LanternReference.SeenFloors
import LanternModels.X86_64.lantern_seen_floorsImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_seen_floors

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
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
abbrev shiftOp (p : Preset) (g : GPR) (op : ShiftKind) (hi : Bool := false) : Instr :=
  ⟨.shift op .q (.reg g) (.imm8 (BitVec.ofNat 8 (if hi then 64 - shift p else shift p))),4⟩
abbrev statusMax : Instr := ⟨.mov .q (.reg .rax) (.imm (-1)),7⟩
abbrev copyReg (d s : GPR) : Instr := ⟨.mov .q (.reg d) (.reg s),3⟩
abbrev storeWord (r : GPR) (d : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsi, disp := addr d}) (.reg r),4⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, zero .rdx, [0x31, 0xd2]),
   (2, load .rax 0 3, [0x48, 0x8b, 0x07]),
   (5, subtractGenesis, [0x48, 0x2b, 0x47, 0x08]),
   (9, branch .b 57, [0x72, 0x39]),
   (11, load .r8 408 7, [0x4c, 0x8b, 0x87, 0x98, 0x01, 0x00, 0x00]),
   (18, testDuration, [0x4d, 0x85, 0xc0]),
   (21, branch .e 45, [0x74, 0x2d]),
   (23, clear .r10, [0x45, 0x31, 0xd2]),
   (26, movCount, [0xb9, 0x40, 0x00, 0x00, 0x00]),
   (31, moveBit, [0x49, 0x89, 0xc1]),
   (34, takeBit, [0x49, 0xc1, 0xe9, 0x3f]),
   (38, binReg .add .rax .rax, [0x48, 0x01, 0xc0]),
   (41, binReg .add .r10 .r10, [0x4d, 0x01, 0xd2]),
   (44, binReg .add .r10 .r9, [0x4d, 0x01, 0xca]),
   (47, binReg .add .rdx .rdx, [0x48, 0x01, 0xd2]),
   (50, binReg .cmp .r10 .r8, [0x4d, 0x39, 0xc2]),
   (53, branch .b 7, [0x72, 0x07]),
   (55, binReg .sub .r10 .r8, [0x4d, 0x29, 0xc2]),
   (58, binImm .add .rdx 1, [0x48, 0x83, 0xc2, 0x01]),
   (62, binImm .sub .rcx 1, [0x48, 0x83, 0xe9, 0x01]),
   (66, branch .ne (-37), [0x75, 0xdb]),
   (68, copyReg .r9 .rdx, [0x49, 0x89, 0xd1]),
   (71, binImm .sub .r9 1, [0x49, 0x83, 0xe9, 0x01]),
   (75, branch .ae 3, [0x73, 0x03]),
   (77, clear .r9, [0x45, 0x31, 0xc9]),
   (80, shiftOp p .rdx .shr, [0x48, 0xc1, 0xea, if p = .mainnet then 5 else 3]),
   (84, binImm .sub .rdx 3, [0x48, 0x83, 0xea, 0x03]),
   (88, branch .ae 2, [0x73, 0x02]),
   (90, zero .rdx, [0x31, 0xd2]),
   (92, load .rax 56 4, [0x48, 0x8b, 0x47, 0x38]),
   (96, copyReg .rcx .rax, [0x48, 0x89, 0xc1]),
   (99, shiftOp p .rax .shl, [0x48, 0xc1, 0xe0, if p = .mainnet then 5 else 3]),
   (103, shiftOp p .rcx .shr true, [0x48, 0xc1, 0xe9, if p = .mainnet then 59 else 61]),
   (107, branch .e 7, [0x74, 0x07]),
   (109, statusMax, [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (116, publish, [0x48, 0x89, 0x16]),
   (119, storeWord .r9 8, [0x4c, 0x89, 0x4e, 0x08]),
   (123, storeWord .rax 16, [0x48, 0x89, 0x46, 0x10]),
   (127, zero .rax, [0x31, 0xc0]),
   (129, retInst, [0xc3])]

def bytes : Preset → ByteArray
  | .mainnet => lantern_seen_floors.bytes0
  | .minimal => lantern_seen_floors.bytes1

theorem size (p : Preset) : (bytes p).size = 130 := by cases p <;> decide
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

def stepBound (_ : Memory) (_ : Args) : Nat := 900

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

theorem subGenesisStep (s : Cpu) (h : Live s) :
    step subtractGenesis s = subResult s .rax (s.mem.readSize .q (get s .rdi + 8)) 4 := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, subResult, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, Value.writeView, Flags.subResult, trunc_q,
    fromView, Ea.addr, Ea.offset, Cpu.readMem]

theorem cmpStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (binReg .cmp d r) s = next {s with flags := Flags.sub .q (get s d) (get s r) s.flags} 3 := by
  rw [step_cmp_reg_reg _ _ _ h, getReg_q, getReg_q]

theorem subStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (binReg .sub d r) s = subResult s d (get s r) 3 := by
  rw [step_sub_reg_reg _ _ _ h, getReg_q, getReg_q]
  simp [subResult, Flags.subResult, Value.writeView]

theorem addStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (binReg .add d r) s = addResult s d (get s r) 3 := by
  rw [step_add_reg_reg _ _ _ h, getReg_q, getReg_q]
  simp [addResult, Flags.addResult, Value.writeView]

theorem subOneStep (s : Cpu) (h : Live s) :
    step (binImm .sub .rcx 1) s = subResult s .rcx 1 4 := by
  rw [step_sub_reg_imm _ _ _ h, getReg_q]
  simp [subResult, Flags.subResult, Value.writeView]

theorem addOneStep (s : Cpu) (h : Live s) :
    step (binImm .add .rdx 1) s = addResult s .rdx 1 4 := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, addResult, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, Value.writeView, Flags.addResult, trunc_q]

theorem countStep (s : Cpu) (h : Live s) : step movCount s = next (put s .rcx 64) 5 := by
  rw [step_mov_reg_imm _ _ _ h]; rfl

theorem moveBitStep (s : Cpu) (h : Live s) : step moveBit s = next (put s .r9 (get s .rax)) 3 := by
  rw [step_mov_reg_reg _ _ _ h, getReg_q, show Value.writeView .q (get s .r9) (get s .rax) = get s .rax from rfl]

def shiftBit (s : Cpu) : Cpu :=
  let v := get s .r9 >>> (63 : Nat)
  next {put s .r9 v with
    flags := Flags.shiftFlags .shr .q (get s .r9) v 63
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 3}} 4

theorem takeBitStep (s : Cpu) (h : Live s) : step takeBit s = shiftBit s := by
  rw [step_shift_reg_nonzero _ _ _ _ h (by decide)]
  simp [shiftBit, get, getReg_q, Value.writeView, trunc_q, show Flags.shiftCount .q 63#8 = (63 : Nat) by decide]

theorem carryFlag (x y : Word) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, uval_q]

theorem notZeroFlag (x y : Word) (f : Flags) :
    Cc.ne.eval (Flags.sub .q x y f) = Bool.not ((x - y) == 0) := by
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, trunc_q]

theorem publishStep (s : Cpu) (h : Live s) :
    step publish s = next {s with mem := s.mem.writeSize .q (get s .rsi) (get s .rdx)} 3 := by
  rw [step_mov_mem_reg .q _ .rdx h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem returnStep (s : Cpu) (h : Live s) (ret : Word)
    (hr : s.mem.readSize .q (get s .rsp) = ret) (hc : canonical ret = true) :
    step retInst s = {put s .rsp (get s .rsp + 8) with rip := ret} := by
  rw [step_ret_taken h (by simpa [Cpu.readMem, hr] using hc)]
  simp [Cpu.readMem, hr, Cpu.setReg, Value.writeView]

end Lantern.Proofs.X86_64.lantern_seen_floors
