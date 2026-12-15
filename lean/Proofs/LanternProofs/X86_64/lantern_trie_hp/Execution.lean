import LanternReference.TrieHp
import LanternModels.X86_64.lantern_trie_hpImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_trie_hp

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.TrieHp Lantern.Models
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
  [(0, load .r8 0 3, [0x4c, 0x8b, 0x07]),
   (3, load .rcx 8 4, [0x48, 0x8b, 0x4f, 0x08]),
   (7, load .rax 16 4, [0x48, 0x8b, 0x47, 0x10]),
   (11, load .r9 24 4, [0x4c, 0x8b, 0x4f, 0x18]),
   (15, binReg .sub .rax .rcx, [0x48, 0x29, 0xc8]),
   (18, fixed .shl .rcx 2 4, [0x48, 0xc1, 0xe1, 0x02]),
   (22, dynamic, [0x49, 0xd3, 0xe0]),
   (25, fixed .shr .r8 1 3, [0x49, 0xd1, 0xe8]),
   (28, copyReg .rdx .rax, [0x48, 0x89, 0xc2]),
   (31, fixed .shl .rdx 2 4, [0x48, 0xc1, 0xe2, 0x02]),
   (35, literal .rcx 63 5, [0xb9, 0x3f, 0x00, 0x00, 0x00]),
   (40, binReg .sub .rcx .rdx, [0x48, 0x29, 0xd1]),
   (43, dynamicR, [0x49, 0xd3, 0xe8]),
   (46, copyReg .rdx .r8, [0x4c, 0x89, 0xc2]),
   (49, copyReg .rcx .rax, [0x48, 0x89, 0xc1]),
   (52, fixed .shr .rcx 1 3, [0x48, 0xd1, 0xe9]),
   (55, binReg .sub .rax .rcx, [0x48, 0x29, 0xc8]),
   (58, binReg .sub .rax .rcx, [0x48, 0x29, 0xc8]),
   (61, binReg .add .r9 .rax, [0x49, 0x01, 0xc1]),
   (64, fixed .shl .r9 4 4, [0x49, 0xc1, 0xe1, 0x04]),
   (68, literal .rax 0 5, [0xb8, 0x00, 0x00, 0x00, 0x00]),
   (73, binReg .sub .rax .rcx, [0x48, 0x29, 0xc8]),
   (76, fixed .shr .rax 63 4, [0x48, 0xc1, 0xe8, 0x3f]),
   (80, literal .r10 0 6, [0x41, 0xba, 0x00, 0x00, 0x00, 0x00]),
   (86, binReg .sub .r10 .rax, [0x49, 0x29, 0xc2]),
   (89, copyReg .r8 .rcx, [0x49, 0x89, 0xc8]),
   (92, binImm .add .r8 1, [0x49, 0x83, 0xc0, 0x01]),
   (96, binReg .add .rax .r8, [0x4c, 0x01, 0xc0]),
   (99, binImm .add .r8 127, [0x49, 0x83, 0xc0, 0x7f]),
   (103, binImm .add .r8 1, [0x49, 0x83, 0xc0, 0x01]),
   (107, binReg .and .r8 .r10, [0x4d, 0x21, 0xd0]),
   (110, fixed .shl .r8 8 4, [0x49, 0xc1, 0xe0, 0x08]),
   (114, binReg .add .r8 .r9, [0x4d, 0x01, 0xc8]),
   (117, fixed .shl .rcx 3 4, [0x48, 0xc1, 0xe1, 0x03]),
   (121, dynamic, [0x49, 0xd3, 0xe0]),
   (124, binReg .add .rdx .r8, [0x4c, 0x01, 0xc2]),
   (127, copyReg .r9 .rax, [0x49, 0x89, 0xc1]),
   (130, publish, [0x48, 0x89, 0x16]),
   (133, storeWord .r9 8, [0x4c, 0x89, 0x4e, 0x08]),
   (137, zero .rax, [0x31, 0xc0]),
   (139, retInst, [0xc3])]

def bytes : Preset → ByteArray
  | .mainnet => lantern_trie_hp.bytes0
  | .minimal => lantern_trie_hp.bytes0

theorem size (p : Preset) : (bytes p).size = 140 := by cases p <;> decide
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

def stepBound (_ : Memory) (_ : Args) : Nat := 41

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

end Lantern.Proofs.X86_64.lantern_trie_hp
