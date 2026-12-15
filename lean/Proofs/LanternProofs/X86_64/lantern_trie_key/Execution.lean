import LanternReference.TrieKey
import LanternModels.X86_64.lantern_trie_keyImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_trie_key

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.TrieKey Lantern.Models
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
abbrev fixed (op : ShiftKind) (g : GPR) (v : BitVec 8) : Instr := ⟨.shift op .q (.reg g) (.imm8 v),4⟩
abbrev dynamic : Instr := ⟨.shift .shl .q (.reg .r8) .cl,3⟩
abbrev copyReg (d s : GPR) : Instr := ⟨.mov .q (.reg d) (.reg s),3⟩
abbrev storeWord (r : GPR) (d : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsi, disp := addr d}) (.reg r),4⟩

def program (_ : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, load .rax 0 3, [0x48, 0x8b, 0x07]),
   (3, load .rdx 8 4, [0x48, 0x8b, 0x57, 0x08]),
   (7, copyReg .r9 .rax, [0x49, 0x89, 0xc1]),
   (10, binImm .add .r9 1, [0x49, 0x83, 0xc1, 0x01]),
   (14, copyReg .rcx .r9, [0x4c, 0x89, 0xc9]),
   (17, binReg .sub .r9 .rdx, [0x49, 0x29, 0xd1]),
   (20, binReg .sub .rdx .rcx, [0x48, 0x29, 0xca]),
   (23, fixed .shr .r9 63, [0x49, 0xc1, 0xe9, 0x3f]),
   (27, fixed .shr .rdx 63, [0x48, 0xc1, 0xea, 0x3f]),
   (31, binReg .add .rax .r9, [0x4c, 0x01, 0xc8]),
   (34, literal .r8 0 6, [0x41, 0xb8, 0x00, 0x00, 0x00, 0x00]),
   (40, binReg .sub .r8 .r9, [0x4d, 0x29, 0xc8]),
   (43, binReg .sub .r8 .rdx, [0x49, 0x29, 0xd0]),
   (46, binReg .and .rax .r8, [0x4c, 0x21, 0xc0]),
   (49, literal .rdx 127 5, [0xba, 0x7f, 0x00, 0x00, 0x00]),
   (54, binReg .sub .rdx .rax, [0x48, 0x29, 0xc2]),
   (57, fixed .shr .rdx 63, [0x48, 0xc1, 0xea, 0x3f]),
   (61, copyReg .r9 .rdx, [0x49, 0x89, 0xd1]),
   (64, binImm .add .r9 3, [0x49, 0x83, 0xc1, 0x03]),
   (68, copyReg .r8 .rax, [0x49, 0x89, 0xc0]),
   (71, binImm .sub .r8 1, [0x49, 0x83, 0xe8, 0x01]),
   (75, fixed .shr .r8 63, [0x49, 0xc1, 0xe8, 0x3f]),
   (79, binReg .add .rdx .r8, [0x4c, 0x01, 0xc2]),
   (82, fixed .shl .rdx 7, [0x48, 0xc1, 0xe2, 0x07]),
   (86, copyReg .r8 .rax, [0x49, 0x89, 0xc0]),
   (89, fixed .shr .r8 8, [0x49, 0xc1, 0xe8, 0x08]),
   (93, binImm .sub .r8 1, [0x49, 0x83, 0xe8, 0x01]),
   (97, fixed .shr .r8 63, [0x49, 0xc1, 0xe8, 0x3f]),
   (101, binReg .sub .r9 .r8, [0x4d, 0x29, 0xc1]),
   (104, copyReg .r8 .rax, [0x49, 0x89, 0xc0]),
   (107, fixed .shr .r8 16, [0x49, 0xc1, 0xe8, 0x10]),
   (111, binImm .sub .r8 1, [0x49, 0x83, 0xe8, 0x01]),
   (115, fixed .shr .r8 63, [0x49, 0xc1, 0xe8, 0x3f]),
   (119, binReg .sub .r9 .r8, [0x4d, 0x29, 0xc1]),
   (122, copyReg .r8 .rax, [0x49, 0x89, 0xc0]),
   (125, fixed .shr .r8 24, [0x49, 0xc1, 0xe8, 0x18]),
   (129, binImm .sub .r8 1, [0x49, 0x83, 0xe8, 0x01]),
   (133, fixed .shr .r8 63, [0x49, 0xc1, 0xe8, 0x3f]),
   (137, binReg .sub .r9 .r8, [0x4d, 0x29, 0xc1]),
   (140, binReg .add .rdx .r9, [0x4c, 0x01, 0xca]),
   (143, fixed .shl .rdx 56, [0x48, 0xc1, 0xe2, 0x38]),
   (147, copyReg .r8 .r9, [0x4d, 0x89, 0xc8]),
   (150, fixed .shl .r8 3, [0x49, 0xc1, 0xe0, 0x03]),
   (154, literal .rcx 56 5, [0xb9, 0x38, 0x00, 0x00, 0x00]),
   (159, binReg .sub .rcx .r8, [0x4c, 0x29, 0xc1]),
   (162, copyReg .r8 .rax, [0x49, 0x89, 0xc0]),
   (165, dynamic, [0x49, 0xd3, 0xe0]),
   (168, binReg .or .rdx .r8, [0x4c, 0x09, 0xc2]),
   (171, binImm .add .r9 1, [0x49, 0x83, 0xc1, 0x01]),
   (175, binReg .add .r9 .r9, [0x4d, 0x01, 0xc9]),
   (178, publish, [0x48, 0x89, 0x16]),
   (181, storeWord .r9 8, [0x4c, 0x89, 0x4e, 0x08]),
   (185, storeWord .rax 16, [0x48, 0x89, 0x46, 0x10]),
   (189, zero .rax, [0x31, 0xc0]),
   (191, retInst, [0xc3])]

def bytes : Preset → ByteArray
  | .mainnet => lantern_trie_key.bytes0
  | .minimal => lantern_trie_key.bytes0

theorem size (p : Preset) : (bytes p).size = 192 := by cases p <;> decide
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

def stepBound (_ : Memory) (_ : Args) : Nat := 55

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

end Lantern.Proofs.X86_64.lantern_trie_key
