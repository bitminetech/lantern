import LanternReference.NodeEth1SnapshotSize
import LanternModels.X86_64.lantern_node_eth1_snapshot_sizeImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_node_eth1_snapshot_size

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeEth1SnapshotSize Lantern.Models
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


abbrev checkState : Instr := ⟨.bin .cmp .q (fromView 0) (.imm 1),4⟩
abbrev copyReg (d s : GPR) : Instr := ⟨.mov .q (.reg d) (.reg s),3⟩
abbrev setCap : Instr := ⟨.mov .d (.reg .rdx) (.imm 16),5⟩
abbrev product (d s : GPR) (n : Val) (k : Nat) : Instr := ⟨.imulr .q d (.reg s) (some n),k⟩
abbrev scale : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 5),4⟩
abbrev publish : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax),3⟩

def program (_ : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, clear .r10, [0x45, 0x31, 0xd2]),
   (3, zero .rdx, [0x31, 0xd2]),
   (5, zero .rcx, [0x31, 0xc9]),
   (7, clear .r8, [0x45, 0x31, 0xc0]),
   (10, checkState, [0x48, 0x83, 0x3f, 0x01]),
   (14, branch .ne 43, [0x75, 0x2b]),
   (16, load .r10 1088 7, [0x4c, 0x8b, 0x97, 0x40, 0x04, 0x00, 0x00]),
   (23, load .r8 40 4, [0x4c, 0x8b, 0x47, 0x28]),
   (27, load .rdx 1104 7, [0x48, 0x8b, 0x97, 0x50, 0x04, 0x00, 0x00]),
   (34, binReg .sub .rdx .r8, [0x4c, 0x29, 0xc2]),
   (37, branch .ae 2, [0x73, 0x02]),
   (39, zero .rdx, [0x31, 0xd2]),
   (41, binImm .cmp .rdx 16, [0x48, 0x83, 0xfa, 0x10]),
   (45, branch .be 5, [0x76, 0x05]),
   (47, setCap, [0xba, 0x10, 0x00, 0x00, 0x00]),
   (52, load .rcx 1120 7, [0x48, 0x8b, 0x8f, 0x60, 0x04, 0x00, 0x00]),
   (59, product .rax .r10 88 4, [0x49, 0x6b, 0xc2, 0x58]),
   (63, binImm .add .rax 24, [0x48, 0x83, 0xc0, 0x18]),
   (67, product .r9 .rdx 200 7, [0x4c, 0x69, 0xca, 0xc8, 0x00, 0x00, 0x00]),
   (74, binReg .add .rax .r9, [0x4c, 0x01, 0xc8]),
   (77, copyReg .r9 .rcx, [0x49, 0x89, 0xc9]),
   (80, scale, [0x49, 0xc1, 0xe1, 0x05]),
   (84, binReg .add .rax .r9, [0x4c, 0x01, 0xc8]),
   (87, publish, [0x48, 0x89, 0x06]),
   (90, storeWord .r10 8, [0x4c, 0x89, 0x56, 0x08]),
   (94, storeWord .rdx 16, [0x48, 0x89, 0x56, 0x10]),
   (98, storeWord .rcx 24, [0x48, 0x89, 0x4e, 0x18]),
   (102, storeWord .r8 32, [0x4c, 0x89, 0x46, 0x20]),
   (106, zero .rax, [0x31, 0xc0]),
   (108, retInst, [0xc3])]

def bytes : Preset → ByteArray
  | .mainnet => lantern_node_eth1_snapshot_size.bytes0
  | .minimal => lantern_node_eth1_snapshot_size.bytes0

theorem size (p : Preset) : (bytes p).size = 109 := by cases p <;> decide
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

def stepBound (_ : Memory) (_ : Args) : Nat := 30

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
    step publish s = next {s with mem := s.mem.writeSize .q (get s .rsi) (get s .rax)} 3 := by
  rw [step_mov_mem_reg .q _ .rax h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem returnStep (s : Cpu) (h : Live s) (ret : Word)
    (hr : s.mem.readSize .q (get s .rsp) = ret) (hc : canonical ret = true) :
    step retInst s = {put s .rsp (get s .rsp + 8) with rip := ret} := by
  rw [step_ret_taken h (by simpa [Cpu.readMem, hr] using hc)]
  simp [Cpu.readMem, hr, Cpu.setReg, Value.writeView]


end Lantern.Proofs.X86_64.lantern_node_eth1_snapshot_size
