import LanternProofs.E1AbiCheckStores
import LanternModels.ARM64.lantern_e1_abi_checkImage
import LanternProofs.ARM64.Helpers
import LanternProofs.StoreSlotDivision

namespace Lantern.Proofs.ARM64.lantern_e1_abi_check

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.E1AbiCheck
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

abbrev r := argReg
abbrev load (dst : Nat) (off : Word) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r 0) off)
abbrev movZ (dst : Nat) (v : BitVec 16) : Instr := .moveWide .W64 .MOVZ (r dst) v 0
abbrev regOp (op : AddSubOp) (d a b : Reg) : Instr :=
  .addSubShift .W64 op d a b .LSL 0
abbrev immOp (op : AddSubOp) (d a : Nat) (i : BitVec 12) : Instr :=
  .addSubImm .W64 op (r d) (r a) i false
abbrev storeWord (k d : Nat) : Instr := .str .X64 (r k) (.Offset (r 1) (addr d))
abbrev retInst : Instr := .ret (r 30)


abbrev setting (v : BitVec 16) := Instr.moveWide .W64 .MOVZ (r 10) v 48
abbrev combine := Instr.logicalShift .W64 .ORR (r 11) (r 11) (r 9) .LSL 0

def instrs : Array Instr := #[
  movZ 11 0, load 9 0, combine, load 9 8,
  combine, load 9 16, combine, load 9 24,
  setting 40960, regOp .SUB (r 9) (r 9) (r 10), combine, load 9 32,
  combine, load 9 40, combine, load 9 48,
  combine, load 9 56, setting 1, regOp .SUB (r 9) (r 9) (r 10),
  combine, load 9 64, combine, load 9 72,
  combine, load 9 80, combine, load 9 88,
  setting 16385, regOp .SUB (r 9) (r 9) (r 10), combine, load 9 96,
  combine, load 9 104, combine, load 9 112,
  combine, load 9 120, setting 32769, regOp .SUB (r 9) (r 9) (r 10),
  combine, load 9 128, combine, load 9 136,
  combine, load 9 144, combine, load 9 152,
  setting 2, regOp .SUB (r 9) (r 9) (r 10), combine, load 9 160,
  combine, load 9 168, combine, load 9 176,
  combine, load 9 184, setting 12288, regOp .SUB (r 9) (r 9) (r 10),
  combine, load 9 240, combine, load 9 248,
  combine, load 9 256, combine, load 9 264,
  combine, load 9 272, combine, load 9 280,
  setting 8192, regOp .SUB (r 9) (r 9) (r 10), combine, load 9 320,
  combine, load 9 328, combine, load 9 336,
  combine, load 9 344, setting 2048, regOp .SUB (r 9) (r 9) (r 10),
  combine, load 9 360, combine, load 9 368,
  combine, load 9 376, combine, load 9 384,
  combine, load 9 392, combine, load 9 400,
  combine, load 9 408, setting 24576, regOp .SUB (r 9) (r 9) (r 10),
  combine, load 9 512, combine, load 9 520,
  combine, load 9 528, combine, load 9 536,
  setting 2048, regOp .SUB (r 9) (r 9) (r 10), combine, load 9 552,
  combine, load 9 560, combine, load 9 568,
  combine, movZ 10 0, .cbz .W64 true (r 11) 8, movZ 10 1,
  storeWord 10 0, movZ 0 0, retInst]

def words := lantern_e1_abi_check.words0

theorem decoded (i : Fin 123) :
    decode (words)[i.val]! = some (instrs)[i.val]! := by
  decide +revert

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
   | .bl off => some (s.pc + off)
   | .blr reg => some (s.readReg64 reg)
   | _ => none⟩

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Match (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 492
  program : e.prog = program e
  event : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 192

theorem fetch {e : Env} (hm : Match e) {s : State}
    (loaded : e.prog.CodeLoaded s.mem) {i : Fin 123}
    (pc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [hm.program] at loaded ⊢
  have index : i.val < (words).size := by exact i.isLt
  rw [pc, program, fetch_word_at _ _ _ loaded ⟨i.val,index⟩]
  simpa only [getElem!_pos (words) i.val index] using decoded i

abbrev get (s : State) (k : Nat) : Word := s.readReg64 (r k)
abbrev put (s : State) (k : Nat) (v : Word) : State := s.writeReg64 (r k) v
abbrev eval (p : Program) (i : Nat) (s : State) : State := p.evalInst (instrs)[i]! s

theorem loadStep (p : Program) (s : State) (dst : Nat) (off : Word)
    (hc : s.mem.canRead (get s 0 + off) 8 = true) :
    p.evalInst (load dst off) s = (put s dst (s.mem.read64 (get s 0 + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

theorem movZStep (p : Program) (s : State) (dst : Nat) (v : BitVec 16) :
    p.evalInst (movZ dst v) s = (put s dst (v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg]

private theorem subWide (x y : Word) :
    (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
  have hNot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by simp [BitVec.toNat_not]
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [hNot, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem subResult (x y : Word) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  change (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, subWide, BitVec.toNat_sub]

theorem subC (x y : Word) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  change (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat)
  simp only [AddWithCarry64, ite_true]
  rw [BitVec.msb_eq_decide, subWide]
  by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega

theorem subZ (x y : Word) :
    (AddWithCarry64 x (~~~y) true).2.z = (x - y == 0) := by
  rw [← subResult x y]
  rfl

theorem subsRegStep (p : Program) (s : State) (d a b : Nat) :
    p.evalInst (regOp .SUBS (r d) (r a) (r b)) s =
      ((put s d (get s a - get s b)).setPState
        (AddWithCarry64 (get s a) (~~~get s b) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, subResult]

theorem cmpStep (p : Program) (s : State) (a b : Nat) :
    p.evalInst (regOp .SUBS .xzr (r a) (r b)) s =
      (s.setPState (AddWithCarry64 (get s a) (~~~get s b) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64]
theorem conditionNe (p : Program) (s : State) (offset : Word) :
    p.evalInst (.bCond .NE offset) s =
      if s.pstate.z = false then s.setPC (s.pc + offset) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds]

theorem retStep (p : Program) (s : State) :
    p.evalInst retInst s = s.setPC (get s 30) := rfl

end Lantern.Proofs.ARM64.lantern_e1_abi_check
