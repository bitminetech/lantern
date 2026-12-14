import LanternReference.SeenFloors
import LanternModels.ARM64.lantern_seen_floorsImage
import LanternProofs.ARM64.Helpers
import LanternProofs.StoreSlotDivision

namespace Lantern.Proofs.ARM64.lantern_seen_floors

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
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
abbrev shiftLeft (k : Nat) : Instr := .bitfield .W64 .UBFM (r k) (r k) 63 62
abbrev takeBit : Instr := .bitfield .W64 .UBFM (r 13) (r 9) 63 63
abbrev storeWord (k d : Nat) : Instr := .str .X64 (r k) (.Offset (r 1) (addr d))
abbrev epochShift (p : Preset) : Instr := .bitfield .W64 .UBFM (r 12) (r 14) (shift p) 63
abbrev scale (p : Preset) : Instr :=
  .bitfield .W64 .UBFM (r 10) (r 9) (64 - shift p) (63 - shift p)
abbrev limit (p : Preset) : Instr := .bitfield .W64 .UBFM (r 9) (r 9) (64 - shift p) 63
abbrev maximum : Instr := .moveWide .W64 .MOVN (r 10) 0 0
abbrev retInst : Instr := .ret (r 30)

def instrs (p : Preset) : Array Instr := #[
  movZ 14 0, load 9 0, load 10 8, regOp .SUBS (r 9) (r 9) (r 10),
  .bCond .CC 64, load 10 408, .cbz .W64 false (r 10) 56, movZ 11 0, movZ 12 64,
  takeBit, shiftLeft 9, shiftLeft 11, regOp .ADD (r 11) (r 11) (r 13), shiftLeft 14,
  regOp .SUBS .xzr (r 11) (r 10), .bCond .CC 12,
  regOp .SUB (r 11) (r 11) (r 10), immOp .ADD 14 14 1,
  immOp .SUBS 12 12 1, .bCond .NE (-40),
  immOp .SUBS 11 14 1, .bCond .CS 8, movZ 11 0,
  epochShift p, immOp .SUBS 12 12 3, .bCond .CS 8, movZ 12 0,
  load 9 56, scale p, limit p, .cbz .W64 false (r 9) 8, maximum,
  storeWord 12 0, storeWord 11 8, storeWord 10 16, movZ 0 0, retInst]

def words : Preset → Array (BitVec 32)
  | .mainnet => lantern_seen_floors.words0
  | .minimal => lantern_seen_floors.words1

theorem decoded (p : Preset) (i : Fin 37) :
    decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
   | .bl off => some (s.pc + off)
   | .blr reg => some (s.readReg64 reg)
   | _ => none⟩

def program (p : Preset) (e : Env) : Program := .ofWords e.base (words p).toList

structure Match (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 148
  program : e.prog = program p e
  event : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 800

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : State}
    (loaded : e.prog.CodeLoaded s.mem) {i : Fin 37}
    (pc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (instrs p)[i.val]! := by
  rw [hm.program] at loaded ⊢
  have index : i.val < (words p).size := by cases p <;> exact i.isLt
  rw [pc, program, fetch_word_at _ _ _ loaded ⟨i.val,index⟩]
  simpa only [getElem!_pos (words p) i.val index] using decoded p i

abbrev get (s : State) (k : Nat) : Word := s.readReg64 (r k)
abbrev put (s : State) (k : Nat) (v : Word) : State := s.writeReg64 (r k) v
abbrev eval (preset : Preset) (p : Program) (i : Nat) (s : State) : State := p.evalInst (instrs preset)[i]! s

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

theorem bitStep (p : Program) (s : State) :
    p.evalInst takeBit s = (put s 13 (get s 9 >>> (63 : Nat))).advancePC := rfl

theorem shiftLeftStep (p : Program) (s : State) (k : Nat) :
    p.evalInst (shiftLeft k) s = (put s k (get s k <<< (1 : Nat))).advancePC := rfl

theorem shiftAdd (x : Word) : (x <<< (1 : Nat)) = x + x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_two]

theorem addRegStep (p : Program) (s : State) (d a b : Nat) :
    p.evalInst (regOp .ADD (r d) (r a) (r b)) s =
      (put s d (get s a + get s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addWithCarry64_false_res]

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

theorem subRegStep (p : Program) (s : State) (d a b : Nat) :
    p.evalInst (regOp .SUB (r d) (r a) (r b)) s =
      (put s d (get s a - get s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, subResult]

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

theorem addOneStep (p : Program) (s : State) (d : Nat) :
    p.evalInst (immOp .ADD d d 1) s = (put s d (get s d + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]

theorem subOneStep (p : Program) (s : State) (d : Nat) :
    p.evalInst (immOp .SUBS d d 1) s =
      ((put s d (get s d - 1)).setPState (AddWithCarry64 (get s d) (~~~1) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg]
  have h := subResult (get s d) (1 : Word)
  change (AddWithCarry64 (get s d) 18446744073709551614#64 true).1 = _ at h
  rw [h]
  rfl

theorem conditionLo (p : Program) (s : State) (offset : Word) :
    p.evalInst (.bCond .CC offset) s =
      if s.pstate.c = false then s.setPC (s.pc + offset) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds]

theorem conditionNe (p : Program) (s : State) (offset : Word) :
    p.evalInst (.bCond .NE offset) s =
      if s.pstate.z = false then s.setPC (s.pc + offset) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds]

theorem conditionZero (p : Program) (s : State) (offset : Word) :
    p.evalInst (.cbz .W64 false (r 10) offset) s =
      if get s 10 = 0 then s.setPC (s.pc + offset) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]

theorem retStep (p : Program) (s : State) :
    p.evalInst retInst s = s.setPC (get s 30) := rfl

end Lantern.Proofs.ARM64.lantern_seen_floors
