import LanternProofs.RlpHeaderStores
import LanternModels.ARM64.lantern_rlp_headImage
import LanternModels.ARM64.lantern_rlp_prefixImage
import LanternProofs.ARM64.Helpers
import LanternProofs.StoreSlotDivision

namespace Lantern.Proofs.ARM64.RlpHeader

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.RlpHeader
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


abbrev storeByte (src : Nat) : Instr := .str .B8 (r src) (.Offset (r 12) 0)
abbrev checkLen := Instr.addSubImm .W64 .SUBS .xzr (r 9) 56 false
abbrev shrink : Instr := .bitfield .W64 .UBFM (r 9) (r 9) 8 63

def instrs (p : Bool) : Array Instr := #[
  load 9 0,load 10 8,movZ 11 (if p then 1 else 23),immOp .ADD 12 1 23,
  checkLen,.bCond .CS 12,regOp .ADD (r 10) (r 10) (r 9),.b 32,immOp .ADD 10 10 55,
  storeByte 9,immOp .SUB 12 12 1,immOp (if p then .ADD else .SUB) 11 11 1,
  immOp .ADD 10 10 1,shrink,.cbz .W64 true (r 9) (-20),
  storeByte 10,storeWord 11 0,movZ 0 0,retInst]

def words : Bool → Array (BitVec 32)
  | true => lantern_rlp_head.words0
  | false => lantern_rlp_prefix.words0

theorem decoded (p : Bool) (i : Fin 19) :
    decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
   | .bl off => some (s.pc + off)
   | .blr reg => some (s.readReg64 reg)
   | _ => none⟩

def program (p : Bool) (e : Env) : Program := .ofWords e.base (words p).toList

structure Match (e : Env) (p : Bool) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 76
  program : e.prog = program p e
  event : e.mkEvent = event

def admitted (forward : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e forward ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine (forward : Bool) : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted forward
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 64

theorem fetch {e : Env} {p : Bool} (hm : Match e p) {s : State}
    (loaded : e.prog.CodeLoaded s.mem) {i : Fin 19}
    (pc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (instrs p)[i.val]! := by
  rw [hm.program] at loaded ⊢
  have index : i.val < (words p).size := by cases p <;> exact i.isLt
  rw [pc, program, fetch_word_at _ _ _ loaded ⟨i.val,index⟩]
  simpa only [getElem!_pos (words p) i.val index] using decoded p i

abbrev get (s : State) (k : Nat) : Word := s.readReg64 (r k)
abbrev put (s : State) (k : Nat) (v : Word) : State := s.writeReg64 (r k) v
abbrev eval (preset : Bool) (p : Program) (i : Nat) (s : State) : State := p.evalInst (instrs preset)[i]! s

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

end Lantern.Proofs.ARM64.RlpHeader
