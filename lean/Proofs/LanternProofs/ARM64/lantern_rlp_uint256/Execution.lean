import LanternProofs.RlpUint256Stores
import LanternModels.ARM64.lantern_rlp_uint256Image
import LanternProofs.ARM64.Helpers
import LanternProofs.StoreSlotDivision

namespace Lantern.Proofs.ARM64.lantern_rlp_uint256

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.RlpUint256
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
abbrev checkLen := Instr.addSubImm .W64 .SUBS .xzr (r 9) 128 false
abbrev shrink : Instr := .bitfield .W64 .UBFM (r 9) (r 9) 8 63

abbrev readByteInst : Instr := .ldr .W32 .B8 false (r 9) (.Offset (r 13) 0)
abbrev checkOne := Instr.addSubImm .W64 .SUBS .xzr (r 14) 1 false

def instrs : Array Instr := #[
  movZ 10 128,movZ 11 1,immOp .ADD 12 1 47,immOp .ADD 13 0 31,movZ 14 32,
  readByteInst,checkOne,.bCond .EQ 20,.cbz .W64 true (r 9) 36,
  immOp .SUB 13 13 1,immOp .SUB 14 14 1,.b (-24),
  checkLen,.bCond .CS 16,.cbz .W64 false (r 9) 48,regOp .ADD (r 10) (r 9) .xzr,.b 40,
  immOp .ADD 13 0 0,readByteInst,storeByte 9,immOp .SUB 12 12 1,immOp .ADD 11 11 1,
  immOp .ADD 10 10 1,immOp .ADD 13 13 1,immOp .SUB 14 14 1,.cbz .W64 true (r 14) (-28),
  storeByte 10,storeWord 11 0,movZ 0 0,retInst]

def words := lantern_rlp_uint256.words0

theorem decoded (i : Fin 30) :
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
  size : e.textBytes = 120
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

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 560

theorem fetch {e : Env} (hm : Match e) {s : State}
    (loaded : e.prog.CodeLoaded s.mem) {i : Fin 30}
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

end Lantern.Proofs.ARM64.lantern_rlp_uint256
