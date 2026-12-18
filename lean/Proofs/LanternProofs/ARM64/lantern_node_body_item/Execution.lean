import LanternReference.NodeBodyItem
import LanternModels.ARM64.lantern_node_body_itemImage
import LanternProofs.ARM64.Helpers
import LanternProofs.StoreSlotDivision

namespace Lantern.Proofs.ARM64.lantern_node_body_item

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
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
abbrev storeWord (k d : Nat) : Instr := .str .X64 (r k) (.Offset (r 2) (addr d))
abbrev retInst : Instr := .ret (r 30)


abbrev load32 (dst : Nat) (off : Word) : Instr := .ldr .W32 .W32 false (r dst) (.Offset (r 12) off)
abbrev checkLen (k : BitVec 12) := Instr.addSubImm .W64 .SUBS .xzr (r 9) k false
abbrev bad : Instr := .moveWide .W64 .MOVN (r 0) 0 0

abbrev queryWord (d : Nat) (off : Word) : Instr :=
  .ldr .W64 .X64 false (r d) (.Offset (r 1) off)
abbrev shrink : Instr := .bitfield .W64 .UBFM (r 14) (r 11) 2 63

def instrs (_ : Preset) : Array Instr := #[
  load 9 16, load 10 8, checkLen 184,
  .bCond .CC 276, regOp .ADD (r 12) (r 0) (r 10), load32 11 0,
  regOp .SUBS .xzr (r 9) (r 11), .bCond .CC 260, regOp .SUB (r 9) (r 9) (r 11),
  checkLen 88, .bCond .CC 248, regOp .ADD (r 10) (r 10) (r 11),
  regOp .ADD (r 12) (r 0) (r 10), load32 11 80, regOp .SUBS .xzr (r 9) (r 11),
  .bCond .CC 228, regOp .ADD (r 10) (r 10) (r 11), regOp .SUB (r 9) (r 9) (r 11),
  checkLen 216, .bCond .CC 212, queryWord 13 0,
  regOp .ADD (r 12) (r 0) (r 10), regOp .ADD (r 12) (r 12) (r 13), load32 14 204,
  load32 11 208, regOp .SUBS .xzr (r 11) (r 14), .bCond .CC 184,
  regOp .SUBS .xzr (r 9) (r 11), .bCond .CC 176, regOp .SUB (r 9) (r 11) (r 14),
  regOp .ADD (r 10) (r 10) (r 14), .cbz .W64 false (r 9) 132, checkLen 4,
  .bCond .CC 156, regOp .ADD (r 12) (r 0) (r 10), load32 11 0,
  regOp .SUBS .xzr (r 9) (r 11), .bCond .CC 140, shrink,
  .cbz .W64 false (r 14) 132, regOp .ADD (r 13) (r 14) (r 14), regOp .ADD (r 13) (r 13) (r 13),
  regOp .SUBS .xzr (r 13) (r 11), .bCond .CC 116, queryWord 13 8,
  regOp .SUBS .xzr (r 13) (r 14), .bCond .CS 76, regOp .ADD (r 12) (r 12) (r 13),
  regOp .ADD (r 12) (r 12) (r 13), regOp .ADD (r 12) (r 12) (r 13), regOp .ADD (r 12) (r 12) (r 13),
  load32 11 0, immOp .ADD 13 13 1, regOp .ADD (r 15) (r 9) .xzr,
  regOp .SUBS .xzr (r 13) (r 14), .bCond .CS 8, load32 15 4,
  regOp .SUBS .xzr (r 15) (r 11), .bCond .CC 56, regOp .SUBS .xzr (r 9) (r 15),
  .bCond .CC 48, regOp .ADD (r 10) (r 10) (r 11), regOp .SUB (r 9) (r 15) (r 11),
  .b 16, movZ 14 0, movZ 10 0,
  movZ 9 0, storeWord 14 0, storeWord 10 8,
  storeWord 9 16, movZ 0 0, retInst,
  bad, retInst]

def words : Preset → Array (BitVec 32)
  | .mainnet => lantern_node_body_item.words0
  | .minimal => lantern_node_body_item.words0

theorem decoded (p : Preset) (i : Fin 74) :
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
  size : e.textBytes = 296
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

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 74

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : State}
    (loaded : e.prog.CodeLoaded s.mem) {i : Fin 74}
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

theorem queryStep (p : Program) (s : State) (dst : Nat) (off : Word)
    (hc : s.mem.canRead (get s 1 + off) 8 = true) :
    p.evalInst (queryWord dst off) s = (put s dst (s.mem.read64 (get s 1 + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 1#5) + off) 8 = true at hc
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

end Lantern.Proofs.ARM64.lantern_node_body_item
