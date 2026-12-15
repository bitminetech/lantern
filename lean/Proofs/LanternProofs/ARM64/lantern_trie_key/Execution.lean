import LanternReference.TrieKey
import LanternModels.ARM64.lantern_trie_keyImage
import LanternProofs.ARM64.Helpers
import LanternProofs.StoreSlotDivision

namespace Lantern.Proofs.ARM64.lantern_trie_key

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.TrieKey Lantern.Models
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
abbrev retInst : Instr := .ret (r 30)

def instrs (_ : Preset) : Array Instr := #[
  load 10 0,
  load 12 8,
  .logicalShift .W64 .ORR (r 11) .xzr (r 10) .LSL 0,
  immOp .ADD 11 11 1,
  .logicalShift .W64 .ORR (r 13) .xzr (r 11) .LSL 0,
  regOp .SUB (r 11) (r 11) (r 12),
  regOp .SUB (r 12) (r 12) (r 13),
  .bitfield .W64 .UBFM (r 11) (r 11) 63 63,
  .bitfield .W64 .UBFM (r 12) (r 12) 63 63,
  regOp .ADD (r 10) (r 10) (r 11),
  movZ 14 0,
  regOp .SUB (r 14) (r 14) (r 11),
  regOp .SUB (r 14) (r 14) (r 12),
  .logicalShift .W64 .AND (r 10) (r 10) (r 14) .LSL 0,
  movZ 12 127,
  regOp .SUB (r 12) (r 12) (r 10),
  .bitfield .W64 .UBFM (r 12) (r 12) 63 63,
  .logicalShift .W64 .ORR (r 11) .xzr (r 12) .LSL 0,
  immOp .ADD 11 11 3,
  .logicalShift .W64 .ORR (r 14) .xzr (r 10) .LSL 0,
  immOp .SUB 14 14 1,
  .bitfield .W64 .UBFM (r 14) (r 14) 63 63,
  regOp .ADD (r 12) (r 12) (r 14),
  .bitfield .W64 .UBFM (r 12) (r 12) 57 56,
  .logicalShift .W64 .ORR (r 14) .xzr (r 10) .LSL 0,
  .bitfield .W64 .UBFM (r 14) (r 14) 8 63,
  immOp .SUB 14 14 1,
  .bitfield .W64 .UBFM (r 14) (r 14) 63 63,
  regOp .SUB (r 11) (r 11) (r 14),
  .logicalShift .W64 .ORR (r 14) .xzr (r 10) .LSL 0,
  .bitfield .W64 .UBFM (r 14) (r 14) 16 63,
  immOp .SUB 14 14 1,
  .bitfield .W64 .UBFM (r 14) (r 14) 63 63,
  regOp .SUB (r 11) (r 11) (r 14),
  .logicalShift .W64 .ORR (r 14) .xzr (r 10) .LSL 0,
  .bitfield .W64 .UBFM (r 14) (r 14) 24 63,
  immOp .SUB 14 14 1,
  .bitfield .W64 .UBFM (r 14) (r 14) 63 63,
  regOp .SUB (r 11) (r 11) (r 14),
  regOp .ADD (r 12) (r 12) (r 11),
  .bitfield .W64 .UBFM (r 12) (r 12) 8 7,
  .logicalShift .W64 .ORR (r 14) .xzr (r 11) .LSL 0,
  .bitfield .W64 .UBFM (r 14) (r 14) 61 60,
  movZ 13 56,
  regOp .SUB (r 13) (r 13) (r 14),
  .logicalShift .W64 .ORR (r 14) .xzr (r 10) .LSL 0,
  .dataProc2 .W64 .LSLV (r 14) (r 14) (r 13),
  .logicalShift .W64 .ORR (r 12) (r 12) (r 14) .LSL 0,
  immOp .ADD 11 11 1,
  regOp .ADD (r 11) (r 11) (r 11),
  storeWord 12 0,
  storeWord 11 8,
  storeWord 10 16,
  movZ 0 0,
  retInst]

def words : Preset → Array (BitVec 32)
  | .mainnet => lantern_trie_key.words0
  | .minimal => lantern_trie_key.words0

theorem decoded (p : Preset) (i : Fin 55) :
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
  size : e.textBytes = 220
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

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 55

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : State}
    (loaded : e.prog.CodeLoaded s.mem) {i : Fin 55}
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

theorem subRegStep (p : Program) (s : State) (d a b : Nat) :
    p.evalInst (regOp .SUB (r d) (r a) (r b)) s =
      (put s d (get s a - get s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, subResult]

theorem retStep (p : Program) (s : State) :
    p.evalInst retInst s = s.setPC (get s 30) := rfl

end Lantern.Proofs.ARM64.lantern_trie_key
