import LanternProofs.ARM64.lantern_node_size.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.DbDiffer
import LanternModels.ARM64.lantern_db_differImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.DbDiffer

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 275000
set_option maxRecDepth 6144

abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 128

abbrev words := lantern_db_differ.words0

abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
abbrev octet (dst base : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r base) 0)
def publish : Instr := .str .X64 (r 13) (.Offset (r 3) 0)

abbrev cmp (a b : Nat) := regOp .SUBS .xzr (r a) (r b)
abbrev eor (a b : Nat) : Instr := .logicalShift .W64 .EOR (r a) (r a) (r b) .LSL 0
abbrev combine : Instr := .logicalShift .W64 .ORR (r 13) (r 13) (r 14) .LSL 0
abbrev testZero : Instr := .addSubImm .W64 .SUBS .xzr (r 13) 0 false
abbrev setNe : Instr := .condSelect .W64 .CSINC (r 13) .xzr .xzr .EQ

def instrs : Array Instr :=
  #[field 9 2 0, field 10 2 8, field 11 2 16, lsl 11 11 3,
    immOp .ADD 12 11 8, cmp 9 12, .bCond .CC 28,
    regOp .ADD (r 13) (r 1) (r 11), field 13 13 0,
    regOp .ADD (r 14) (r 0) (r 11), field 14 14 0, eor 13 14, .b 60,
    movZ 13 0, regOp .ADD (r 14) (r 1) (r 11), octet 14 14,
    cmp 11 9, .bCond .CS 16, regOp .ADD (r 15) (r 0) (r 11), octet 15 15,
    eor 14 15, combine, immOp .ADD 11 11 1, cmp 11 10, .bCond .CS 12,
    cmp 11 12, .bCond .CC (-48), testZero, setNe, publish, movZ 0 0, retInst]

theorem decoded (i : Fin 32) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 128
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

theorem fetch {e : Env} (h : Image e) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 32} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl

end Lantern.ARM64.DbDiffer
