import LanternProofs.ARM64.lantern_node_size.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeDbEnvelope
import LanternModels.ARM64.lantern_node_db_envelopeImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeDbEnvelope

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep multiply lowStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 275000
set_option maxRecDepth 6144

abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 26

abbrev words := lantern_node_db_envelope.words0

abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
def publish : Instr := .str .X64 (r 9) (.Offset (r 2) 0)
abbrev cmp (a b : Nat) := regOp .SUBS .xzr (r a) (r b)
abbrev combine (b : Nat) : Instr := .logicalShift .W64 .ORR (r 9) (r 9) (r b) .LSL 0

def instrs : Array Instr :=
  #[movZ 9 0,field 10 1 0,field 11 0 8,cmp 10 11,.bCond .CC 76,
    field 12 0 16,cmp 10 12,.bCond .CS 64,regOp .SUB (r 12) (r 10) (r 11),
    movZ 13 104,multiply 12 12 13,field 11 0 24,regOp .ADD (r 11) (r 0) (r 11),
    regOp .ADD (r 11) (r 11) (r 12),field 9 11 96,.cbz .W64 false (r 9) 32,
    immOp .SUB 9 9 1,lsr 10 10 13,lsl 10 10 44,combine 10,movZ 11 1,
    lsl 11 11 63,combine 11,publish,movZ 0 0,retInst]

theorem decoded (i : Fin 26) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 104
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 26} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl

end Lantern.ARM64.NodeDbEnvelope
