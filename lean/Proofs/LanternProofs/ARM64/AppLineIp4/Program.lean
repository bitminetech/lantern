import LanternProofs.ARM64.lantern_node_size.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppLineIp4
import LanternModels.ARM64.lantern_app_line_ip4Image
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.AppLineIp4

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 275000
set_option maxRecDepth 6144

abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 300

abbrev words := lantern_app_line_ip4.words0

abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
abbrev octet (dst base : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r base) 0)
def publish : Instr := .str .X64 (r 11) (.Offset (r 1) 0)

abbrev cmpN (a : Nat) (n : BitVec 12) := Instr.addSubImm .W64 .SUBS .xzr (r a) n false
abbrev divOp : Instr := .dataProc2 .W64 .UDIV (r 14) (r 9) (r 10)
abbrev remOp : Instr := .dataProc3 .W64 .MSUB (r 15) (r 14) (r 10) (r 9)
abbrev emitByte : Instr := .str .B8 (r 13) (.Offset (r 14) 8)
def instrs : Array Instr := #[
  field 11 1 0,movZ 10 10,movZ 12 0,regOp .ADD (r 13) (r 0) (r 12),
  octet 9 13,immOp .ADD 12 12 1,movZ 13 0,cmpN 12 4,.bCond .EQ 8,movZ 13 46,
  divOp,remOp,immOp .ADD 15 15 48,lsl 13 13 8,regOp .ADD (r 13) (r 13) (r 15),
  immOp .ADD 9 14 0,.cbz .W64 true (r 9) (-24),cmpN 11 512,.bCond .CS 32,
  regOp .ADD (r 14) (r 1) (r 11),emitByte,immOp .ADD 11 11 1,lsr 13 13 8,
  .cbz .W64 true (r 13) (-24),cmpN 12 4,.bCond .CC (-88),publish,movZ 0 0,retInst]

theorem decoded (i : Fin 29) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 116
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 29} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl

end Lantern.ARM64.AppLineIp4
