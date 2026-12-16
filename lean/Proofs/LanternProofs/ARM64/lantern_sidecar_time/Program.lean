import LanternModels.ARM64.lantern_sidecar_timeImage
import LanternReference.SidecarTime
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_sidecar_time

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep addRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 30

open Lantern.Models.ARM64.lantern_sidecar_time
open Lantern.Proofs.ARM64.lantern_store_size (zeroBranch)

abbrev isel (d a b : Nat) (c : CondCode) : Instr :=
  .condSelect .W64 .CSEL (r d) (r a) (r b) c

def instrs : Array Instr :=
  #[.moveWide .W64 .MOVN (r 8) 0 0,
    load 9 0, load 10 8, .dataProc3 .W64 .MADD (r 11) (r 9) (r 10) .xzr,
    .dataProc3 .W64 .UMULH (r 12) (r 9) (r 10) .xzr, regOp .SUBS .xzr (r 12) .xzr,
    isel 11 11 8 .EQ, load 10 16, regOp .ADDS (r 11) (r 11) (r 10),
    isel 11 8 11 .CS, load 10 24, load 12 32, regOp .ADDS (r 10) (r 10) (r 12),
    isel 10 8 10 .CS, regOp .SUBS .xzr (r 10) (r 11),
    .condSelect .W64 .CSINC (r 13) .xzr .xzr .CS, load 10 40, load 11 48,
    .dataProc3 .W64 .MADD (r 12) (r 10) (r 11) .xzr,
    .dataProc3 .W64 .UMULH (r 10) (r 10) (r 11) .xzr,
    regOp .SUBS .xzr (r 10) .xzr, isel 12 12 8 .EQ, regOp .SUBS .xzr (r 12) (r 9),
    isel 12 8 12 .CC, regOp .SUBS .xzr (r 12) (r 8),
    .condSelect .W64 .CSINC (r 10) .xzr .xzr .EQ,
    .logicalShift .W64 .ORR (r 13) (r 13) (r 10) .LSL 0,
    .str .X64 (r 13) (.Offset (r 1) 0), movZ 0 0, retInst]

theorem decoded (i : Fin 30) : decode words0[i.val]! = some instrs[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base words0.toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 120
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 30} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some instrs[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < words0.size := i.isLt
  simpa only [getElem!_pos words0 i.val ix] using decoded i


end Lantern.ARM64.lantern_sidecar_time
