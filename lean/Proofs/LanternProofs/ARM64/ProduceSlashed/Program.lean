import LanternProofs.ARM64.ProduceInSlashing
import LanternProofs.ARM64.lantern_node_eth1_check.Facts
import LanternProofs.ProduceSlashed
import LanternModels.ARM64.lantern_produce_slashedImage

namespace Lantern.ARM64.ProduceSlashed

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem stackBase low wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz saveFirst setFp savePair loadPair loadFirst iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

abbrev words := lantern_produce_slashed.words0.set! 25 0x94000017

abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
abbrev copyReg (dst src : Nat) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0
abbrev cmpK (v : BitVec 12) : Instr := .addSubImm .W64 .SUBS .xzr (r 9) v false

def instructions : List Instr := saves ++
  [copyReg 19 0, copyReg 20 1, field 21 2 0, copyReg 22 3, .cbz .W64 false (r 21) 92,
   field 9 20 0, cmpK 5, .bCond .NE 24, field 9 19 0, field 10 20 24,
   regOp .SUBS .xzr (r 10) (r 9), .bCond .EQ 72, .b 36, cmpK 6, .bCond .NE 28,
   copyReg 0 19, copyReg 1 20, copyReg 2 22, .bl 92, field 9 22 0, .cbz .W64 true (r 9) 36,
   field 10 20 8, immOp .ADD 10 10 23, .logicalImm .W64 .AND (r 10) (r 10) (-8),
   regOp .SUB (r 21) (r 21) (r 10), regOp .ADD (r 20) (r 20) (r 10), .b (-88),
   movz 9 0, .b 8, movz 9 1, .str .X64 (r 9) (.Offset (r 22) 0), movz 0 0] ++ restores

theorem decodeWords (i : Fin words.size) :
    decode words[i.val]! = some instructions[i.val]! := by decide +revert

def program (e : Env) (_ : Args) : Program := .ofWords e.base words.toList

def target (e : Env) := e.base + 192
def subprog (e : Env) : Program := .ofWords (target e) ProduceInSlashing.words.toList
def subimage (e : Env) := Within (target e).toNat 136

structure Match (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 4 * words.size
  program : e.prog = program e a
  event : e.mkEvent = event
  placed : e.base.toNat + 328 ≤ 2^64
  name : e.calleeName (target e) = "lantern_produce_in_slashing"
  loaded : (subprog e).CodeLoaded e.state.mem
  apart : ∀ q, subimage e q → ¬stack e q ∧ ¬Within a.out 8 q

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Match e a ∧ Admissible (argsList a) 96 (Readable a) (Within a.out 8) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := budget a

theorem fetch {e : Env} {a : Args} (hm : Match e a) {s : State}
    (hload : e.prog.CodeLoaded s.mem) (i : Fin words.size)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some instructions[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload i]
  have h := decodeWords i
  rw [getElem!_pos words i.val i.isLt] at h
  exact h

end Lantern.ARM64.ProduceSlashed
