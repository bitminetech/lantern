import LanternProofs.ARM64.lantern_app_store_slot.Execution
import LanternProofs.ARM64.lantern_metrics_observe.Registered
import LanternProofs.ARM64.BalanceChurn.Program
import LanternProofs.ARM64.lantern_node_eth1_check.Facts
import LanternProofs.AppMetObs
import LanternModels.ARM64.lantern_app_met_obsImage

namespace Lantern.ARM64.AppMetObs

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz setFp iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

abbrev stackBase (e : Env) := e.state.sp.toNat - 16
abbrev low (e : Env) := addr (stackBase e)

abbrev saveFirst : Instr := .stp .W64 (r 29) (r 30) (.PreIndex .sp (-16))
abbrev loadFirst : Instr := .ldp .W64 false (r 29) (r 30) (.PostIndex .sp 16)
open Lantern.Proofs.ARM64.lantern_metrics_observe (Relocated linkWords wordsLength)

def words (d : BitVec 26) := lantern_app_met_obs.words0.set! 2 (blWord d)
def instructions (d : BitVec 26) : List Instr :=
  [saveFirst,setFp,.bl ((d.signExtend 64) <<< 2),loadFirst,iRet]

private theorem transport {w v : BitVec 32} {x y : Instr}
    (hw : w = v) (hx : x = y) (h : decode v = some y) : decode w = some x := by
  subst v y;exact h

theorem decodeWords (d : BitVec 26) (i : Fin 5) :
    decode (words d)[i.val]! = some (instructions d)[i.val]! := by
  obtain ⟨i,h⟩ := i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact transport (v:=0xa9bf7bfd#32) (y:=saveFirst) rfl rfl (by decide)
  · exact transport (v:=0x910003fd#32) (y:=setFp) rfl rfl (by decide)
  · exact Lantern.Proofs.ARM64.BalanceChurn.decode_blWord d
  · exact transport (v:=0xa8c17bfd#32) (y:=loadFirst) rfl rfl (by decide)
  · exact transport (v:=0xd65f03c0#32) (y:=iRet) rfl rfl (by decide)

abbrev delta (e : Env) (a : Args) := callImm (e.base + 8) a.target
abbrev dest (e : Env) (a : Args) := ((delta e a).signExtend 64) <<< 2
abbrev ops (e : Env) (a : Args) := instructions (delta e a)
def program (e : Env) (a : Args) : Program := .ofWords e.base (words (delta e a)).toList

def fields (e : Env) (a : Args) : Relocated :=
  ⟨e.state.mem.read32 (a.target+24),e.state.mem.read32 (a.target+28),
    e.state.mem.read32 (a.target+44),e.state.mem.read32 (a.target+48)⟩
def subprog (e : Env) (a : Args) : Program := .ofWords a.target (linkWords (fields e a)).toList
def subimage (a : Args) := Within a.target.toNat 116
def nested (e : Env) (a : Args) (s : State) : Env :=
  { e with state := s, prog := subprog e a, base := a.target, textBytes := 116, stackBytes := 0,
           entryOffset := 0, mkEvent := fun i t => ⟨t.pc,t.sp,dataAccesses i t,none⟩ }

structure Match (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 20
  program : e.prog = program e a
  event : e.mkEvent = event
  placed : a.target.toNat + 116 ≤ 2^64
  reach : e.base + addr 8 + dest e a = a.target
  name : e.calleeName a.target = "lantern_metrics_observe"
  loaded : (subprog e a).CodeLoaded e.state.mem
  apart : ∀ q, subimage a q → ¬stack e q ∧ ¬Writable a q
  child : Lantern.Proofs.ARM64.lantern_metrics_observe.Match
    (nested e a e.state) a.plan (fields e a)

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Match e a ∧ Admissible (argsList a) 16 (Readable a) (Writable a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) := 128

theorem fetch {e : Env} {a : Args} (hm : Match e a) {s : State}
    (hload : e.prog.CodeLoaded s.mem) (i : Fin 5)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (ops e a)[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val,i.isLt⟩]
  have h := decodeWords (delta e a) i
  rw [getElem!_pos _ i.val i.isLt] at h
  exact h

end Lantern.ARM64.AppMetObs
