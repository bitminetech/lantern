import LanternReference.ApiPendingKind
import LanternModels.ARM64.lantern_api_pending_kindImage
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_node_pending.Execution

namespace Lantern.Proofs.ARM64.lantern_api_pending_kind

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_api_pending_kind
open Lantern.Reference Lantern.Reference.ApiPendingKind
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_pending (r movz loadAt put putMem moveZero readStep iRet retStep event)

set_option linter.unusedSimpArgs false

abbrev loadOp : Instr := loadAt 0 2 0
abbrev cmp (v : BitVec 12) : Instr := .addSubImm .W64 .SUBS .xzr (r 2) v false
abbrev adjust (v : BitVec 12) : Instr := .addSubImm .W64 .SUB (r 0) (r 2) v false
abbrev eqBranch : Instr := .bCond .EQ 20
abbrev hsBranch : Instr := .bCond .CS 8
abbrev store : Instr := .str .X64 (r 0) (.Offset (r 1) 0)

def instructions : Array Instr :=
  #[loadOp, movz 0 2, cmp 14, eqBranch, adjust 75, cmp 78, hsBranch,
    adjust 15, store, movz 0 0, iRet]

theorem encoding : words0.toList.flatMap Program.wordToBytesLE =
    bytes0.data.toList.map UInt8.toBitVec := by decide

theorem wordsSize : words0.size = 11 := by decide

theorem decodeWords (i : Fin words0.size) : decode words0[i.val]! = some instructions[i.val]! := by
  decide +revert

def program (e : Env) : Program := .ofWords e.base words0.toList

structure Match (e : Env) (preset : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = preset ∧ v.fork = none ∧ v.imageIdx = 0
  offset : e.entryOffset = 0
  size : e.textBytes = 44
  program : e.prog = program e
  event : e.mkEvent = event

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def floating (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floating f = floating e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 11

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : State}
    (hload : e.prog.CodeLoaded s.mem) (i : Fin words0.size)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some instructions[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload i]
  have h := decodeWords i
  rw [getElem!_pos words0 i.val i.isLt] at h
  exact h

def value (s : State) (reg : Nat) : BitVec 64 := s.readReg64 (r reg)

def cmpState (s : State) (v : BitVec 12) : State :=
  (s.setPState (evalAddSub .W64 .SUBS (value s 2) (v.zeroExtend 64) none).2.get!).advancePC

theorem compareStep (p : Program) (s : State) (v : BitVec 12) :
    p.evalInst (cmp v) s = cmpState s v := by
  have hz : ∀ x, s.writeReg .W64 .xzr x = s := fun _ => by simp [State.writeReg, State.writeReg64]
  simp [cmp, cmpState, Program.evalInst, execInstWithSvc, execAddSubImm, value,
    State.readReg, State.writeReg, hz, evalAddSub]
  rfl

theorem adjustStep (p : Program) (s : State) (v : BitVec 12) :
    p.evalInst (adjust v) s = put s 0
      (evalAddSub .W64 .SUB (value s 2) (v.zeroExtend 64) none).1 := by
  simp [adjust, Program.evalInst, execInstWithSvc, execAddSubImm, value, put,
    State.readReg, State.writeReg, evalAddSub]

theorem branchStep (p : Program) (s : State) (cc : CondCode) (d : BitVec 64) :
    p.evalInst (.bCond cc d) s =
      s.setPC (if ConditionHolds cc s.pstate then s.pc + d else s.pc + 4) := by
  cases h : ConditionHolds cc s.pstate <;>
    simp [Program.evalInst, execInstWithSvc, h, State.advancePC, State.setPC]

theorem storeStep (p : Program) (s : State) (h : s.mem.canWrite (value s 1) 8 = true) :
    p.evalInst store s = putMem s (s.mem.write64 (value s 1) (value s 0)) := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true at h
  simp [store, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, h, putMem, value]

def offsets : Kind → List Nat
  | .consolidations => [0, 1, 2, 3, 8, 9, 10]
  | .builderPayments | .builderWithdrawals => [0, 1, 2, 3, 4, 5, 6, 8, 9, 10]
  | .deposits | .partialWithdrawals => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def observe (e : Env) (i : Nat) (data : List DataAccess) : Event :=
  ⟨e.base + addr (4 * i), e.state.sp, data, none⟩

def eventAt (e : Env) (a : Args) (i : Nat) : Event :=
  observe e i (if i = 0 then [⟨false, addr a.op, 8⟩]
               else if i = 8 then [⟨true, addr a.out, 8⟩] else [])

def events (e : Env) (a : Args) (k : Kind) : List Event := (offsets k).map (eventAt e a)

end Lantern.Proofs.ARM64.lantern_api_pending_kind
