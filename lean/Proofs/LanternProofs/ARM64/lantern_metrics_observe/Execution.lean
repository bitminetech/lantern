import LanternReference.MetricsObserve
import LanternModels.ARM64.lantern_metrics_observeImage
import LanternProofs.ARM64.Helpers
import LanternProofs.MetricsObserve.Linked

namespace Lantern.Proofs.ARM64.lantern_metrics_observe

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_metrics_observe
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.MetricsObserve.Linked

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev g := argReg
abbrev load64 (dst base : Nat) (off : BitVec 64 := 0) : Instr :=
  .ldr .W64 .X64 false (g dst) (.Offset (g base) off)
abbrev load32 (dst base : Nat) (off : BitVec 64 := 0) : Instr :=
  .ldr .W32 .W32 false (g dst) (.Offset (g base) off)
abbrev addImm (dst src : Nat) (k : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD (g dst) (g src) k false
abbrev addShift (dst lhs rhs amount : Nat) : Instr :=
  .addSubShift .W64 .ADD (g dst) (g lhs) (g rhs) .LSL amount
abbrev cmp (lhs rhs : Nat) : Instr :=
  .addSubShift .W64 .SUBS .xzr (g lhs) (g rhs) .LSL 0
abbrev clear (dst : Nat) : Instr := .moveWide .W64 .MOVZ (g dst) 0 0
abbrev pairLoad : Instr := .ldp .W64 false (g 9) (g 10) (.Offset (g 0) 0)
abbrev pairStore : Instr := .stp .W64 (g 9) (g 10) (.Offset (g 0) 0)
abbrev bucketMode : AddrMode := .RegOffset (g 9) (g 13) .UXTX 3
abbrev bucketLoad : Instr := .ldr .W64 .X64 false (g 10) bucketMode
abbrev bucketStore : Instr := .str .X64 (g 10) bucketMode

def adrpOffset (word : BitVec 32) : BitVec 64 :=
  (((word.extractLsb' 5 19) ++ (word.extractLsb' 29 2)).signExtend 64) <<< 12

def immLo (word : BitVec 32) : BitVec 12 := word.extractLsb' 10 12

structure Relocated where
  descriptorPage : BitVec 32
  descriptorLow : BitVec 32
  limitsPage : BitVec 32
  limitsLow : BitVec 32

def linkWords (p : Relocated) : Array (BitVec 32) :=
  (((words0.set! 6 p.descriptorPage).set! 7 p.descriptorLow).set! 11 p.limitsPage).set! 12 p.limitsLow

def instrs (p : Relocated) : Array Instr := #[
  load64 1 1, load64 2 2, pairLoad, addImm 9 9 1, addShift 10 10 2 0, pairStore,
  .adr true (g 9) (adrpOffset p.descriptorPage), addImm 9 9 (immLo p.descriptorLow), addShift 9 9 1 4,
  load32 10 9, load32 11 9 8,
  .adr true (g 12) (adrpOffset p.limitsPage), addImm 12 12 (immLo p.limitsLow), addShift 12 12 11 4,
  clear 13, cmp 13 10, .bCond .CS 28, load64 14 12, cmp 2 14, .bCond .LS 16,
  addImm 12 12 16, addImm 13 13 1, .b (-28),
  addImm 9 0 16, bucketLoad, addImm 10 10 1, bucketStore, clear 0, .ret (g 30)
]

def program (e : Env) (p : Relocated) : Program := .ofWords e.base (linkWords p).toList

structure Match (e : Env) (a : Args) (p : Relocated) : Prop where
  variant : ∃ v ∈ variants, v.preset = a.preset ∧ v.fork = none ∧ v.imageIdx = 0
  offset : e.entryOffset = 0
  size : e.textBytes = 116
  program : e.prog = program e p
  event : e.mkEvent = fun i s => ⟨s.pc, s.sp, dataAccesses i s, none⟩
  descriptorTarget : armAddress (e.base + 24) p.descriptorPage p.descriptorLow = addr a.descriptors
  limitsTarget : armAddress (e.base + 44) p.limitsPage p.limitsLow = addr a.limits
  descriptorPageDecode : decode p.descriptorPage = some (.adr true (g 9) (adrpOffset p.descriptorPage))
  descriptorLowDecode : decode p.descriptorLow = some (addImm 9 9 (immLo p.descriptorLow))
  limitsPageDecode : decode p.limitsPage = some (.adr true (g 12) (adrpOffset p.limitsPage))
  limitsLowDecode : decode p.limitsLow = some (addImm 12 12 (immLo p.limitsLow))
  readOnlyTables : ∀ q, Within a.descriptors descriptorBytes q ∨ Within a.limits limitsBytes q →
    e.state.mem.canWrite q 1 = false

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  (∃ p, Match e a p) ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 15 + 8 * 11 + 5 + 6

theorem encoding : words0.toList.flatMap Program.wordToBytesLE = bytes0.data.toList.map UInt8.toBitVec :=
  by decide

theorem wordsLength (p : Relocated) : (linkWords p).size = 29 := by
  simp [linkWords, words0]

theorem decodeWords {e : Env} {a : Args} {p : Relocated} (h : Match e a p)
    (i : Fin 29) : decode (linkWords p)[i.val]! = some (instrs p)[i.val]! := by
  obtain ⟨i, hi⟩ := i
  have staticIdx (j : Nat) (h₆ : 6 ≠ j) (h₇ : 7 ≠ j) (h₁₁ : 11 ≠ j) (h₁₂ : 12 ≠ j) :
      (linkWords p)[j]! = words0[j]! := by
    unfold linkWords
    rw [Array.getElem!_set!_ne _ _ _ _ h₁₂, Array.getElem!_set!_ne _ _ _ _ h₁₁,
      Array.getElem!_set!_ne _ _ _ _ h₇, Array.getElem!_set!_ne _ _ _ _ h₆]
  match i with
  | 0 => rw [staticIdx 0 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 1 => rw [staticIdx 1 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 2 => rw [staticIdx 2 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 3 => rw [staticIdx 3 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 4 => rw [staticIdx 4 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 5 => rw [staticIdx 5 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 6 => simpa [linkWords, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds, words0, instrs] using h.descriptorPageDecode
  | 7 => simpa [linkWords, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds, words0, instrs] using h.descriptorLowDecode
  | 8 => rw [staticIdx 8 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 9 => rw [staticIdx 9 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 10 => rw [staticIdx 10 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 11 => simpa [linkWords, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds, words0, instrs] using h.limitsPageDecode
  | 12 => simpa [linkWords, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds, words0, instrs] using h.limitsLowDecode
  | 13 => rw [staticIdx 13 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 14 => rw [staticIdx 14 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 15 => rw [staticIdx 15 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 16 => rw [staticIdx 16 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 17 => rw [staticIdx 17 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 18 => rw [staticIdx 18 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 19 => rw [staticIdx 19 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 20 => rw [staticIdx 20 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 21 => rw [staticIdx 21 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 22 => rw [staticIdx 22 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 23 => rw [staticIdx 23 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 24 => rw [staticIdx 24 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 25 => rw [staticIdx 25 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 26 => rw [staticIdx 26 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 27 => rw [staticIdx 27 (by decide) (by decide) (by decide) (by decide)]; rfl
  | 28 => rw [staticIdx 28 (by decide) (by decide) (by decide) (by decide)]; rfl
  | i + 29 => omega

theorem fetch {e : Env} {a : Args} {p : Relocated} (hm : Match e a p) {s : State}
    (hload : e.prog.CodeLoaded s.mem) {i : Fin 29}
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (instrs p)[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val, by rw [wordsLength]; exact i.isLt⟩]
  rw [← getElem!_pos (linkWords p) i.val (by rw [wordsLength]; exact i.isLt)]
  exact decodeWords hm i

end Lantern.Proofs.ARM64.lantern_metrics_observe
