import LanternReference.CommitteeCacheInit
import LanternModels.ARM64.lantern_committee_cache_initImage
import LanternProofs.ARM64.lantern_committee_cache_size.Execution

namespace Lantern.Proofs.ARM64.lantern_committee_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64.lantern_committee_cache_init
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open lantern_committee_cache_size (r pushFrame setFrame loadCount loadLow loadHigh invertBase shiftLimit
  setFailure compareCount setSuccess popFrame returnInst mkEvent)

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

abbrev overflowBranch : Instr := .bCond .HI 68
abbrev computeSize : Instr := .addSubShift .W64 .ADD (r 11) (r 10) (r 9) .LSL 5
abbrev loadExtent : Instr := .ldr .W64 .X64 false (r 12) (.Offset (r 1) 0)
abbrev setSmall : Instr := .moveWide .W64 .MOVZ (r 0) 1 0
abbrev compareExtent : Instr := .addSubShift .W64 .SUBS .xzr (r 12) (r 11) .LSL 0
abbrev capacityBranch : Instr := .bCond .CC 48
abbrev storeCount : Instr := .str .X64 (r 9) (.Offset (r 1) 8)
abbrev storeNext : Instr := .str .X64 .xzr (.Offset (r 1) 16)
abbrev scaleCount : Instr := .bitfield .W64 .UBFM (r 10) (r 9) 61 60
abbrev entryStride : Instr := .addSubImm .W64 .ADD (r 10) (r 10) 152 false
abbrev entryCursor : Instr := .addSubImm .W64 .ADD (r 12) (r 1) 24 false
abbrev entryCount : Instr := .moveWide .W64 .MOVZ (r 11) 4 0
abbrev clearEntry : Instr := .str .X64 .xzr (.Offset (r 12) 0)
abbrev advanceEntry : Instr := .addSubShift .W64 .ADD (r 12) (r 12) (r 10) .LSL 0
abbrev decrease : Instr := .addSubImm .W64 .SUBS (r 11) (r 11) 1 false
abbrev nextEntry : Instr := .bCond .NE (-12)

def program (p : Preset) : List Instr :=
  [pushFrame, setFrame, loadCount, loadLow p, loadHigh p, invertBase, shiftLimit,
   setFailure, compareCount, overflowBranch, computeSize, loadExtent, setSmall,
   compareExtent, capacityBranch, storeCount, storeNext, scaleCount, entryStride,
   entryCursor, entryCount, clearEntry, advanceEntry, decrease, nextEntry,
   setSuccess, popFrame, returnInst]

theorem decoded (p : Preset) :
    (presetWords p).toList.map Arm64.decode = (program p).map some := by
  cases p <;> decide

theorem wordCount (p : Preset) : (presetWords p).size = 28 := by cases p <;> decide

def Match (e : Env) (p : Preset) (f : Fork) : Prop :=
  (∃ v ∈ variants, v.preset = p ∧ v.fork = some f ∧
    (if v.imageIdx = 0 then words0 else words1) = presetWords p) ∧
  e.entryOffset = 0 ∧ e.textBytes = 112 ∧
  e.prog = Arm64.Program.ofWords e.base (presetWords p).toList ∧ e.mkEvent = mkEvent

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset a.fork ∧ Admissible (argsList a) 32 (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Arm64.State
  admissible := admitted
  stack := stack
  exec := Exec
  returned := fun e final => Returned e final ∧
    final.readReg64 (r 30) = e.state.readReg64 (r 30) ∧ final.vregs = e.state.vregs ∧ final.fpsr = e.state.fpsr
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 40

theorem fetch {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) {s : Arm64.State}
    (hcode : e.prog.CodeLoaded s.mem) (k : Fin 28)
    (hpc : s.pc = e.base + addr (4 * k.val)) {i : Instr}
    (hi : (program p)[k.val]? = some i) : e.prog.fetchMem s.mem s.pc = some i := by
  have hp := hm.2.2.2.1
  rw [hp, hpc]
  rw [hp] at hcode
  have hstep := fetch_word_at e.base (presetWords p) s.mem hcode ⟨k.val, by rw [wordCount]; exact k.isLt⟩
  rw [hstep]
  have hx := congrArg (fun l : List (Option Instr) => l[k.val]?) (decoded p)
  have hix : k.val < (presetWords p).size := by rw [wordCount]; exact k.isLt
  have hg : (presetWords p)[k.val]? = some (presetWords p)[k.val] := getElem?_pos (presetWords p) k.val hix
  simp only [List.getElem?_map, Array.getElem?_toList, hg, hi, Option.map_some, Option.some.injEq] at hx
  exact hx

end Lantern.Proofs.ARM64.lantern_committee_cache_init
