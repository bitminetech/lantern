import LanternProofs.DbLayout.Memory
import LanternModels.ARM64.lantern_db_layoutImage
import LanternProofs.ARM64.lantern_db_size.Execution
import LanternProofs.ARM64.lantern_committee_cache_size.Memory

namespace Lantern.Proofs.ARM64.lantern_db_layout

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_db_layout
open Lantern.Reference Lantern.Reference.DbLayout
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers

set_option linter.unusedSimpArgs false

abbrev r := argReg
abbrev loadRoom (off : BitVec 64) : Instr := .ldr .W64 .X64 false (r 9) (.Offset (r 0) off)
abbrev movZ := lantern_db_size.movZ
abbrev put := lantern_db_size.put
abbrev storePair (off : BitVec 64) : Instr := .stp .W64 (r 10) (r 9) (.Offset (r 1) off)
abbrev madd : Instr := .dataProc3 .W64 .MADD (r 10) (r 9) (r 11) (r 10)
abbrev retInst := lantern_db_size.retInst

def instrs : Array Instr := #[
  loadRoom 0, movZ 10 64, storePair 0, movZ 11 104, madd,
  loadRoom 8, storePair 16, movZ 0 0, retInst
]

theorem wordsSize : words0.size = 9 := by decide
theorem wordEncoding :
    words0.toList.flatMap Program.wordToBytesLE = bytes0.data.toList.map UInt8.toBitVec := by decide

theorem decodeWords (i : Fin 9) :
    decode words0[i.val]! = some instrs[i.val]! := by decide +revert

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
    | .bl d => some (s.pc + d)
    | .blr reg => some (s.readReg64 reg)
    | _ => none⟩

def program (e : Env) : Program := .ofWords e.base words0.toList

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = none ∧ v.imageIdx = 0
  offset : e.entryOffset = 0
  size : e.textBytes = 36
  program : e.prog = program e
  event : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m ∧
  (∀ p, Within a.db a.extent p → ¬image e p ∧ ¬stack e p ∧
    e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 9

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : State}
    (hload : e.prog.CodeLoaded s.mem) {i : Fin 9}
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some instrs[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val, by rw [wordsSize]; exact i.isLt⟩]
  rw [← getElem!_pos words0 i.val (by rw [wordsSize]; exact i.isLt)]
  exact decodeWords i

theorem pairStep (p : Program) (s : State) (off : BitVec 64)
    (h0 : s.mem.canWrite (s.readReg64 (r 1) + off) 8 = true)
    (h1 : s.mem.canWrite (s.readReg64 (r 1) + off + 8#64) 8 = true) :
    p.evalInst (storePair off) s =
      (s.setMem ((s.mem.write64 (s.readReg64 (r 1) + off) (s.readReg64 (r 10))).write64
        (s.readReg64 (r 1) + off + 8#64) (s.readReg64 (r 9)))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5) + off) 8 = true at h0
  change s.mem.canWrite (s.readReg64 (.gpr 1#5) + off + 8#64) 8 = true at h1
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode,
    AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, h0, h1]

theorem maddStep (p : Program) (s : State) :
    p.evalInst madd s =
      (put s 10 (s.readReg64 (r 9) * s.readReg64 (r 11) + s.readReg64 (r 10))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg64, BitVec.add_comm]

end Lantern.Proofs.ARM64.lantern_db_layout
