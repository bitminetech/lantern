import LanternProofs.NodeSize.Arithmetic
import LanternModels.ARM64.lantern_node_sizeImage
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_node_size
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev r := argReg
abbrev load (dest : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dest) (.Offset (r 0) off)
abbrev movZ (dest : Nat) (v : BitVec 16) : Instr := .moveWide .W64 .MOVZ (r dest) v 0
abbrev lsr (dest src bits : Nat) : Instr := .bitfield .W64 .UBFM (r dest) (r src) bits 63
abbrev lsl (dest src bits : Nat) : Instr :=
  .bitfield .W64 .UBFM (r dest) (r src) (64 - bits) (63 - bits)
abbrev mask (dest src : Nat) : Instr := .logicalImm .W64 .AND (r dest) (r src) (-8)
abbrev multiplyHigh (dest x y : Nat) : Instr :=
  .dataProc3 .W64 .UMULH (r dest) (r x) (r y) .xzr
abbrev multiply (dest x y : Nat) : Instr :=
  .dataProc3 .W64 .MADD (r dest) (r x) (r y) .xzr
abbrev zeroBranch (nonzero : Bool) (x : Nat) (disp : BitVec 64) : Instr :=
  .cbz .W64 nonzero (r x) disp
abbrev testRoots : Instr := .logicalShift .W64 .ANDS .xzr (r 10) (r 11) .LSL 0
abbrev storeSize : Instr := .str .X64 (r 12) (.Offset (r 1) 0)
abbrev retInst : Instr := .ret (r 30)

def instrs : Array Instr := #[
  load 9 40, lsr 10 9 32, zeroBranch true 10 528, .addSubImm .W64 .ADD (r 9) (r 9) 95 false,
  mask 9 9, load 10 32, multiplyHigh 13 10 9, zeroBranch true 13 508,
  multiply 12 10 9, load 9 144, lsr 10 9 32, zeroBranch true 10 492,
  .addSubImm .W64 .ADD (r 9) (r 9) 39 false, mask 9 9, load 10 136, multiplyHigh 13 10 9,
  zeroBranch true 13 472, multiply 10 10 9, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 460,
  load 10 0, movZ 11 248, multiplyHigh 13 10 11, zeroBranch true 13 444,
  multiply 10 10 11, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 432, load 10 8,
  movZ 11 48, multiplyHigh 13 10 11, zeroBranch true 13 416, multiply 10 10 11,
  .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 404, load 10 16, movZ 11 96,
  multiplyHigh 13 10 11, zeroBranch true 13 388, multiply 10 10 11, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0,
  .bCond .CS 376, load 10 24, movZ 11 240, multiplyHigh 13 10 11,
  zeroBranch true 13 360, multiply 10 10 11, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 348,
  load 10 56, movZ 11 96, multiplyHigh 13 10 11, zeroBranch true 13 332,
  multiply 10 10 11, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 320, load 10 64,
  movZ 11 72, multiplyHigh 13 10 11, zeroBranch true 13 304, multiply 10 10 11,
  .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 292, load 10 96, movZ 11 720,
  multiplyHigh 13 10 11, zeroBranch true 13 276, multiply 10 10 11, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0,
  .bCond .CS 264, load 10 104, movZ 11 96, multiplyHigh 13 10 11,
  zeroBranch true 13 248, multiply 10 10 11, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 236,
  load 10 112, movZ 11 136, multiplyHigh 13 10 11, zeroBranch true 13 220,
  multiply 10 10 11, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 208, load 10 120,
  movZ 11 88, multiplyHigh 13 10 11, zeroBranch true 13 192, multiply 10 10 11,
  .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 180, load 10 128, movZ 11 280,
  multiplyHigh 13 10 11, zeroBranch true 13 164, multiply 10 10 11, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0,
  .bCond .CS 152, load 10 48, .addSubImm .W64 .ADDS (r 10) (r 10) 31 false, .bCond .CS 140,
  mask 10 10, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 128, load 10 72,
  .addSubImm .W64 .ADDS (r 10) (r 10) 31 false, .bCond .CS 116, mask 10 10, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0,
  .bCond .CS 104, load 10 88, zeroBranch false 10 96, .addSubImm .W64 .SUB (r 11) (r 10) 1 false,
  testRoots, .bCond .NE 84, lsr 11 10 61, zeroBranch true 11 76,
  lsl 10 10 3, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 64, load 10 80,
  movZ 11 104, multiplyHigh 13 10 11, zeroBranch true 13 48, multiply 10 10 11,
  .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 36, .addSubImm .W64 .ADDS (r 12) (r 12) 64 false, .bCond .CS 28,
  movZ 10 6272, .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0, .bCond .CS 16, storeSize,
  movZ 0 0, retInst, movZ 0 4, retInst
]

theorem wordsSize : words0.size = 136 := by decide
theorem wordEncoding :
    words0.toList.flatMap Program.wordToBytesLE = bytes0.data.toList.map UInt8.toBitVec := by decide

theorem decodeWords (i : Fin 136) :
    decode words0[i.val]! = some instrs[i.val]! := by decide +revert

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
    | .bl d => some (s.pc + d)
    | .blr r => some (s.readReg64 r)
    | _ => none⟩

def program (e : Env) : Program := .ofWords e.base words0.toList

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = none ∧ v.imageIdx = 0
  offset : e.entryOffset = 0
  size : e.textBytes = 544
  program : e.prog = program e
  event : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 136

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : State}
    (hload : e.prog.CodeLoaded s.mem) {i : Fin 136}
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some instrs[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val, by rw [wordsSize]; exact i.isLt⟩]
  rw [← getElem!_pos words0 i.val (by rw [wordsSize]; exact i.isLt)]
  exact decodeWords i

end Lantern.Proofs.ARM64.lantern_node_size
