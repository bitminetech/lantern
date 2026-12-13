import LanternProofs.GenesisSize.Arithmetic
import LanternModels.ARM64.lantern_initialize_beacon_state_from_eth1_sizeImage
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_initialize_beacon_state_from_eth1_size
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.GenesisSize

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

abbrev r := argReg

def words : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def linkedBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

abbrev mov (d a : Nat) : Instr := .logicalShift .W64 .ORR (r d) .xzr (r a) .LSL 0
abbrev movZ (d : Nat) (c : BitVec 16) : Instr := .moveWide .W64 .MOVZ (r d) c 0
abbrev load (d a : Nat) (off : BitVec 64) : Instr := .ldr .W64 .X64 false (r d) (.Offset (r a) off)
abbrev adds (d a b : Nat) : Instr := .addSubShift .W64 .ADDS (r d) (r a) (r b) .LSL 0
abbrev bcs (off : BitVec 64) : Instr := .bCond .CS off

def setup (p : Preset) : List Instr :=
  [mov 20 1, mov 21 2] ++
    match p with
    | .mainnet => [movZ 24 0x01e8, .moveWide .W64 .MOVK (r 24) 0x0029 16]
    | .minimal => [movZ 24 0x1be8]

def saveFrame : List Instr :=
  [.stp .W64 (r 29) (r 30) (.PreIndex .sp (-112)),
   .addSubImm .W64 .ADD (r 29) .sp 0 false,
   .stp .W64 (r 19) (r 20) (.Offset .sp 16),
   .stp .W64 (r 21) (r 22) (.Offset .sp 32),
   .stp .W64 (r 23) (r 24) (.Offset .sp 48),
   .stp .W64 (r 25) (r 26) (.Offset .sp 64),
   .stp .W64 (r 27) (r 28) (.Offset .sp 80)]

def term (stride : BitVec 16) (highDisp sumDisp : BitVec 64) : List Instr :=
  [movZ 13 stride, .dataProc3 .W64 .UMULH (r 10) (r 9) (r 13) .xzr,
   .cbz .W64 true (r 10) highDisp, .dataProc3 .W64 .MADD (r 9) (r 9) (r 13) .xzr,
   adds 24 24 9, bcs sumDisp]

def restoreFrame : List Instr :=
  [.ldp .W64 false (r 27) (r 28) (.Offset .sp 80),
   .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48),
   .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16),
   .ldp .W64 false (r 29) (r 30) (.PostIndex .sp 112),
   .ret (r 30)]

/-- Decoded instructions for both production preset bodies. -/
def instructions (p : Preset) : Array Instr :=
  (saveFrame ++ setup p ++ [load 9 0 0, load 10 20 0, adds 9 9 10, bcs 124] ++
    term 136 112 100 ++ [load 9 20 8] ++ term 72 84 72 ++
    [load 9 20 48] ++ term 32 56 44 ++ [load 9 20 56] ++ term 848 28 16 ++
    [.str .X64 (r 24) (.Offset (r 21) 0), movZ 0 0, .b 8, movZ 0 4] ++ restoreFrame).toArray

theorem wordEncoding (p : Preset) :
    (words p).toList.flatMap Program.wordToBytesLE = (linkedBytes p).data.toList.map UInt8.toBitVec := by
  cases p <;> decide

theorem decodeWords (p : Preset) (i : Fin (words p).size) :
    decode (words p)[i.val]! = some (instructions p)[i.val]! := by
  cases p <;> decide +revert

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
    | .bl d => some (s.pc + d)
    | .blr t => some (s.readReg64 t)
    | _ => none⟩

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Match (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 4 * (words p).size
  program : e.prog = program e p
  event : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 112 (readable m a) (writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 53

theorem fetch {e : Env} {p : Preset}  (hm : Match e p) {s : State}
    (hload : e.prog.CodeLoaded s.mem) {i : Fin (words p).size}
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (instructions p)[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload i]
  rw [← getElem!_pos (words p) i.val i.isLt]
  exact decodeWords p i

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size
