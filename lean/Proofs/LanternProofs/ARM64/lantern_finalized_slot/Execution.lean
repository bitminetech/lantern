import LanternReference.FinalizedSlot
import LanternModels.ARM64.lantern_finalized_slotImage
import LanternProofs.ARM64.lantern_db_size.Execution
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_finalized_slot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_finalized_slot
open Lantern.Reference Lantern.Reference.FinalizedSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 4000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

abbrev r := argReg
abbrev put (s : State) (k : Nat) (v : BitVec 64) := s.writeReg64 (r k) v
abbrev load : Instr := .ldr .W64 .X64 false (r 2) (.Offset (r 0) 0)
abbrev scale (p : Preset) : Instr :=
  .bitfield .W64 .UBFM (r 3) (r 2) (64 - shift p) (63 - shift p)
abbrev limit (p : Preset) : Instr := .bitfield .W64 .UBFM (r 2) (r 2) (64 - shift p) 63
abbrev fits : Instr := .cbz .W64 false (r 2) 8
abbrev setMax : Instr := .moveWide .W64 .MOVN (r 3) 0 0
abbrev store : Instr := .str .X64 (r 3) (.Offset (r 1) 0)
abbrev setOK : Instr := lantern_db_size.movZ 0 0
abbrev retInst := lantern_db_size.retInst

def instrs (p : Preset) : Array Instr :=
  #[load, scale p, limit p, fits, setMax, store, setOK, retInst]

def imageWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def imageBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

theorem wordsSize (p : Preset) : (imageWords p).size = 8 := by cases p <;> decide

theorem byteEncoding (p : Preset) :
    (imageWords p).toList.flatMap Program.wordToBytesLE = (imageBytes p).data.toList.map UInt8.toBitVec := by
  cases p <;> decide

theorem decodeWords (p : Preset) (i : Fin 8) :
    decode (imageWords p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def variantIndex : Preset → Nat
  | .mainnet => 0
  | .minimal => 1

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
    | .bl d => some (s.pc + d)
    | .blr reg => some (s.readReg64 reg)
    | _ => none⟩

def program (e : Env) (p : Preset) : Program := .ofWords e.base (imageWords p).toList

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork.isSome ∧ v.imageIdx = variantIndex p
  offset : e.entryOffset = 0
  size : e.textBytes = 32
  program : e.prog = program e p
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

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : State}
    (hload : e.prog.CodeLoaded s.mem) {i : Fin 8}
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (instrs p)[i.val]! := by
  rw [hm.program] at hload ⊢
  have hidx : i.val < (imageWords p).size := by rw [wordsSize]; exact i.isLt
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val, hidx⟩]
  rw [← getElem!_pos (imageWords p) i.val hidx]
  exact decodeWords p i

theorem loadStep (p : Program) (s : State) (a : BitVec 64)
    (hx : s.readReg64 (r 0) = a) (h : s.mem.canRead a 8 = true) :
    p.evalInst load s = (put s 2 (s.mem.read64 a)).advancePC := by
  change s.readReg64 (.gpr 0#5) = a at hx
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Arm64.Memory.readSized, r, argReg, hx, h,
    State.writeReg, put]

theorem scaleStep (p : Program) (s : State) (preset : Preset) :
    p.evalInst (scale preset) s = (put s 3 (s.readReg64 (r 2) <<< shift preset)).advancePC := by
  have h (dst src : BitVec 64) :
      evalBitfield .W64 .UBFM dst src (64 - shift preset) (63 - shift preset) =
        src <<< shift preset := by cases preset <;> rfl
  simp only [Program.evalInst, scale, execInstWithSvc, execBitfield, h, State.writeReg, put]
  rfl

theorem limitStep (p : Program) (s : State) (preset : Preset) :
    p.evalInst (limit preset) s =
      (put s 2 (s.readReg64 (r 2) >>> (64 - shift preset))).advancePC := by
  have h (dst src : BitVec 64) :
      evalBitfield .W64 .UBFM dst src (64 - shift preset) 63 =
        src >>> (64 - shift preset) := by cases preset <;> rfl
  simp only [Program.evalInst, limit, execInstWithSvc, execBitfield, h, State.writeReg, put]
  rfl

theorem branchStep (p : Program) (s : State) :
    p.evalInst fits s =
      if s.readReg64 (r 2) = 0 then s.setPC (s.pc + 8) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]

theorem maxStep (p : Program) (s : State) :
    p.evalInst setMax s = (put s 3 (-1)).advancePC := rfl

theorem storeStep (p : Program) (s : State) (a v : BitVec 64)
    (hx1 : s.readReg64 (r 1) = a) (hx3 : s.readReg64 (r 3) = v)
    (h : s.mem.canWrite a 8 = true) :
    p.evalInst store s = (s.setMem (s.mem.write64 a v)).advancePC := by
  change s.readReg64 (.gpr 1#5) = a at hx1
  change s.readReg64 (.gpr 3#5) = v at hx3
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Arm64.Memory.writeSized, r, argReg, hx1, hx3, h]

end Lantern.Proofs.ARM64.lantern_finalized_slot
