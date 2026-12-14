import LanternProofs.StoreSize.Arithmetic
import LanternModels.ARM64.lantern_store_sizeImage
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_store_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_store_size
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.StoreSize

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

abbrev r := argReg
abbrev loadValidators : Instr := .ldr .W64 .X64 false (r 9) (.Offset (r 0) 8)
abbrev shiftHigh : Instr := .bitfield .W64 .UBFM (r 10) (r 9) 59 63
abbrev highValidators : Instr := .cbz .W64 true (r 10) 56
abbrev shiftLow : Instr := .bitfield .W64 .UBFM (r 12) (r 9) 59 58
abbrev loadNodes : Instr := .ldr .W64 .X64 false (r 10) (.Offset (r 0) 0)
abbrev movZ (k : Nat) (v : BitVec 16) : Instr := .moveWide .W64 .MOVZ (r k) v 0
abbrev loadStride (p : Preset) : Instr := movZ 11 (BitVec.ofNat 16 (nodeStride p))
abbrev mulHigh : Instr := .dataProc3 .W64 .UMULH (r 13) (r 10) (r 11) .xzr
abbrev highNodes : Instr := .cbz .W64 true (r 13) 36
abbrev mulLow : Instr := .dataProc3 .W64 .MADD (r 10) (r 10) (r 11) .xzr
abbrev addParts : Instr := .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0
abbrev highParts : Instr := .bCond .CS 24
abbrev addFixed : Instr := .addSubImm .W64 .ADDS (r 12) (r 12) 2224 false
abbrev highFixed : Instr := .bCond .CS 16
abbrev storeSize : Instr := .str .X64 (r 12) (.Offset (r 1) 0)
abbrev retInst : Instr := .ret (r 30)

def instrs (p : Preset) : Array Instr := #[
  loadValidators, shiftHigh, highValidators, shiftLow,
  loadNodes, loadStride p, mulHigh, highNodes, mulLow, addParts, highParts, addFixed, highFixed,
  storeSize, movZ 0 0, retInst, movZ 0 4, retInst
]

def words : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def rawImage : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

theorem wordsSize (p : Preset) : (words p).size = 18 := by cases p <;> decide
theorem wordEncoding (p : Preset) :
    (words p).toList.flatMap Program.wordToBytesLE = (rawImage p).data.toList.map UInt8.toBitVec := by cases p <;> decide

theorem decodeWords (p : Preset) (i : Fin 18) :
    decode (words p)[i.val]! = some (instrs p)[i.val]! := by cases p <;> decide +revert

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
    | .bl d => some (s.pc + d)
    | .blr r => some (s.readReg64 r)
    | _ => none⟩

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = none ∧ v.imageIdx = (if p = .mainnet then 0 else 1)
  offset : e.entryOffset = 0
  size : e.textBytes = 72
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

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 16

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : State}
    (hload : e.prog.CodeLoaded s.mem) {i : Fin 18}
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (instrs p)[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val, by rw [wordsSize]; exact i.isLt⟩]
  rw [← getElem!_pos (words p) i.val (by rw [wordsSize]; exact i.isLt)]
  exact decodeWords p i

abbrev put (s : State) (k : Nat) (v : BitVec 64) : State := s.writeReg .W64 (r k) v

theorem loadStep (p : Program) (s : State) (dst : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (s.readReg64 (r 0) + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (r dst) (.Offset (r 0) off)) s =
      (put s dst (s.mem.read64 (s.readReg64 (r 0) + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

theorem zeroBranch (p : Program) (s : State) (nz : Bool) (reg : Nat) (disp : BitVec 64)
    (take : Bool) (hc : ((s.readReg64 (r reg) != 0) == nz) = take) :
    p.evalInst (.cbz .W64 nz (r reg) disp) s =
      s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> cases nz <;> simp_all [Program.evalInst, execInstWithSvc,
    State.readReg, State.advancePC, State.setPC, beq_iff_eq, bne_iff_ne]

theorem condBranch (p : Program) (s : State) (cc : CondCode) (disp : BitVec 64)
    (take : Bool) (hc : ConditionHolds cc s.pstate = take) :
    p.evalInst (.bCond cc disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, hc]

theorem shiftHighStep (p : Program) (s : State) :
    p.evalInst shiftHigh s = (put s 10 (s.readReg64 (r 9) >>> 59)).advancePC := by
  have h (a b : BitVec 64) : evalBitfield .W64 .UBFM a b 59 63 = b >>> 59 := by
    simp [evalBitfield, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]
  simp [Program.evalInst, execInstWithSvc, State.readReg, h]

theorem shiftLowStep (p : Program) (s : State) :
    p.evalInst shiftLow s = (put s 12 (s.readReg64 (r 9) <<< 5)).advancePC := by
  have h (a b : BitVec 64) : evalBitfield .W64 .UBFM a b 59 58 = b <<< 5 := by
    simp [evalBitfield, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]
  simp [Program.evalInst, execInstWithSvc, State.readReg, h]

theorem moveStep (p : Program) (s : State) (reg : Nat) (v : BitVec 16) :
    p.evalInst (movZ reg v) s = (put s reg (v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc]

theorem highStep (p : Program) (s : State) :
    p.evalInst mulHigh s = (put s 13
      ((((s.readReg64 (r 10)).zeroExtend 128 * (s.readReg64 (r 11)).zeroExtend 128) >>> 64).truncate 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc]

theorem lowStep (p : Program) (s : State) :
    p.evalInst mulLow s = (put s 10 (s.readReg64 (r 10) * s.readReg64 (r 11))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg64]

theorem addPartsStep (p : Program) (s : State) :
    p.evalInst addParts s =
      ((put s 12 (s.readReg64 (r 12) + s.readReg64 (r 10))).setPState
        (AddWithCarry64 (s.readReg64 (r 12)) (s.readReg64 (r 10)) false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, evalAddSub, addWithCarry64_false_res]

theorem addFixedStep (p : Program) (s : State) :
    p.evalInst addFixed s =
      ((put s 12 (s.readReg64 (r 12) + 2224)).setPState
        (AddWithCarry64 (s.readReg64 (r 12)) 2224 false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, evalAddSub, addWithCarry64_false_res]

theorem storeStep (p : Program) (s : State) (hc : s.mem.canWrite (s.readReg64 (r 1)) 8 = true) :
    p.evalInst storeSize s = (s.setMem (s.mem.write64 (s.readReg64 (r 1)) (s.readReg64 (r 12)))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]

theorem retStep (p : Program) (s : State) :
    p.evalInst retInst s = s.setPC (s.readReg64 (r 30)) := rfl

end Lantern.Proofs.ARM64.lantern_store_size
