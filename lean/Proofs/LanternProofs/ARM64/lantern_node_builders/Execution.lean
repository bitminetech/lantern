import LanternReference.NodeBuilders
import LanternModels.ARM64.lantern_node_buildersImage
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_node_builders

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_node_builders
open Lantern.Reference Lantern.Reference.NodeBuilders
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false

abbrev r := argReg
abbrev movz (reg : Nat) (v : BitVec 16) : Instr := .moveWide .W64 .MOVZ (r reg) v 0
abbrev movk (reg : Nat) (v : BitVec 16) : Instr := .moveWide .W64 .MOVK (r reg) v 16
abbrev addAddr : Instr := .addSubShift .W64 .ADD (r 16) (r 0) (r 16) .LSL 0
abbrev loadRef (reg : Nat) (off : BitVec 64) : Instr := .ldr .W64 .X64 false (r reg) (.Offset (r 16) off)
abbrev storePair : Instr := .stp .W64 (r 9) (r 10) (.Offset (r 1) 0)
abbrev storeStride : Instr := .str .X64 (r 9) (.Offset (r 1) 16)
abbrev iRet : Instr := .ret (r 30)

def words (p : Preset) (f : Fork) : Array (BitVec 32) :=
  if hasBuilders f then if p == .mainnet then words1 else words2 else words0

def imageBytes (p : Preset) (f : Fork) : ByteArray :=
  if hasBuilders f then if p == .mainnet then bytes1 else bytes2 else bytes0

def imageIndex (p : Preset) (f : Fork) : Nat :=
  if f == .gloas then if p == .mainnet then 1 else 2 else 0

theorem selectedVariant (p : Preset) (f : Fork) :
    (⟨none, p, some f, imageIndex p f⟩ : Variant) ∈ variants := by
  cases p <;> cases f <;> decide

def offsetPrefix (p : Preset) : List Instr :=
  if p == .mainnet then [movz 16 0xc4f8, movk 16 0x29] else [movz 16 0x2978]

def body : List Instr :=
  [addAddr, loadRef 9 0, loadRef 10 8, storePair, movz 9 96, storeStride, movz 0 0, iRet]

def instructions (p : Preset) (f : Fork) : Array Instr :=
  (if hasBuilders f then offsetPrefix p ++ body else [movz 0 66, iRet]).toArray

theorem encodingMatches (p : Preset) (f : Fork) :
    (words p f).toList.flatMap Program.wordToBytesLE =
      (imageBytes p f).data.toList.map UInt8.toBitVec := by
  cases p <;> cases f <;> decide

theorem wordsSize (p : Preset) (f : Fork) : (words p f).size = (instructions p f).size := by
  cases p <;> cases f <;> decide

theorem decodeWords (p : Preset) (f : Fork) (i : Fin (words p f).size) :
    decode (words p f)[i.val]! = some (instructions p f)[i.val]! := by
  cases p <;> cases f <;> decide +revert

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
    | .bl d => some (s.pc + d)
    | .blr reg => some (s.readReg64 reg)
    | _ => none⟩

def program (e : Env) (a : Args) : Program := .ofWords e.base (words a.preset a.fork).toList

structure Match (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 4 * (words a.preset a.fork).size
  program : e.prog = program e a
  event : e.mkEvent = event

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Match e a ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := (words a.preset a.fork).size

theorem fetch {e : Env} {a : Args} (hm : Match e a) {s : State}
    (hload : e.prog.CodeLoaded s.mem) (i : Fin (words a.preset a.fork).size)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (instructions a.preset a.fork)[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload i]
  have h := decodeWords a.preset a.fork i
  rw [getElem!_pos (words a.preset a.fork) i.val i.isLt] at h
  exact h

def put (s : State) (k : Nat) (v : BitVec 64) : State :=
  (s.writeReg64 (r k) v).advancePC

def putMem (s : State) (mem : Arm64.Memory) : State := (s.setMem mem).advancePC

theorem moveZero (p : Program) (s : State) (k : Nat) (v : BitVec 16) :
    p.evalInst (movz k v) s = put s k (v.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg, put]

theorem moveHigh (p : Program) (s : State) (low : s.readReg64 (r 16) = 0xc4f8) :
    p.evalInst (movk 16 0x29) s = put s 16 0x29c4f8 := by
  simp [Program.evalInst, execInstWithSvc, put, State.writeReg, State.readReg, low]
  try rfl

theorem addStep (p : Program) (s : State) :
    p.evalInst addAddr s = put s 16 (s.readReg64 (r 0) + s.readReg64 (r 16)) := by
  simp [Program.evalInst, execInstWithSvc, put, State.writeReg, State.readReg,
    shiftVal, shift64, evalAddSub, addWithCarry64_false_res]

theorem readStep (p : Program) (s : State) (reg : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (s.readReg64 (r 16) + off) 8 = true) :
    p.evalInst (loadRef reg off) s = put s reg (s.mem.read64 (s.readReg64 (r 16) + off)) := by
  change s.mem.canRead (s.readReg64 (.gpr 16#5) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, State.writeReg, hc, put]
  try rfl

theorem pairStep (p : Program) (s : State)
    (c₀ : s.mem.canWrite (s.readReg64 (r 1)) 8 = true)
    (c₁ : s.mem.canWrite (s.readReg64 (r 1) + 8) 8 = true) :
    p.evalInst storePair s =
      putMem s ((s.mem.write64 (s.readReg64 (r 1)) (s.readReg64 (r 9))).write64
        (s.readReg64 (r 1) + 8) (s.readReg64 (r 10))) := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true at c₀
  change s.mem.canWrite (s.readReg64 (.gpr 1#5) + 8#64) 8 = true at c₁
  simp [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, c₀, c₁, putMem]

theorem storeStep (p : Program) (s : State)
    (h : s.mem.canWrite (s.readReg64 (r 1) + 16) 8 = true) :
    p.evalInst storeStride s =
      putMem s (s.mem.write64 (s.readReg64 (r 1) + 16) (s.readReg64 (r 9))) := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5) + 16#64) 8 = true at h
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, h, putMem]

theorem retStep (p : Program) (s : State) :
    p.evalInst iRet s = s.setPC (s.readReg64 (r 30)) := rfl

end Lantern.Proofs.ARM64.lantern_node_builders
