import LanternReference.NodePending
import LanternModels.ARM64.lantern_node_pendingImage
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_node_pending

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_node_pending
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false

abbrev r := argReg
abbrev movz (reg : Nat) (v : BitVec 16) : Instr := .moveWide .W64 .MOVZ (r reg) v 0
abbrev movk (reg : Nat) (v : BitVec 16) : Instr := .moveWide .W64 .MOVK (r reg) v 16
abbrev addAddr : Instr := .addSubShift .W64 .ADD (r 16) (r 0) (r 9) .LSL 0
abbrev loadAt (base reg : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r reg) (.Offset (r base) off)
abbrev kindLoad : Instr := loadAt 1 1 0
abbrev storePair : Instr := .stp .W64 (r 9) (r 10) (.Offset (r 2) 0)
abbrev storeStride : Instr := .str .X64 (r 11) (.Offset (r 2) 16)
abbrev iRet : Instr := .ret (r 30)

def active (f : Fork) : Bool := available f .deposits
def imageIndex (p : Preset) (f : Fork) : Nat :=
  if active f then if p == .mainnet then (if f == .gloas then 2 else 1)
    else (if f == .gloas then 4 else 3) else 0

def words (p : Preset) (f : Fork) : Array (BitVec 32) :=
  if active f then if p == .mainnet then (if f == .gloas then words2 else words1)
    else (if f == .gloas then words4 else words3) else words0

def imageBytes (p : Preset) (f : Fork) : ByteArray :=
  if active f then if p == .mainnet then (if f == .gloas then bytes2 else bytes1)
    else (if f == .gloas then bytes4 else bytes3) else bytes0

theorem selectedVariant (p : Preset) (f : Fork) :
    (⟨none, p, some f, imageIndex p f⟩ : Variant) ∈ variants := by
  cases p <;> cases f <;> decide

def kinds (f : Fork) : List Kind :=
  ([.deposits, .partialWithdrawals, .consolidations, .builderPayments, .builderWithdrawals] :
    List Kind).filter (available f)

def absentIndex (f : Fork) : Nat := 2 * (kinds f).length
def fieldWords (p : Preset) : Nat := if p == .mainnet then 2 else 1
def caseIndex (p : Preset) (f : Fork) (k : Kind) : Nat :=
  absentIndex f + 2 + (fieldWords p + 2) * k.number +
    (if k = .builderWithdrawals then 1 else 0)
def descIndex (p : Preset) (f : Fork) : Nat :=
  (if f == .gloas then caseIndex p f .builderWithdrawals else caseIndex p f .consolidations)
    + fieldWords p + 1
def storeIndex (p : Preset) (f : Fork) : Nat := descIndex p f + 3
def compareIndex (k : Kind) : Nat := 2 * k.number
def branchIndex (k : Kind) : Nat := compareIndex k + 1

def compare (k : Kind) : Instr := .addSubImm .W64 .SUBS .xzr (r 1) (BitVec.ofNat 12 k.number) false

def branchDisp (i j : Nat) : BitVec 64 := addr (4 * (j - i))

def branch (p : Preset) (f : Fork) (k : Kind) : Instr :=
  let d := branchDisp (branchIndex k) (caseIndex p f k)
  if k = .deposits then .cbz .W64 false (r 1) d else .bCond .EQ d

def jump (i j : Nat) : Instr := .b (branchDisp i j)

def absent : List Instr := [movz 0 (BitVec.ofNat 16 noStateAnswer), iRet]

def caseCode (p : Preset) (f : Fork) (k : Kind) : List Instr :=
  let fieldOffset := field p f k
  let first := [movz 9 (BitVec.ofNat 16 fieldOffset)] ++
    (if p == .mainnet then [movk 9 (BitVec.ofNat 16 (fieldOffset / 65536))] else [])
  let strideOp := movz 11 (BitVec.ofNat 16 (stride k))
  let next := caseIndex p f k + fieldWords p
  first ++ if k = .builderPayments then
      [movz 10 (BitVec.ofNat 16 (paymentCount p)), strideOp, jump (next + 2) (storeIndex p f)]
    else [strideOp] ++ (if k = .builderWithdrawals ∨ (k = .consolidations ∧ f ≠ .gloas) then []
      else [jump (next + 1) (descIndex p f)])

def instructions (p : Preset) (f : Fork) : Array Instr :=
  (absent |> fun no =>
    if active f then
      [kindLoad, branch p f .deposits] ++ ((kinds f).drop 1).flatMap (fun k => [compare k, branch p f k]) ++
        no ++ (kinds f).flatMap (caseCode p f) ++ [addAddr, loadAt 16 9 0, loadAt 16 10 8] ++
        [storePair, storeStride, movz 0 0, iRet]
    else no).toArray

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

theorem moveHigh (p : Program) (s : State) (k : Nat) (v : BitVec 16) :
    p.evalInst (movk k v) s =
      put s k ((s.readReg64 (r k) &&& 0xffffffff0000ffff) ||| (v.zeroExtend 64 <<< 16)) := by
  simp [Program.evalInst, execInstWithSvc, put, State.writeReg, State.readReg]
  try rfl

theorem addStep (p : Program) (s : State) :
    p.evalInst addAddr s = put s 16 (s.readReg64 (r 0) + s.readReg64 (r 9)) := by
  simp [Program.evalInst, execInstWithSvc, put, State.writeReg, State.readReg,
    shiftVal, shift64, evalAddSub, addWithCarry64_false_res]

theorem readStep (p : Program) (s : State) (base reg : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (s.readReg64 (r base) + off) 8 = true) :
    p.evalInst (loadAt base reg off) s = put s reg (s.mem.read64 (s.readReg64 (r base) + off)) := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, State.writeReg, hc, put]

theorem pairStep (p : Program) (s : State)
    (c₀ : s.mem.canWrite (s.readReg64 (r 2)) 8 = true)
    (c₁ : s.mem.canWrite (s.readReg64 (r 2) + 8) 8 = true) :
    p.evalInst storePair s =
      putMem s ((s.mem.write64 (s.readReg64 (r 2)) (s.readReg64 (r 9))).write64
        (s.readReg64 (r 2) + 8) (s.readReg64 (r 10))) := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true at c₀
  change s.mem.canWrite (s.readReg64 (.gpr 2#5) + 8#64) 8 = true at c₁
  simp [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, c₀, c₁, putMem]

theorem storeStep (p : Program) (s : State)
    (h : s.mem.canWrite (s.readReg64 (r 2) + 16) 8 = true) :
    p.evalInst storeStride s =
      putMem s (s.mem.write64 (s.readReg64 (r 2) + 16) (s.readReg64 (r 11))) := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5) + 16#64) 8 = true at h
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, h, putMem]

theorem retStep (p : Program) (s : State) :
    p.evalInst iRet s = s.setPC (s.readReg64 (r 30)) := rfl

end Lantern.Proofs.ARM64.lantern_node_pending
