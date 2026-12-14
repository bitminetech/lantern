import LanternReference.NodeEth1Check
import LanternModels.ARM64.lantern_node_eth1_checkImage
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_node_eth1_check

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_node_eth1_check
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false

abbrev r := argReg
abbrev movz (reg : Nat) (v : BitVec 16) : Instr := .moveWide .W64 .MOVZ (r reg) v 0
abbrev movk (reg : Nat) (v : BitVec 16) : Instr := .moveWide .W64 .MOVK (r reg) v 16

abbrev x := r
abbrev iRet : Instr := .ret (r 30)
abbrev saveFirst : Instr := .stp .W64 (r 29) (r 30) (.PreIndex .sp (-96))
abbrev setFp : Instr := .addSubImm .W64 .ADD (r 29) .sp 0 false
abbrev savePair (reg offset : Nat) : Instr := .stp .W64 (r reg) (r (reg+1)) (.Offset .sp (addr offset))
abbrev loadPair (reg offset : Nat) : Instr := .ldp .W64 false (r reg) (r (reg+1)) (.Offset .sp (addr offset))
abbrev loadFirst : Instr := .ldp .W64 false (r 29) (r 30) (.PostIndex .sp 96)
abbrev offsetLoad (reg : Nat) : Instr :=
  .ldr .W64 .X64 false (r reg) (.RegOffset (r 0) (r 16) .UXTX 0)
abbrev directLoad (reg offset : Nat) : Instr :=
  .ldr .W64 .X64 false (r reg) (.Offset (r 0) (addr offset))
abbrev compare : Instr := .addSubShift .W64 .SUBS .xzr (r 9) (r 11) .LSL 0
abbrev choose : Instr := .condSelect .W64 .CSINC (r 10) .xzr .xzr .EQ
abbrev storePair : Instr := .stp .W64 (r 10) (r 9) (.Offset (r 1) 0)

def words (p : Preset) (f : Fork) : Array (BitVec 32) :=
  if p == .mainnet then
    if compares f then words1 else if deprecated f then words2 else words0
  else
    if compares f then words4 else if deprecated f then words5 else words3

def imageBytes (p : Preset) (f : Fork) : ByteArray :=
  if p == .mainnet then
    if compares f then bytes1 else if deprecated f then bytes2 else bytes0
  else
    if compares f then bytes4 else if deprecated f then bytes5 else bytes3

def imageIndex (p : Preset) (f : Fork) : Nat :=
  (if p == .mainnet then 0 else 3) + (if compares f then 1 else if deprecated f then 2 else 0)

theorem selectedVariant (p : Preset) (f : Fork) :
    (⟨none, p, some f, imageIndex p f⟩ : Variant) ∈ variants := by
  cases p <;> cases f <;> decide

def saves : List Instr := [saveFirst, setFp, savePair 19 16, savePair 21 32,
  savePair 23 48, savePair 25 64, savePair 27 80]

def restores : List Instr := [loadPair 27 80, loadPair 25 64, loadPair 23 48,
  loadPair 21 32, loadPair 19 16, loadFirst, iRet]

def readField (p : Preset) (reg offset : Nat) : List Instr :=
  if p == .mainnet then
    [movz 16 (BitVec.ofNat 16 offset), movk 16 (BitVec.ofNat 16 (offset / 65536)), offsetLoad reg]
  else [directLoad reg offset]

def indexInstructions (p : Preset) : List Instr := readField p 9 (indexOffset p) ++ [movz 10 1]
def flagInstructions (p : Preset) (f : Fork) : List Instr :=
  if compares f then readField p 11 (requestsOffset p) ++ [compare, choose]
  else if deprecated f then [movz 10 0] else []

def instructions (p : Preset) (f : Fork) : Array Instr :=
  (saves ++ indexInstructions p ++ flagInstructions p f ++ [storePair, movz 0 0] ++ restores).toArray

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
  ⟨s.pc, (match i with
    | .stp _ _ _ (.PreIndex .sp off) => s.sp + off
    | _ => s.sp), dataAccesses i s, match i with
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
  Match e a ∧ Admissible (argsList a) 96 (readable m a) (writable m a) e m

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

theorem step_stp_sp_pre {svc : Arm64.State → Arm64.State} (rt1 rt2 : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcw1 : s.mem.canWrite (s.sp + imm) 8 = true)
    (hcw2 : s.mem.canWrite (s.sp + imm + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.stp .W64 (.gpr rt1) (.gpr rt2) (.PreIndex .sp imm)) s =
      (((s.setMem ((s.mem.write64 (s.sp + imm) (s.readReg64 (.gpr rt1))).write64
        (s.sp + imm + 8#64) (s.readReg64 (.gpr rt2)))).writeReg64 .sp (s.sp + imm)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PreIndex .sp imm) = true := hsp
  have hev : Arm64.evalAddrMode s (.PreIndex .sp imm) = (s.sp + imm, some (.sp, s.sp + imm)) := rfl
  have hcw : (s.mem.canWrite (s.sp + imm) 8 && s.mem.canWrite (s.sp + imm + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

theorem step_stp_sp_off {svc : Arm64.State → Arm64.State} (rt1 rt2 : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcw1 : s.mem.canWrite (s.sp + off) 8 = true)
    (hcw2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt1))).write64
        (s.sp + off + 8#64) (s.readReg64 (.gpr rt2)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  have hcw : (s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

theorem step_ldp_sp_off {svc : Arm64.State → Arm64.State} (rt1 rt2 : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcr1 : s.mem.canRead (s.sp + off) 8 = true)
    (hcr2 : s.mem.canRead (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s =
      (((s.writeReg64 (.gpr rt1) (s.mem.read64 (s.sp + off))).writeReg64
        (.gpr rt2) (s.mem.read64 (s.sp + off + 8#64))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  have hcr : (s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8#64) 8) = true := by
    rw [hcr1, hcr2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, Bool.false_eq_true]
  rfl

theorem step_ldp_sp_post {svc : Arm64.State → Arm64.State} (rt1 rt2 : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcr1 : s.mem.canRead s.sp 8 = true)
    (hcr2 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.PostIndex .sp imm)) s =
      ((((s.writeReg64 .sp (s.sp + imm)).writeReg64 (.gpr rt1) (s.mem.read64 s.sp)).writeReg64
        (.gpr rt2) (s.mem.read64 (s.sp + 8#64))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex .sp imm) = true := hsp
  have hev : Arm64.evalAddrMode s (.PostIndex .sp imm) = (s.sp, some (.sp, s.sp + imm)) := rfl
  have hcr : (s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8#64) 8) = true := by
    rw [hcr1, hcr2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, Bool.false_eq_true]
  rfl

theorem step_add_imm_zero {svc : Arm64.State → Arm64.State} (rd rn : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.addSubImm .W64 .ADD rd rn 0#12 false) s =
      (s.writeReg64 rd (s.readReg64 rn)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg]


theorem moveHigh (p : Program) (s : State) (lo hi : BitVec 16)
    (low : s.readReg64 (r 16) = lo.zeroExtend 64) :
    p.evalInst (movk 16 hi) s = put s 16 (lo.zeroExtend 64 &&& 18446744069414649855#64 ||| (hi.zeroExtend 64 <<< 16)) := by
  simp [Program.evalInst, execInstWithSvc, put, State.writeReg, State.readReg, low]

theorem loadAt (p : Program) (s : State) (dest : Nat) (mode : AddrMode) (loc : BitVec 64)
    (hm : evalAddrMode s mode = (loc, none))
    (ha : checkAddrSPAligned s mode = true) (hr : s.mem.canRead loc 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (r dest) mode) s = put s dest (s.mem.read64 loc) := by
  simp [Program.evalInst, execInstWithSvc, execLdr, MemWidth.bytes, Memory.readSized,
    State.writeReg, hm, ha, hr, put]

theorem pairStep (p : Program) (s : State)
    (c₀ : s.mem.canWrite (s.readReg64 (r 1)) 8 = true)
    (c₁ : s.mem.canWrite (s.readReg64 (r 1) + 8) 8 = true) :
    p.evalInst storePair s =
      putMem s ((s.mem.write64 (s.readReg64 (r 1)) (s.readReg64 (r 10))).write64
        (s.readReg64 (r 1) + 8) (s.readReg64 (r 9))) := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true at c₀
  change s.mem.canWrite (s.readReg64 (.gpr 1#5) + 8#64) 8 = true at c₁
  simp [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, c₀, c₁, putMem]

theorem retStep (p : Program) (s : State) :
    p.evalInst iRet s = s.setPC (s.readReg64 (r 30)) := rfl

end Lantern.Proofs.ARM64.lantern_node_eth1_check
