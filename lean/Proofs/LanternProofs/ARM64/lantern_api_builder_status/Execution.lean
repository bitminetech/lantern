import LanternReference.ApiBuilderStatus
import LanternModels.ARM64.lantern_api_builder_statusImage
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_api_builder_status

open Arm64 Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_api_builder_status
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev r := argReg
abbrev load (dst src : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r src) off)
abbrev withdraw : Instr := load 9 0 88
abbrev deposit : Instr := load 10 0 80
abbrev finalized : Instr := load 11 1 0
abbrev compareEpoch : Instr := .addSubShift .W64 .SUBS .xzr (r 10) (r 11) .LSL 0
abbrev markActive : Instr := .condSelect .W64 .CSINC (r 10) .xzr .xzr .CS
abbrev movZ (dst : Nat) (v : BitVec 16) : Instr := .moveWide .W64 .MOVZ (r dst) v 0
abbrev compareExit : Instr := .addSubImm .W64 .ADDS .xzr (r 9) 1 false
abbrev chooseStatus : Instr := .condSelect .W64 .CSEL (r 10) (r 10) (r 11) .EQ
abbrev publish : Instr := .str .X64 (r 10) (.Offset (r 2) 0)
abbrev returnInst : Instr := .ret (r 30)

def instrs : Array Instr := #[withdraw, deposit, finalized, compareEpoch, markActive,
  movZ 11 2, compareExit, chooseStatus, publish, movZ 0 0, returnInst]

private abbrev codeWords : Array (BitVec 32) := words0

theorem wordEncoding :
    codeWords.toList.flatMap Program.wordToBytesLE = bytes0.data.toList.map UInt8.toBitVec := by decide

theorem decodeWords (i : Fin 11) : decode codeWords[i.val]! = some instrs[i.val]! := by
  decide +revert

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
    | .bl d => some (s.pc + d)
    | .blr r => some (s.readReg64 r)
    | _ => none⟩

def program (e : Env) : Program := .ofWords e.base codeWords.toList

structure Match (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 44
  program : e.prog = program e
  event : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 11

theorem fetch {e : Env} (hm : Match e) {s : State}
    (hload : e.prog.CodeLoaded s.mem) {i : Fin 11}
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some instrs[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val, i.isLt⟩]
  have hi : i.val < codeWords.size := i.isLt
  simpa only [getElem!_pos codeWords i.val hi] using decodeWords i

abbrev put (s : State) (k : Nat) (v : BitVec 64) : State := s.writeReg64 (r k) v

theorem loadStep (p : Program) (s : State) (dst src : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (s.readReg64 (r src) + off) 8 = true) :
    p.evalInst (load dst src off) s =
      (put s dst (s.mem.read64 (s.readReg64 (r src) + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 src)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

theorem compareEpochStep (p : Program) (s : State) :
    p.evalInst compareEpoch s =
      (s.setPState (AddWithCarry64 (s.readReg64 (r 10)) (~~~s.readReg64 (r 11)) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64]

theorem activeFlag (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat ≤ x.toNat) := by
  change (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat)
  simp only [AddWithCarry64, ite_true]
  have hNot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by simp [BitVec.toNat_not]
  have hx := x.isLt
  have hy := y.isLt
  have hSum : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat =
      2 ^ 64 - y.toNat + x.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [hNot, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, hSum]
  by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega

theorem activeStep (p : Program) (s : State) :
    p.evalInst markActive s =
      (put s 10 (if ConditionHolds .CS s.pstate then 0 else 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execCondSelect, State.readReg, State.writeReg, State.readReg64]

theorem moveStep (p : Program) (s : State) (dst : Nat) (v : BitVec 16) :
    p.evalInst (movZ dst v) s = (put s dst (v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg]

theorem compareExitStep (p : Program) (s : State) :
    p.evalInst compareExit s =
      (s.setPState (AddWithCarry64 (s.readReg64 (r 9)) 1 false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.writeReg64]

theorem exitFlag (x : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x 1 false).2 = decide (x = -1) := by
  change ((AddWithCarry64 x 1 false).1 == 0#64) = _
  rw [addWithCarry64_false_res]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  bv_omega

theorem chooseStep (p : Program) (s : State) :
    p.evalInst chooseStatus s =
      (put s 10 (if ConditionHolds .EQ s.pstate then s.readReg64 (r 10)
        else s.readReg64 (r 11))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execCondSelect, State.readReg, State.writeReg, State.readReg64]

theorem publishStep (p : Program) (s : State) (hc : s.mem.canWrite (s.readReg64 (r 2)) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (s.readReg64 (r 2)) (s.readReg64 (r 10)))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]

theorem returnStep (p : Program) (s : State) :
    p.evalInst returnInst s = s.setPC (s.readReg64 (r 30)) := rfl

end Lantern.Proofs.ARM64.lantern_api_builder_status
