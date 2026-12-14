import LanternReference.AllZero
import LanternModels.ARM64.lantern_all_zeroImage
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_all_zero

open Arm64 Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_all_zero
open Lantern.Reference Lantern.Reference.AllZero
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false

abbrev r := argReg
abbrev iLoad : Instr := .ldr .W64 .X64 false (r 1) (.Offset (r 1) 0)
abbrev iInit : Instr := .moveWide .W64 .MOVZ (r 10) 0 0
abbrev iTest : Instr := .cbz .W64 false (r 1) 20
abbrev iByte : Instr := .ldr .W32 .B8 false (r 9) (.PostIndex (r 0) 1)
abbrev iOr : Instr := .logicalShift .W64 .ORR (r 10) (r 10) (r 9) .LSL 0
abbrev iDec : Instr := .addSubImm .W64 .SUB (r 1) (r 1) 1 false
abbrev iBack : Instr := .b (-16)
abbrev iCmp : Instr := .addSubImm .W64 .SUBS .xzr (r 10) 0 false
abbrev iFlag : Instr := .condSelect .W64 .CSINC (r 10) .xzr .xzr .NE
abbrev iStore : Instr := .str .X64 (r 10) (.Offset (r 2) 0)
abbrev iClear : Instr := .moveWide .W64 .MOVZ (r 9) 0 0
abbrev iOK : Instr := .moveWide .W64 .MOVZ (r 0) 0 0
abbrev iRet : Instr := .ret (r 30)

def instructions : Array Instr :=
  #[iLoad, iInit, iTest, iByte, iOr, iDec, iBack, iCmp, iFlag, iStore, iClear, iOK, iRet]

theorem wordsSize : words0.size = 13 := by decide

theorem wordEncoding :
    words0.toList.flatMap Program.wordToBytesLE = bytes0.data.toList.map UInt8.toBitVec := by decide

theorem decodeWords (i : Fin 13) :
    decode words0[i.val]! = some instructions[i.val]! := by decide +revert

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
    | .bl d => some (s.pc + d)
    | .blr r => some (s.readReg64 r)
    | _ => none⟩

def program (e : Env) : Program := .ofWords e.base words0.toList

structure Match (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 52
  program : e.prog = program e
  event : e.mkEvent = event

abbrev Admit (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Match e ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := Admit
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state ∧ f.readReg64 (r 9) = 0
  samePublic := SamePublic

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat := 5 * count m a + 9

theorem fetch {e : Env} (hm : Match e) {s : State}
    (hload : e.prog.CodeLoaded s.mem) {i : Fin 13}
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some instructions[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val, by rw [wordsSize]; exact i.isLt⟩]
  rw [← getElem!_pos words0 i.val (by rw [wordsSize]; exact i.isLt)]
  exact decodeWords i

abbrev put (s : State) (k : Nat) (v : BitVec 64) : State := s.writeReg64 (r k) v

theorem load (p : Program) (s : State) (hc : s.mem.canRead (s.readReg64 (r 1)) 8 = true) :
    p.evalInst iLoad s = (put s 1 (s.mem.read64 (s.readReg64 (r 1)))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 1#5)) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, State.writeReg, hc]
  rfl

theorem moveZero (p : Program) (s : State) (k : Nat) :
    p.evalInst (.moveWide .W64 .MOVZ (r k) 0 0) s = (put s k 0).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg]

theorem test (p : Program) (s : State) :
    p.evalInst iTest s = s.setPC (s.pc + (if s.readReg64 (r 1) = 0#64 then 20 else 4)) := by
  by_cases hz : s.readReg64 (r 1) = 0#64
  · simp [Program.evalInst, execInstWithSvc, State.readReg, hz]
  · simp [Program.evalInst, execInstWithSvc, State.readReg, beq_false_of_ne hz, hz] <;> rfl

theorem loadByte (p : Program) (s : State) (hc : s.mem.canRead (s.readReg64 (r 0)) 1 = true) :
    p.evalInst iByte s =
      ((put s 0 (s.readReg64 (r 0) + 1)).writeReg .W32 (r 9)
        ((s.mem.read8 (s.readReg64 (r 0))).zeroExtend 64)).advancePC := by
  have hAligned : checkAddrSPAligned s (.PostIndex (r 0) 1) = true := rfl
  have hMode : evalAddrMode s (.PostIndex (r 0) 1) =
      (s.readReg64 (r 0), some (r 0, s.readReg64 (r 0) + 1)) := rfl
  simp only [Program.evalInst, execInstWithSvc, execLdr, hAligned, Bool.not_true,
    Bool.false_eq_true, ite_false, hMode, MemWidth.bytes, hc, Memory.readSized]

theorem accOr (p : Program) (s : State) :
    p.evalInst iOr s = (put s 10 (s.readReg64 (r 10) ||| s.readReg64 (r 9))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg]

theorem dec (p : Program) (s : State) :
    p.evalInst iDec s = (put s 1 (s.readReg64 (r 1) - 1#64)).advancePC := by
  have hsub (x : BitVec 64) : (AddWithCarry64 x (~~~1#64) true).1 = x - 1#64 := by
    simp only [AddWithCarry64, BitVec.truncate, BitVec.zeroExtend, ite_true]
    bv_omega
  simp only [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    Bool.false_eq_true, ite_false, ite_true, BitVec.zeroExtend, State.readReg, State.writeReg]
  change (put s 1 (AddWithCarry64 (s.readReg64 (r 1)) (~~~1#64) true).1).advancePC = _
  rw [hsub]

theorem back (p : Program) (s : State) :
    p.evalInst iBack s = s.setPC (s.pc + (-16)) := rfl

theorem compare (p : Program) (s : State) :
    p.evalInst iCmp s = (s.setPState (AddWithCarry64 (s.readReg64 (r 10)) (~~~0#64) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg, State.writeReg64]

theorem compareZero (v : BitVec 64) :
    (AddWithCarry64 v (~~~0#64) true).2.z = decide (v = 0) := by
  have hres : (AddWithCarry64 v (~~~0#64) true).1 = v := by
    simp only [AddWithCarry64, BitVec.truncate, BitVec.zeroExtend, ite_true]
    bv_omega
  change ((AddWithCarry64 v (~~~0#64) true).1 == 0#64) = _
  rw [hres]
  apply Bool.eq_iff_iff.mpr
  simp

theorem setFlag (p : Program) (s : State) :
    p.evalInst iFlag s = (put s 10 (if s.pstate.z then 1 else 0)).advancePC := by
  cases h : s.pstate.z <;>
    simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.readReg, State.readReg64, State.writeReg, h]

theorem store (p : Program) (s : State) (hc : s.mem.canWrite (s.readReg64 (r 2)) 8 = true) :
    p.evalInst iStore s = (s.setMem (s.mem.write64 (s.readReg64 (r 2)) (s.readReg64 (r 10)))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]

theorem ret (p : Program) (s : State) :
    p.evalInst iRet s = s.setPC (s.readReg64 (r 30)) := rfl

end Lantern.Proofs.ARM64.lantern_all_zero
