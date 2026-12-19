import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Frame

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



theorem exec149 (live : s.ms = none) (ht : t = step i149 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = Value.writeView .d (s.regs.get .rax) (Value.zext .b (s.mem.readSize .b (s.regs.get .rdi + 88))) ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i149,GetIndexForNewBuilder.log2SlotsPerEpoch,validatorsOffset,flagsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec153 (live : s.ms = none) (ht : t = step i153 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.flags.zf = (s.regs.get .rax == 0) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i153,GetIndexForNewBuilder.log2SlotsPerEpoch,validatorsOffset,flagsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl

theorem exec158 (live : s.ms = none) (ht : t = step i158 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rax = Value.writeView .d (s.regs.get .rax) (Value.zext .b (s.mem.readSize .b (s.regs.get .rsi))) ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i158,GetIndexForNewBuilder.log2SlotsPerEpoch,validatorsOffset,flagsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)
theorem exec161 (s : Cpu) (hlive : s.ms = none)
    (hk : (s.regs.get .rcx).toNat < 8) :
    let s' := X86.step i161 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = Value.trunc .d (Value.trunc .d (s.regs.get .rax) >>> (s.regs.get .rcx).toNat) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have h1 : (((s.regs.get .rcx &&& 255#64).setWidth 8)).toNat = (s.regs.get .rcx).toNat := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (255#64 : Val).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcnt : Flags.shiftCount .d ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = (s.regs.get .rcx).toNat := by
    simp only [Flags.shiftCount, Value.trunc, Size.mask]
    change (((s.regs.get .rcx &&& 255#64).setWidth 8)).toNat % 32 = (s.regs.get .rcx).toNat
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  by_cases hz : (s.regs.get .rcx).toNat = 0
  · have heq : X86.step i161 s =
        (s.setReg .d .rax
          (Value.trunc .d (s.regs.get .rax) >>> (s.regs.get .rcx).toNat)).setRip (s.rip + 2#64) := by
      simp only [X86.step, hstop, i161, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
        Cpu.getReg, Bool.false_eq_true, ite_false]
      rw [hcnt]
      simp [hz]
    rw [heq]
    refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
    · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Regs.get_set_same]
    · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]
  · have heq : X86.step i161 s =
        ((s.undefBit.2.undefBit.2.undefBit.2.setFlags
          (Flags.shiftFlags .shr .d (Value.trunc .d (s.regs.get .rax))
            (Value.trunc .d (s.regs.get .rax) >>> (s.regs.get .rcx).toNat)
            (s.regs.get .rcx).toNat s.undefBit.1 s.undefBit.2.undefBit.1
            s.undefBit.2.undefBit.2.undefBit.1 s.flags)).setReg .d .rax
          (Value.trunc .d (s.regs.get .rax) >>> (s.regs.get .rcx).toNat)).setRip
          (s.rip + 2#64) := by
      simp only [X86.step, hstop, i161, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
        Cpu.getReg, Bool.false_eq_true, ite_false]
      rw [hcnt]
      simp [hz, Cpu.undefBit, Cpu.setFlags]
    rw [heq]
    refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
    · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Regs.get_set_same]
    · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]
theorem exec163 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i163 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = Value.trunc .d (Value.trunc .d (s.regs.get .rax) &&& 1#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i163 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax &&& Value.trunc .d 1#64))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax &&& Value.trunc .d 1#64))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i163, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  have h1 : Value.trunc .d 1#64 = 1#64 := by decide
  rw [h1]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Cpu.getReg, Regs.get_set_same]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

theorem exec166 (live : s.ms = none) (ht : t = step i166 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.flags.zf = (s.regs.get .rax == 0) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i166,GetIndexForNewBuilder.log2SlotsPerEpoch,validatorsOffset,flagsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices
