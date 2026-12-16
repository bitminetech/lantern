import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.CheckpointBlock.Steps


namespace Lantern.Proofs.X86_64.CheckpointBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.CheckpointBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

/-! ## Per-instruction step lemmas -/

open ComputeStartSlotAtEpoch (shiftLimit log2SlotsPerEpoch)
def i6 (p : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (shiftLimit p))),4⟩
def i12 (p : Preset) : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))),4⟩

theorem step_f7 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step f7 s
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = s.regs.get .rdx ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step f7 s = (s.setReg .q .rax (s.getReg .q .rdx)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, f7, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_f24 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step f24 s
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rdx = s.regs.get .rsp ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step f24 s = (s.setReg .q .rdx (s.getReg .q .rsp)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, f24, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_i6 (p : Preset) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i6 p) s
    let n := shiftLimit p
    let res := s.regs.get .rax >>> n
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = (res == 0#64) ∧
    s'.regs.get .rax = res ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcnt : Flags.shiftCount .q (BitVec.ofNat 8 (shiftLimit p)) = shiftLimit p := by
    cases p <;> decide
  have hne0 : shiftLimit p ≠ 0 := by cases p <;> decide
  have hnot_ge : ¬(Size.q.bits ≤ shiftLimit p) := by cases p <;> decide
  have hne1 : shiftLimit p ≠ 1 := by cases p <;> decide
  have heq : X86.step (i6 p) s =
      let s1 := s.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.shiftFlags .shr .q (s.getReg .q .rax)
        ((Value.trunc .q (s.getReg .q .rax)) >>> shiftLimit p) (shiftLimit p)
        s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags)).setReg
        .q .rax ((Value.trunc .q (s.getReg .q .rax)) >>> shiftLimit p)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i6, Op.lockIllegal, hcnt, hne0, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.shiftFlags, Flags.fromResult]
    simp only [Value.isZero, trunc_q]
    rfl
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_i12 (p : Preset) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i12 p) s
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = s.regs.get .rdx <<< log2SlotsPerEpoch p ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcnt : Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) = log2SlotsPerEpoch p := by
    cases p <;> decide
  have hne0 : log2SlotsPerEpoch p ≠ 0 := by cases p <;> decide
  have heq : X86.step (i12 p) s =
      let s1 := s.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.shiftFlags .shl .q (s.getReg .q .rdx)
        ((Value.trunc .q (s.getReg .q .rdx)) <<< log2SlotsPerEpoch p) (log2SlotsPerEpoch p)
        s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags)).setReg
        .q .rdx ((Value.trunc .q (s.getReg .q .rdx)) <<< log2SlotsPerEpoch p)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i12, Op.lockIllegal, hcnt, hne0, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_f37 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step f37 s
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step f37 s = (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, f37, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

end Lantern.Proofs.X86_64.CheckpointBlock
