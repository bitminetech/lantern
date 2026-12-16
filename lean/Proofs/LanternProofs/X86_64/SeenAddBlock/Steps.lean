import LanternProofs.X86_64.SeenAddBlock.Invoke

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

theorem step_sub_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 104#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 104#64 = 104#64 := by decide
  have heq : X86.step i0 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 104#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - 104#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_add_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i230 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 104#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 104#64 = 104#64 := by decide
  have heq : X86.step i230 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 104#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + 104#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem loadQ (s : Cpu) (reg : GPR) (disp : Val) (dst : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst false) (.mem { base := some reg, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get reg + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst false) (.mem { base := some reg, disp := disp }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get reg + disp))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem leaQ (s : Cpu) (dst : GPR) (k : Val) (hlive : s.ms = none) :
    let s' := X86.step ⟨.lea .q dst {base := some .rsp,disp := k},5⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get .rsp + k ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.lea .q dst {base := some .rsp,disp := k},5⟩ s =
      (s.setReg .q dst (s.regs.get .rsp + k)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem storeStride (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some .rsp, disp := 72 }) (.imm 48), 9⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp + 72#64) (48#64) 8 ∧
    s'.rip = s.rip + 9#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some .rsp, disp := 72 }) (.imm 48), 9⟩ s =
      (s.writeMem .q (s.regs.get .rsp + 72#64) (48#64)).setRip (s.rip + 9#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

theorem step_add_reg_mem_q (s : Cpu) (dst : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.mem ea), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_op .q dst false (.mem ea) (s := s) (len := len) (by simp [Live, hlive]) hlock
  dsimp only; rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q, Cpu.readOperand, Cpu.readMem]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]



theorem addTable (s : Cpu) (hlive : s.ms = none) :
    let t := X86.step i37 s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 3#64 ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rdi = s.regs.get .rdi + s.regs.get .rax ∧
    (∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp [i37,X86.step,hstop,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Flags.addResult,getReg_q,trunc_q,setReg_q_same,setReg_q_ne,Cpu.setFlags]
  refine ⟨hlive,rfl,?_⟩
  intro g hg;rw [setReg_q_ne _ _ _ _ hg]

end Lantern.Proofs.X86_64.SeenAddBlock
