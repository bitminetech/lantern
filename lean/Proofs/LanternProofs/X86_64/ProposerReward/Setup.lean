import LanternProofs.X86_64.ProposerReward.Chunk

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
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

def firstName := "lantern_get_base_reward"

def firstTrace (e : Contract.Env) (l : Site) : Trace :=
  [(e.base + 0#64,i0),(e.base + 4#64,i4),(e.base + 8#64,i8),(e.base + 13#64,i13 (disp e l))]

def callAddr (e : Contract.Env) := rsp e - addr 32
theorem fsub (e : Contract.Env) : frame e - 8#64 = callAddr e := by
  unfold frame callAddr addr;bv_omega

structure Pre (e viewer : Contract.Env) (a : Args) (l : Site) (s : Cpu) : Prop where
  chunk : Chunk e viewer e.cpu s (firstTrace e l) [] [] [firstName]
  live : s.ms = none
  pc : s.rip = l.target
  df : s.flags.df = false
  sp : s.regs.get .rsp = callAddr e
  saved : Saved e s
  state : s.regs.get .rdi = addr a.state
  index : s.regs.get .rsi = addr a.index
  scratch : s.regs.get .rdx = addr a.scratch
  dest : s.regs.get .rcx = addr (tmp e)
  outside : Outside e s.mem
  out : s.mem.readSize .q (frame e) = addr a.out
  ret : s.mem.readSize .q (callAddr e) = e.base + 18#64
  caller : s.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)

theorem step_sub_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 24#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 24#64 = 24#64 := by decide
  have heq : X86.step i0 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 24#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - 24#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_add_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i47 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 24#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 24#64 = 24#64 := by decide
  have heq : X86.step i47 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 24#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + 24#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_lea_rcx_local (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i8 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rcx = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i8 s =
      (s.setReg .q .rcx (s.regs.get .rsp + 8#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

end Lantern.Proofs.X86_64.ProposerReward
