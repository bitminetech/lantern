import LanternProofs.X86_64.DbFindRoot.Resume

namespace Lantern.Proofs.X86_64.DbFindRoot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.DbFindRoot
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

open Lantern.Reference (Memory)
theorem step_mov_load_rcx (s : Cpu) (disp : Val) (dst : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rcx, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get .rcx + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rcx, disp := disp }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get .rcx + disp))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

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


theorem cmp (s : Cpu) (hlive : s.ms = none) :
    let t := X86.step i26 s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧ t.flags.df = s.flags.df ∧
    Cc.eval .e t.flags = decide (s.regs.get .rax = -1#64) ∧ t.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped,hlive]
  have eq : X86.step i26 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rax) (-1#64) s.flags)).setRip (s.rip+4#64) := by
    simp [i26,X86.step,hstop,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand]
  rw [eq]
  refine ⟨hlive,rfl,rfl,rfl,?_,rfl⟩
  simp only [Cpu.setRip_flags,Cpu.setFlags_flags,Cc.eval,Flags.sub,Flags.fromResult,
    Flags.subResult,Value.isZero,getReg_q,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

end Lantern.Proofs.X86_64.DbFindRoot
