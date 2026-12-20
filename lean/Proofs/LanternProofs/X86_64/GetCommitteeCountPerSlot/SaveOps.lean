import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.StackOps

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

set_option linter.unusedSimpArgs false

theorem entrySlot (ha : Admitted e m a) : Snapshot e m e.cpu.mem.read 6 7 := by
  refine ⟨fun p _ => ha.entry.memory p,?_⟩
  intro j lo hi
  have : j = 6 := by omega
  subst j
  have pc : e.cpu.regs.get .rsp = addr (slot e 6) := returnTop ha
  change _ = (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)).toNat
  rw [pc,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (slotFit ha (by decide)),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]


theorem spsub (h : s.ms = none)
    (stepEq : t = step ⟨.bin .sub .q (.reg .rsp) (.imm 280),7⟩ s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp - 280 ∧
      ∀ k, k ≠ .rsp → t.regs.get k = s.regs.get k := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  subst t
  simp [X86.step,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact h | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem spadd (h : s.ms = none)
    (stepEq : t = step ⟨.bin .add .q (.reg .rsp) (.imm 280),7⟩ s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp + 280 ∧
      ∀ k, k ≠ .rsp → t.regs.get k = s.regs.get k := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  subst t
  simp [X86.step,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact h | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem allocate (ha : Admitted e m a) (h : Ready e 10 s) (sp : s.regs.get .rsp = addr (slot e 0)) :
    ∃ t, Ready e 17 t ∧ Segment e s t [entry e 10 i10] [] ∧ t.mem = s.mem ∧
      t.regs.get .rsp = addr (frame e) ∧ ∀ k, k ≠ .rsp → t.regs.get k = s.regs.get k := by
  generalize st : step i10 s = t
  obtain ⟨pc,live,df,mem,next,regs⟩ := spsub h.live st.symm
  have ptr : t.regs.get .rsp = addr (frame e) := by
    rw [next,sp,slot,Nat.mul_zero,Nat.add_zero,addr,addr,BitVec.ofNat_add];bv_omega
  refine ⟨t,⟨?_,live,df.trans h.df,frameDepth (j := 0) ha ptr (by decide),?_⟩,
    single ha h _ rfl (by cases e.pr <;> decide) ⟨rfl,rfl⟩ st.symm rfl,mem,ptr,regs⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [mem];exact h.stable


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
