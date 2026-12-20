import LanternProofs.X86_64.StorePrune.Basic

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Cpu} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem At.change (h : At e i s) (r : Ready e j t)
    (mem : t.mem = s.mem) (sp : t.regs.get .rsp = s.regs.get .rsp) : At e j t :=
  ⟨r,sp.trans h.sp,by unfold Secured;rw [mem];exact h.saved⟩


private theorem exec14 (live : s.ms = none) (ht : t = step i14 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rbx = s.regs.get .rdi) ∧ ∀ g, g ≠ .rbx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op14 (ha : Admitted e m a) (h : At e 14 s) :
    ∃ t, At e 17 t ∧ Segment e s t [entry e 14 i14] [] ∧
      t.regs.get .rbx = s.regs.get .rdi ∧ (∀ g, g ≠ .rbx → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i14 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec14 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i14 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec17 (live : s.ms = none) (ht : t = step i17 s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r12 = s.mem.readSize .q (s.regs.get .rbx + 272)) ∧ ∀ g, g ≠ .r12 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op17 (ha : Admitted e m a) (h : At e 17 s) (r : Read a p)
    (loc : s.regs.get .rbx + 272 = addr p) :
    ∃ t, At e 24 t ∧ Segment e s t [entry e 17 i17] [rd p 8] ∧
      t.regs.get .r12 = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .r12 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i17 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i17 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec17 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i17 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩

private theorem exec24 (live : s.ms = none) (ht : t = step i24 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = s.mem.readSize .q (s.regs.get .rsi)) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i24,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op24 (ha : Admitted e m a) (h : At e 24 s) (r : Read a p)
    (loc : s.regs.get .rsi = addr p) :
    ∃ t, At e 27 t ∧ Segment e s t [entry e 24 i24] [rd p 8] ∧
      t.regs.get .rax = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i24 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i24,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i24 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec24 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i24 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩

private theorem exec27 (live : s.ms = none) (ht : t = step i27 s) :
    t.rip = s.rip + addr 8 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rcx = s.regs.get .r12 * 8 + 1048600) ∧ ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i27,Cpu.setRip,live,Cpu.setReg,Value.writeView,Value.trunc,Regs.get_set_same,BitVec.zero_add,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  intro g hg; exact Regs.get_set_ne _ _ _ _ (Ne.symm hg)

theorem op27 (ha : Admitted e m a) (h : At e 27 s) :
    ∃ t, At e 35 t ∧ Segment e s t [entry e 27 i27] [] ∧
      t.regs.get .rcx = s.regs.get .r12 * 8 + 1048600 ∧ (∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i27 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec27 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i27 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec416 (live : s.ms = none) (ht : t = step i416 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = 1) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i416,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op416 (ha : Admitted e m a) (h : At e 416 s) :
    ∃ t, At e 421 t ∧ Segment e s t [entry e 416 i416] [] ∧
      t.regs.get .rax = 1 ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i416 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec416 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i416 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

end Lantern.Proofs.X86_64.StorePrune
