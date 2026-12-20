import LanternProofs.X86_64.StorePrune.Prepare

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

theorem exec79 (live : s.ms = none) (ht : t = step i79 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .e t.flags = true ↔
        s.regs.get .r13 = 0) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i79,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  exact live


theorem op79 (ha : Admitted e m a) (h : At e 79 s)
    (flag : Prop) [Decidable flag] (test : (s.regs.get .r13 = 0) ↔ flag) :
    ∃ t, At e (if flag then 396 else 88) t ∧
      Segment e s t [entry e 79 i79,entry e 82 i82] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  generalize eq : step i79 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec79 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i79 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[]) rfl
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .e (308) (n:=6) (j:=396)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

private theorem exec396 (live : s.ms = none) (ht : t = step i396 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = 33) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i396,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op396 (ha : Admitted e m a) (h : At e 396 s) :
    ∃ t, At e 401 t ∧ Segment e s t [entry e 396 i396] [] ∧
      t.regs.get .rax = 33 ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i396 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec396 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i396 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec139 (live : s.ms = none) (ht : t = step i139 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r15 = 0) ∧ ∀ g, g ≠ .r15 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i139,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.xor_self]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op139 (ha : Admitted e m a) (h : At e 139 s) :
    ∃ t, At e 142 t ∧ Segment e s t [entry e 139 i139] [] ∧
      t.regs.get .r15 = 0 ∧ (∀ g, g ≠ .r15 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i139 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec139 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i139 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec142 (live : s.ms = none) (ht : t = step i142 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r8 = 0) ∧ ∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i142,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.xor_self]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op142 (ha : Admitted e m a) (h : At e 142 s) :
    ∃ t, At e 145 t ∧ Segment e s t [entry e 142 i142] [] ∧
      t.regs.get .r8 = 0 ∧ (∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i142 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec142 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i142 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

end Lantern.Proofs.X86_64.StorePrune
