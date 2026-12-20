import LanternProofs.X86_64.StorePrune.Scan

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

theorem exec145 (live : s.ms = none) (ht : t = step i145 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .ae t.flags = true ↔
        (s.regs.get .r12).toNat ≤ (s.regs.get .r15).toNat) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i145,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  simpa [live,Nat.not_lt]


theorem op145 (ha : Admitted e m a) (h : At e 145 s)
    (flag : Prop) [Decidable flag] (test : ((s.regs.get .r12).toNat ≤ (s.regs.get .r15).toNat) ↔ flag) :
    ∃ t, At e (if flag then 213 else 150) t ∧
      Segment e s t [entry e 145 i145,entry e 148 i148] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  generalize eq : step i145 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec145 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i145 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[]) rfl
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .ae (63) (n:=2) (j:=213)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩
theorem exec216 (live : s.ms = none) (ht : t = step i216 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .ae t.flags = true ↔
        (s.regs.get .r12).toNat ≤ (s.regs.get .r15).toNat) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i216,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  simpa [live,Nat.not_lt]


theorem op216 (ha : Admitted e m a) (h : At e 216 s)
    (flag : Prop) [Decidable flag] (test : ((s.regs.get .r12).toNat ≤ (s.regs.get .r15).toNat) ↔ flag) :
    ∃ t, At e (if flag then 323 else 221) t ∧
      Segment e s t [entry e 216 i216,entry e 219 i219] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  generalize eq : step i216 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec216 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i216 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[]) rfl
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .ae (102) (n:=2) (j:=323)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

private theorem exec213 (live : s.ms = none) (ht : t = step i213 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r15 = s.regs.get .r13) ∧ ∀ g, g ≠ .r15 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i213,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op213 (ha : Admitted e m a) (h : At e 213 s) :
    ∃ t, At e 216 t ∧ Segment e s t [entry e 213 i213] [] ∧
      t.regs.get .r15 = s.regs.get .r13 ∧ (∀ g, g ≠ .r15 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i213 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec213 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i213 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec323 (live : s.ms = none) (ht : t = step i323 s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rcx = s.mem.readSize .q (s.regs.get .rbx + 288)) ∧ ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i323,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op323 (ha : Admitted e m a) (h : At e 323 s) (r : Read a p)
    (loc : s.regs.get .rbx + 288 = addr p) :
    ∃ t, At e 330 t ∧ Segment e s t [entry e 323 i323] [rd p 8] ∧
      t.regs.get .rcx = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i323 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i323,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i323 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec323 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i323 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩

private theorem exec330 (live : s.ms = none) (ht : t = step i330 s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rsi = s.mem.readSize .q (s.regs.get .rbx + 280)) ∧ ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i330,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op330 (ha : Admitted e m a) (h : At e 330 s) (r : Read a p)
    (loc : s.regs.get .rbx + 280 = addr p) :
    ∃ t, At e 337 t ∧ Segment e s t [entry e 330 i330] [rd p 8] ∧
      t.regs.get .rsi = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i330 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i330,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i330 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec330 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i330 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩

private theorem exec337 (live : s.ms = none) (ht : t = step i337 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rsi = s.regs.get .rsi + s.regs.get .rbx) ∧ ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i337,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op337 (ha : Admitted e m a) (h : At e 337 s) :
    ∃ t, At e 340 t ∧ Segment e s t [entry e 337 i337] [] ∧
      t.regs.get .rsi = s.regs.get .rsi + s.regs.get .rbx ∧ (∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i337 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec337 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i337 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

end Lantern.Proofs.X86_64.StorePrune
