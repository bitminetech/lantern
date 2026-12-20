import LanternProofs.X86_64.StorePrune.Vote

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


private theorem exec150 (live : s.ms = none) (ht : t = step i150 s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = addr missing) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i150,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op150 (ha : Admitted e m a) (h : At e 150 s) :
    ∃ t, At e 157 t ∧ Segment e s t [entry e 150 i150] [] ∧
      t.regs.get .rax = addr missing ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i150 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec150 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i150 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec164 (e : Setup) (live : s.ms = none) (ht : t = step (i164 e.pr) s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdi = s.regs.get .r15 * (if e.pr = .mainnet then 576 else 328)) ∧ ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i164,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,mulExact]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op164 (ha : Admitted e m a) (h : At e 164 s) :
    ∃ t, At e 171 t ∧ Segment e s t [entry e 164 (i164 e.pr)] [] ∧
      t.regs.get .rdi = s.regs.get .r15 * (if e.pr = .mainnet then 576 else 328) ∧ (∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step (i164 e.pr) s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec164 e h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready (i164 e.pr) rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec171 (live : s.ms = none) (ht : t = step i171 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdi = s.regs.get .rdi + s.regs.get .r14) ∧ ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i171,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op171 (ha : Admitted e m a) (h : At e 171 s) :
    ∃ t, At e 174 t ∧ Segment e s t [entry e 171 i171] [] ∧
      t.regs.get .rdi = s.regs.get .rdi + s.regs.get .r14 ∧ (∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i171 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec171 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i171 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec174 (live : s.ms = none) (ht : t = step i174 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rcx = s.mem.readSize .q (s.regs.get .rdi + 80)) ∧ ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i174,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op174 (ha : Admitted e m a) (h : At e 174 s) (r : Read a p)
    (loc : s.regs.get .rdi + 80 = addr p) :
    ∃ t, At e 178 t ∧ Segment e s t [entry e 174 i174] [rd p 8] ∧
      t.regs.get .rcx = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i174 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i174,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i174 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec174 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i174 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩
theorem exec178 (live : s.ms = none) (ht : t = step i178 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .e t.flags = true ↔
        s.regs.get .rcx = 18446744073709551615) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i178,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.sub_eq_iff_eq_add]
  exact live


theorem op178 (ha : Admitted e m a) (h : At e 178 s)
    (flag : Prop) [Decidable flag] (test : (s.regs.get .rcx = 18446744073709551615) ↔ flag) :
    ∃ t, At e (if flag then 203 else 184) t ∧
      Segment e s t [entry e 178 i178,entry e 182 i182] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  generalize eq : step i178 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec178 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i178 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[]) rfl
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .e (19) (n:=2) (j:=203)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩
theorem exec184 (live : s.ms = none) (ht : t = step i184 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .b t.flags = true ↔
        (s.regs.get .rcx).toNat < (s.regs.get .r13).toNat) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i184,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  exact live


theorem op184 (ha : Admitted e m a) (h : At e 184 s)
    (flag : Prop) [Decidable flag] (test : ((s.regs.get .rcx).toNat < (s.regs.get .r13).toNat) ↔ flag) :
    ∃ t, At e (if flag then 203 else 189) t ∧
      Segment e s t [entry e 184 i184,entry e 187 i187] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  generalize eq : step i184 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec184 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i184 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[]) rfl
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .b (14) (n:=2) (j:=203)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

private theorem exec197 (live : s.ms = none) (ht : t = step i197 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = s.regs.get .r8) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i197,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op197 (ha : Admitted e m a) (h : At e 197 s) :
    ∃ t, At e 200 t ∧ Segment e s t [entry e 197 i197] [] ∧
      t.regs.get .rax = s.regs.get .r8 ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i197 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec197 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i197 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec200 (live : s.ms = none) (ht : t = step i200 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r8 = s.regs.get .r8 + 1) ∧ ∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i200,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op200 (ha : Admitted e m a) (h : At e 200 s) :
    ∃ t, At e 203 t ∧ Segment e s t [entry e 200 i200] [] ∧
      t.regs.get .r8 = s.regs.get .r8 + 1 ∧ (∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i200 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec200 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i200 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec208 (live : s.ms = none) (ht : t = step i208 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r15 = s.regs.get .r15 + 1) ∧ ∀ g, g ≠ .r15 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i208,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op208 (ha : Admitted e m a) (h : At e 208 s) :
    ∃ t, At e 211 t ∧ Segment e s t [entry e 208 i208] [] ∧
      t.regs.get .r15 = s.regs.get .r15 + 1 ∧ (∀ g, g ≠ .r15 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i208 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec208 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i208 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec221 (live : s.ms = none) (ht : t = step i221 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = s.mem.readSize .q (s.regs.get .rbp + s.regs.get .r15 * 8)) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i221,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op221 (ha : Admitted e m a) (h : At e 221 s) (r : Read a p)
    (loc : s.regs.get .rbp + s.regs.get .r15 * 8 = addr p) :
    ∃ t, At e 226 t ∧ Segment e s t [entry e 221 i221] [rd p 8] ∧
      t.regs.get .rax = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i221 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i221,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i221 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec221 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i221 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩
theorem exec226 (live : s.ms = none) (ht : t = step i226 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .e t.flags = true ↔
        s.regs.get .rax = 18446744073709551615) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i226,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.sub_eq_iff_eq_add]
  exact live


theorem op226 (ha : Admitted e m a) (h : At e 226 s)
    (flag : Prop) [Decidable flag] (test : (s.regs.get .rax = 18446744073709551615) ↔ flag) :
    ∃ t, At e (if flag then 318 else 232) t ∧
      Segment e s t [entry e 226 i226,entry e 230 i230] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  generalize eq : step i226 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec226 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i226 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[]) rfl
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .e (86) (n:=2) (j:=318)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

private theorem exec318 (live : s.ms = none) (ht : t = step i318 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r15 = s.regs.get .r15 + 1) ∧ ∀ g, g ≠ .r15 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i318,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op318 (ha : Admitted e m a) (h : At e 318 s) :
    ∃ t, At e 321 t ∧ Segment e s t [entry e 318 i318] [] ∧
      t.regs.get .r15 = s.regs.get .r15 + 1 ∧ (∀ g, g ≠ .r15 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i318 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec318 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i318 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

end Lantern.Proofs.X86_64.StorePrune
