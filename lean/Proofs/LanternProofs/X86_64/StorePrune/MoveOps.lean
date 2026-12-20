import LanternProofs.X86_64.StorePrune.Compare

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


private theorem exec232 (e : Setup) (live : s.ms = none) (ht : t = step (i232 e.pr) s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rsi = s.regs.get .r15 * (if e.pr = .mainnet then 576 else 328)) ∧ ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i232,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,mulExact]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op232 (ha : Admitted e m a) (h : At e 232 s) :
    ∃ t, At e 239 t ∧ Segment e s t [entry e 232 (i232 e.pr)] [] ∧
      t.regs.get .rsi = s.regs.get .r15 * (if e.pr = .mainnet then 576 else 328) ∧ (∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step (i232 e.pr) s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec232 e h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready (i232 e.pr) rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec239 (live : s.ms = none) (ht : t = step i239 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rsi = s.regs.get .rsi + s.regs.get .r14) ∧ ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i239,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op239 (ha : Admitted e m a) (h : At e 239 s) :
    ∃ t, At e 242 t ∧ Segment e s t [entry e 239 i239] [] ∧
      t.regs.get .rsi = s.regs.get .rsi + s.regs.get .r14 ∧ (∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i239 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec239 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i239 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec242 (e : Setup) (live : s.ms = none) (ht : t = step (i242 e.pr) s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdi = s.regs.get .rax * (if e.pr = .mainnet then 576 else 328)) ∧ ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i242,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,mulExact]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op242 (ha : Admitted e m a) (h : At e 242 s) :
    ∃ t, At e 249 t ∧ Segment e s t [entry e 242 (i242 e.pr)] [] ∧
      t.regs.get .rdi = s.regs.get .rax * (if e.pr = .mainnet then 576 else 328) ∧ (∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step (i242 e.pr) s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec242 e h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready (i242 e.pr) rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec249 (live : s.ms = none) (ht : t = step i249 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdi = s.regs.get .rdi + s.regs.get .r14) ∧ ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i249,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op249 (ha : Admitted e m a) (h : At e 249 s) :
    ∃ t, At e 252 t ∧ Segment e s t [entry e 249 i249] [] ∧
      t.regs.get .rdi = s.regs.get .rdi + s.regs.get .r14 ∧ (∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i249 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec249 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i249 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec252 (live : s.ms = none) (ht : t = step i252 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r9 = s.regs.get .rdi) ∧ ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i252,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op252 (ha : Admitted e m a) (h : At e 252 s) :
    ∃ t, At e 255 t ∧ Segment e s t [entry e 252 i252] [] ∧
      t.regs.get .r9 = s.regs.get .rdi ∧ (∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i252 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec252 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i252 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec255 (live : s.ms = none) (ht : t = step i255 s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdx = addr missing) ∧ ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i255,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op255 (ha : Admitted e m a) (h : At e 255 s) :
    ∃ t, At e 262 t ∧ Segment e s t [entry e 255 i255] [] ∧
      t.regs.get .rdx = addr missing ∧ (∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i255 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec255 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i255 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩
theorem exec262 (live : s.ms = none) (ht : t = step i262 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .e t.flags = true ↔
        s.regs.get .r15 = s.regs.get .r13) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i262,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.sub_eq_iff_eq_add]
  exact live


theorem op262 (ha : Admitted e m a) (h : At e 262 s)
    (flag : Prop) [Decidable flag] (test : (s.regs.get .r15 = s.regs.get .r13) ↔ flag) :
    ∃ t, At e (if flag then 276 else 267) t ∧
      Segment e s t [entry e 262 i262,entry e 265 i265] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  generalize eq : step i262 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec262 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i262 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[]) rfl
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .e (9) (n:=2) (j:=276)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

private theorem exec267 (live : s.ms = none) (ht : t = step i267 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rcx = s.mem.readSize .q (s.regs.get .rsi + 80)) ∧ ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i267,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op267 (ha : Admitted e m a) (h : At e 267 s) (r : Read a p)
    (loc : s.regs.get .rsi + 80 = addr p) :
    ∃ t, At e 271 t ∧ Segment e s t [entry e 267 i267] [rd p 8] ∧
      t.regs.get .rcx = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i267 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i267,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i267 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec267 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i267 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩

private theorem exec271 (live : s.ms = none) (ht : t = step i271 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rdx = s.mem.readSize .q (s.regs.get .rbp + s.regs.get .rcx * 8)) ∧ ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i271,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op271 (ha : Admitted e m a) (h : At e 271 s) (r : Read a p)
    (loc : s.regs.get .rbp + s.regs.get .rcx * 8 = addr p) :
    ∃ t, At e 276 t ∧ Segment e s t [entry e 271 i271] [rd p 8] ∧
      t.regs.get .rdx = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i271 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i271,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i271 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec271 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i271 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩

private theorem exec276 (live : s.ms = none) (ht : t = step i276 s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r10 = s.mem.readSize .q (s.regs.get .rsi + 264)) ∧ ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i276,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op276 (ha : Admitted e m a) (h : At e 276 s) (r : Read a p)
    (loc : s.regs.get .rsi + 264 = addr p) :
    ∃ t, At e 283 t ∧ Segment e s t [entry e 276 i276] [rd p 8] ∧
      t.regs.get .r10 = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i276 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i276,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i276 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec276 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i276 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩
theorem exec283 (live : s.ms = none) (ht : t = step i283 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .e t.flags = true ↔
        s.regs.get .r10 = 18446744073709551615) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i283,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.sub_eq_iff_eq_add]
  exact live


theorem op283 (ha : Admitted e m a) (h : At e 283 s)
    (flag : Prop) [Decidable flag] (test : (s.regs.get .r10 = 18446744073709551615) ↔ flag) :
    ∃ t, At e (if flag then 294 else 289) t ∧
      Segment e s t [entry e 283 i283,entry e 287 i287] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  generalize eq : step i283 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec283 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i283 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[]) rfl
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .e (5) (n:=2) (j:=294)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

private theorem exec289 (live : s.ms = none) (ht : t = step i289 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r10 = s.mem.readSize .q (s.regs.get .rbp + s.regs.get .r10 * 8)) ∧ ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i289,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op289 (ha : Admitted e m a) (h : At e 289 s) (r : Read a p)
    (loc : s.regs.get .rbp + s.regs.get .r10 * 8 = addr p) :
    ∃ t, At e 294 t ∧ Segment e s t [entry e 289 i289] [rd p 8] ∧
      t.regs.get .r10 = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i289 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i289,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i289 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec289 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i289 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩
theorem exec294 (live : s.ms = none) (ht : t = step i294 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .e t.flags = true ↔
        s.regs.get .rdi = s.regs.get .rsi) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i294,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.sub_eq_iff_eq_add]
  exact live


theorem op294 (ha : Admitted e m a) (h : At e 294 s)
    (flag : Prop) [Decidable flag] (test : (s.regs.get .rdi = s.regs.get .rsi) ↔ flag) :
    ∃ t, At e (if flag then 307 else 299) t ∧
      Segment e s t [entry e 294 i294,entry e 297 i297] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  generalize eq : step i294 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec294 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i294 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[]) rfl
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .e (8) (n:=2) (j:=307)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

private theorem exec299 (e : Setup) (live : s.ms = none) (ht : t = step (i299 e.pr) s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rcx = (if e.pr = .mainnet then 72 else 41)) ∧ ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  cases hp : e.pr
  all_goals simp [hp,X86.step,i299,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op299 (ha : Admitted e m a) (h : At e 299 s) :
    ∃ t, At e 304 t ∧ Segment e s t [entry e 299 (i299 e.pr)] [] ∧
      t.regs.get .rcx = (if e.pr = .mainnet then 72 else 41) ∧ (∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step (i299 e.pr) s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec299 e h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready (i299 e.pr) rfl (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

theorem op307 (ha : Admitted e m a) (h : At e 307 s) (r : Write a p)
    (loc : s.regs.get .r9 + 80 = addr p) (bound : k < 2^64) (val : s.regs.get .rdx = addr k) :
    ∃ t : Cpu, At e 311 t ∧ Segment e s t [entry e 307 i307] [wr p 8] ∧
      t.regs = s.regs ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨t,rt,l,w,g⟩ := storeReg ha h.ready (n:=4) (by decide) .r9 80 .rdx rfl loc
    r.fit (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) bound val
  exact ⟨t,⟨rt,by rw [g,h.sp],fun _ hj => keepFrame ha h r w hj⟩,l,g,w⟩

theorem op311 (ha : Admitted e m a) (h : At e 311 s) (r : Write a p)
    (loc : s.regs.get .r9 + 264 = addr p) (bound : k < 2^64) (val : s.regs.get .r10 = addr k) :
    ∃ t : Cpu, At e 318 t ∧ Segment e s t [entry e 311 i311] [wr p 8] ∧
      t.regs = s.regs ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨t,rt,l,w,g⟩ := storeReg ha h.ready (n:=7) (by decide) .r9 264 .r10 rfl loc
    r.fit (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) bound val
  exact ⟨t,⟨rt,by rw [g,h.sp],fun _ hj => keepFrame ha h r w hj⟩,l,g,w⟩

end Lantern.Proofs.X86_64.StorePrune
