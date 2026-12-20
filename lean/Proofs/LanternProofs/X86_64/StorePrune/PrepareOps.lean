import LanternProofs.X86_64.StorePrune.Gate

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


private theorem exec44 (live : s.ms = none) (ht : t = step i44 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = s.regs.get .rax &&& 0xfffffffffffffff8) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i44,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op44 (ha : Admitted e m a) (h : At e 44 s) :
    ∃ t, At e 48 t ∧ Segment e s t [entry e 44 i44] [] ∧
      t.regs.get .rax = s.regs.get .rax &&& 0xfffffffffffffff8 ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i44 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec44 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i44 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec48 (live : s.ms = none) (ht : t = step i48 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rbp = s.regs.get .rsi + s.regs.get .rax) ∧ ∀ g, g ≠ .rbp → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i48,Cpu.setRip,live,Cpu.setReg,Value.writeView,Value.trunc,Regs.get_set_same,BitVec.zero_add,BitVec.add_zero,BitVec.mul_one,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  intro g hg; exact Regs.get_set_ne _ _ _ _ (Ne.symm hg)

theorem op48 (ha : Admitted e m a) (h : At e 48 s) :
    ∃ t, At e 52 t ∧ Segment e s t [entry e 48 i48] [] ∧
      t.regs.get .rbp = s.regs.get .rsi + s.regs.get .rax ∧ (∀ g, g ≠ .rbp → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i48 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec48 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i48 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec52 (live : s.ms = none) (ht : t = step i52 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rcx = s.regs.get .r12) ∧ ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op52 (ha : Admitted e m a) (h : At e 52 s) :
    ∃ t, At e 55 t ∧ Segment e s t [entry e 52 i52] [] ∧
      t.regs.get .rcx = s.regs.get .r12 ∧ (∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i52 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec52 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i52 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec55 (live : s.ms = none) (ht : t = step i55 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rcx = s.regs.get .rcx <<< (3 : Nat)) ∧ ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i55,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op55 (ha : Admitted e m a) (h : At e 55 s) :
    ∃ t, At e 59 t ∧ Segment e s t [entry e 55 i55] [] ∧
      t.regs.get .rcx = s.regs.get .rcx <<< (3 : Nat) ∧ (∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i55 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec55 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i55 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec59 (live : s.ms = none) (ht : t = step i59 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rbp = s.regs.get .rbp - s.regs.get .rcx) ∧ ∀ g, g ≠ .rbp → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i59,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op59 (ha : Admitted e m a) (h : At e 59 s) :
    ∃ t, At e 62 t ∧ Segment e s t [entry e 59 i59] [] ∧
      t.regs.get .rbp = s.regs.get .rbp - s.regs.get .rcx ∧ (∀ g, g ≠ .rbp → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i59 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec59 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i59 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec62 (live : s.ms = none) (ht : t = step i62 s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r14 = s.mem.readSize .q (s.regs.get .rbx + 264)) ∧ ∀ g, g ≠ .r14 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i62,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op62 (ha : Admitted e m a) (h : At e 62 s) (r : Read a p)
    (loc : s.regs.get .rbx + 264 = addr p) :
    ∃ t, At e 69 t ∧ Segment e s t [entry e 62 i62] [rd p 8] ∧
      t.regs.get .r14 = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .r14 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i62 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i62,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i62 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec62 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i62 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩

private theorem exec69 (live : s.ms = none) (ht : t = step i69 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r14 = s.regs.get .r14 + s.regs.get .rbx) ∧ ∀ g, g ≠ .r14 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i69,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op69 (ha : Admitted e m a) (h : At e 69 s) :
    ∃ t, At e 72 t ∧ Segment e s t [entry e 69 i69] [] ∧
      t.regs.get .r14 = s.regs.get .r14 + s.regs.get .rbx ∧ (∀ g, g ≠ .r14 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i69 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec69 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i69 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec72 (live : s.ms = none) (ht : t = step i72 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rsi = s.regs.get .rbx + 72) ∧ ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i72,Cpu.setRip,live,Cpu.setReg,Value.writeView,Value.trunc,Regs.get_set_same,BitVec.zero_add,BitVec.add_zero,BitVec.mul_one,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  intro g hg; exact Regs.get_set_ne _ _ _ _ (Ne.symm hg)

theorem op72 (ha : Admitted e m a) (h : At e 72 s) :
    ∃ t, At e 76 t ∧ Segment e s t [entry e 72 i72] [] ∧
      t.regs.get .rsi = s.regs.get .rbx + 72 ∧ (∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i72 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec72 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i72 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec76 (live : s.ms = none) (ht : t = step i76 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .r13 = s.regs.get .r12) ∧ ∀ g, g ≠ .r13 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i76,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op76 (ha : Admitted e m a) (h : At e 76 s) :
    ∃ t, At e 79 t ∧ Segment e s t [entry e 76 i76] [] ∧
      t.regs.get .r13 = s.regs.get .r12 ∧ (∀ g, g ≠ .r13 → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i76 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec76 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i76 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

end Lantern.Proofs.X86_64.StorePrune
