import LanternProofs.X86_64.StorePrune.Loops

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


private theorem exec345 (live : s.ms = none) (ht : t = step i345 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = s.mem.readSize .q (s.regs.get .rsi + 8)) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i345,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op345 (ha : Admitted e m a) (h : At e 345 s) (r : Read a p)
    (loc : s.regs.get .rsi + 8 = addr p) :
    ∃ t, At e 349 t ∧ Segment e s t [entry e 345 i345] [rd p 8] ∧
      t.regs.get .rax = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i345 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i345,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i345 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec345 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i345 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩
theorem exec349 (live : s.ms = none) (ht : t = step i349 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .ae t.flags = true ↔
        (s.regs.get .r12).toNat ≤ (s.regs.get .rax).toNat) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i349,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  simpa [live,Nat.not_lt]


theorem op349 (ha : Admitted e m a) (h : At e 349 s)
    (flag : Prop) [Decidable flag] (test : ((s.regs.get .r12).toNat ≤ (s.regs.get .rax).toNat) ↔ flag) :
    ∃ t, At e (if flag then 363 else 354) t ∧
      Segment e s t [entry e 349 i349,entry e 352 i352] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  generalize eq : step i349 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec349 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i349 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[]) rfl
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .ae (9) (n:=2) (j:=363)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

private theorem exec363 (live : s.ms = none) (ht : t = step i363 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rsi = s.regs.get .rsi + 32) ∧ ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i363,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op363 (ha : Admitted e m a) (h : At e 363 s) :
    ∃ t, At e 367 t ∧ Segment e s t [entry e 363 i363] [] ∧
      t.regs.get .rsi = s.regs.get .rsi + 32 ∧ (∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i363 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec363 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i363 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

private theorem exec367 (live : s.ms = none) (ht : t = step i367 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rcx = s.regs.get .rcx - 1) ∧ ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i367,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op367 (ha : Admitted e m a) (h : At e 367 s) :
    ∃ t, At e 370 t ∧ Segment e s t [entry e 367 i367] [] ∧
      t.regs.get .rcx = s.regs.get .rcx - 1 ∧ (∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i367 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec367 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i367 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

end Lantern.Proofs.X86_64.StorePrune
