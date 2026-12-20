import LanternProofs.X86_64.StorePrune.Write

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

theorem exec340 (live : s.ms = none) (ht : t = step i340 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .e t.flags = true ↔
        s.regs.get .rcx = 0) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i340,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  exact live


theorem op340 (ha : Admitted e m a) (h : At e 340 s)
    (flag : Prop) [Decidable flag] (test : (s.regs.get .rcx = 0) ↔ flag) :
    ∃ t, At e (if flag then 372 else 345) t ∧
      Segment e s t [entry e 340 i340,entry e 343 i343] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  generalize eq : step i340 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec340 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i340 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[]) rfl
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .e (27) (n:=2) (j:=372)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

private theorem exec379 (live : s.ms = none) (ht : t = step i379 s) :
    t.rip = s.rip + addr 2 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = 0) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i379,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.xor_self]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op379 (ha : Admitted e m a) (h : At e 379 s) :
    ∃ t, At e 381 t ∧ Segment e s t [entry e 379 i379] [] ∧
      t.regs.get .rax = 0 ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  generalize eq : step i379 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec379 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i379 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm rfl,x,regs,mem⟩

theorem op359 (ha : Admitted e m a) (h : At e 359 s) (r : Write a p)
    (loc : s.regs.get .rsi + 8 = addr p) (bound : k < 2^64) (val : s.regs.get .rax = addr k) :
    ∃ t : Cpu, At e 363 t ∧ Segment e s t [entry e 359 i359] [wr p 8] ∧
      t.regs = s.regs ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨t,rt,l,w,g⟩ := storeReg ha h.ready (n:=4) (by decide) .rsi 8 .rax rfl loc
    r.fit (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) bound val
  exact ⟨t,⟨rt,by rw [g,h.sp],fun _ hj => keepFrame ha h r w hj⟩,l,g,w⟩

theorem op372 (ha : Admitted e m a) (h : At e 372 s) (r : Write a p)
    (loc : s.regs.get .rbx + 272 = addr p) (bound : k < 2^64) (val : s.regs.get .r8 = addr k) :
    ∃ t : Cpu, At e 379 t ∧ Segment e s t [entry e 372 i372] [wr p 8] ∧
      t.regs = s.regs ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨t,rt,l,w,g⟩ := storeReg ha h.ready (n:=7) (by decide) .rbx 272 .r8 rfl loc
    r.fit (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) bound val
  exact ⟨t,⟨rt,by rw [g,h.sp],fun _ hj => keepFrame ha h r w hj⟩,l,g,w⟩

end Lantern.Proofs.X86_64.StorePrune
