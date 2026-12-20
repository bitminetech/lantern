import LanternProofs.X86_64.StorePrune.Skip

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


theorem op203 (ha : Admitted e m a) (h : At e 203 s) (r : Write a p)
    (loc : s.regs.get .rbp + s.regs.get .r15 * 8 = addr p) (bound : k < 2^64) (val : s.regs.get .rax = addr k) :
    ∃ t : Cpu, At e 208 t ∧ Segment e s t [entry e 203 i203] [wr p 8] ∧
      t.regs = s.regs ∧ Stored (bytes s) (bytes t) p 8 k := by

  have acc : fnAccessOf i203 s = [wr p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i203,Ea.addr,Ea.offset,Scale.toVal,wr,Size.bytes]
    exact loc
  generalize eq : step i203 s = t
  have act : t.rip = s.rip + addr 5 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
      t.mem = s.mem.writeSize .q (addr p) (addr k) ∧ t.regs = s.regs := by
    rw [← eq,← loc,← val]
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.ready.live]
    simp [X86.step,i203,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,trunc_q]
    exact h.ready.live
  obtain ⟨pc,ms,df,mem,g⟩ := act
  have w := wroteQ r.fit bound mem
  have rd := keepWrite h.ready w (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) pc ms df (by rw [g])
  exact ⟨t,⟨rd,by rw [g,h.sp],fun _ hj => keepFrame ha h r w hj⟩,
    single ha h.ready i203 rfl (by decide) ⟨rfl,rfl⟩ eq.symm acc,g,w⟩
theorem exec189 (live : s.ms = none) (ht : t = step i189 s) :
    t.rip = s.rip + addr 6 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .e t.flags = true ↔
        s.mem.readSize .q (s.regs.get .rbp + s.regs.get .rcx * 8) = 18446744073709551615) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i189,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.sub_eq_iff_eq_add]
  exact live


theorem op189 (ha : Admitted e m a) (h : At e 189 s)
    (r : Read a p) (loc : s.regs.get .rbp + s.regs.get .rcx * 8 = addr p)
    (flag : Prop) [Decidable flag] (test : (addr (u64At s.mem.read p) = addr missing) ↔ flag) :
    ∃ t, At e (if flag then 203 else 197) t ∧
      Segment e s t [entry e 189 i189,entry e 195 i195] [rd p 8] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  have acc : fnAccessOf i189 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i189,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i189 s = u
  obtain ⟨pc,live,df,mem,cc,regs⟩ := exec189 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i189 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[rd p 8]) acc
  rw [loc,readWord r.fit rfl] at cc
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha ready .e (6) (n:=2) (j:=203)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem⟩

end Lantern.Proofs.X86_64.StorePrune
