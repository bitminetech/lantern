import LanternProofs.X86_64.StorePrune.Indexed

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

theorem jumpKeep (ha : Admitted e m a) (h : Ready e i s)
    (cc : Cc) (d : Val) (hi : instrAt e.pr i = some ⟨.jcc cc d,n⟩)
    (len : i < 436 ∧ i+n ≤ 436) (tj : j < 436)
    (dest : addr i + addr n + d = addr j) (flag : Prop) [Decidable flag]
    (test : Cc.eval cc s.flags = true ↔ flag) :
    ∃ t, Ready e (if flag then j else i+n) t ∧
      Segment e s t [entry e i ⟨.jcc cc d,n⟩] [] ∧ t.mem = s.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have jump : s.rip + addr n + d = origin e + addr j := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc,← BitVec.add_assoc (addr i),dest]
  have fall : s.rip + addr n = origin e + addr (i+n) := by
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have can : canonical (s.rip + addr n + d) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (h.loaded ha) j (by rw [bodySize];exact tj)
  generalize ht : step ⟨.jcc cc d,n⟩ s = t
  have path := single ha h _ hi len ⟨rfl,rfl⟩ ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then j else i+n)} := by
    rw [← ht,step_jcc cc _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval cc s.flags then s.rip + addr n + d else s.rip + addr n) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq],by rw [eq]⟩
  rw [eq]
  exact ⟨rfl,h.live,h.df,h.depth,h.stable⟩

theorem exec157 (live : s.ms = none) (ht : t = step i157 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .b t.flags = true ↔
        (s.regs.get .r15).toNat < (s.regs.get .r13).toNat) ∧ (Cc.eval .e t.flags = true ↔ s.regs.get .r15 = s.regs.get .r13) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i157,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval,BitVec.sub_eq_iff_eq_add]
  exact live


theorem op157 (ha : Admitted e m a) (h : At e 157 s)
    (flag : Prop) [Decidable flag] (test : ((s.regs.get .r15).toNat < (s.regs.get .r13).toNat) ↔ flag) :
    ∃ t, At e (if flag then 203 else 162) t ∧
      Segment e s t [entry e 157 i157,entry e 160 i160] [] ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ (Cc.eval .e t.flags = true ↔ s.regs.get .r15 = s.regs.get .r13) := by
  generalize eq : step i157 s = u
  obtain ⟨pc,live,df,mem,cc,z,regs⟩ := exec157 h.ready.live eq.symm
  have ready := h.ready.change pc live df mem (by rw [regs])
  have pre := single ha h.ready i157 rfl (by decide) ⟨rfl,rfl⟩ eq.symm (xs:=[]) rfl
  obtain ⟨t,r,w,mt,st,hf⟩ := jumpKeep ha ready .b (41) (n:=2) (j:=203)
    rfl (by decide) (by decide) rfl flag (cc.trans test)
  exact ⟨t,h.change r (mt.trans mem) (by rw [st,regs]),pre.join w,st.trans regs,mt.trans mem,by rw [hf];exact z⟩

theorem op162 (ha : Admitted e m a) (h : At e 162 s)
    (flag : Prop) [Decidable flag] (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, At e (if flag then 197 else 164) t ∧ Segment e s t [entry e 162 i162] [] ∧
      t.regs = s.regs ∧ t.mem = s.mem := by
  obtain ⟨t,r,w,mt,st⟩ := jumpCond ha h.ready .e 33 (n:=2) (j:=197) rfl
    (by decide) (by decide) rfl flag test
  exact ⟨t,h.change r mt (by rw [st]),w,st,mt⟩

end Lantern.Proofs.X86_64.StorePrune
