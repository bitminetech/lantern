import LanternProofs.X86_64.StorePrune.Publish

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


theorem op211 (ha : Admitted e m a) (h : At e 211 s) :
    ∃ t, At e 145 t ∧ Segment e s t [entry e 211 i211] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  have jump : s.rip + addr 2 + (-68) = origin e + addr 145 := by
    rw [h.ready.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-68)) = true := by
    rw [jump];exact bytesLoaded_canonical_at (h.ready.loaded ha) _ (by rw [bodySize];decide)
  generalize ht : step i211 s = t
  have w := single ha h.ready i211 rfl (by decide) ⟨rfl,rfl⟩ ht.symm (xs:=[]) rfl
  have eq : t = {s with rip := origin e + addr 145} := by
    rw [← ht,i211,step_jmp_rel _ h.ready.live can,jump]
  rw [eq] at w
  have ready : Ready e 145 {s with rip := origin e + addr 145} :=
    ⟨rfl,h.ready.live,h.ready.df,h.ready.depth,h.ready.stable⟩
  exact ⟨_,h.change ready rfl rfl,w,rfl,rfl⟩

theorem op321 (ha : Admitted e m a) (h : At e 321 s) :
    ∃ t, At e 216 t ∧ Segment e s t [entry e 321 i321] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  have jump : s.rip + addr 2 + (-107) = origin e + addr 216 := by
    rw [h.ready.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-107)) = true := by
    rw [jump];exact bytesLoaded_canonical_at (h.ready.loaded ha) _ (by rw [bodySize];decide)
  generalize ht : step i321 s = t
  have w := single ha h.ready i321 rfl (by decide) ⟨rfl,rfl⟩ ht.symm (xs:=[]) rfl
  have eq : t = {s with rip := origin e + addr 216} := by
    rw [← ht,i321,step_jmp_rel _ h.ready.live can,jump]
  rw [eq] at w
  have ready : Ready e 216 {s with rip := origin e + addr 216} :=
    ⟨rfl,h.ready.live,h.ready.df,h.ready.depth,h.ready.stable⟩
  exact ⟨_,h.change ready rfl rfl,w,rfl,rfl⟩

theorem op370 (ha : Admitted e m a) (h : At e 370 s) :
    ∃ t, At e 340 t ∧ Segment e s t [entry e 370 i370] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  have jump : s.rip + addr 2 + (-32) = origin e + addr 340 := by
    rw [h.ready.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-32)) = true := by
    rw [jump];exact bytesLoaded_canonical_at (h.ready.loaded ha) _ (by rw [bodySize];decide)
  generalize ht : step i370 s = t
  have w := single ha h.ready i370 rfl (by decide) ⟨rfl,rfl⟩ ht.symm (xs:=[]) rfl
  have eq : t = {s with rip := origin e + addr 340} := by
    rw [← ht,i370,step_jmp_rel _ h.ready.live can,jump]
  rw [eq] at w
  have ready : Ready e 340 {s with rip := origin e + addr 340} :=
    ⟨rfl,h.ready.live,h.ready.df,h.ready.depth,h.ready.stable⟩
  exact ⟨_,h.change ready rfl rfl,w,rfl,rfl⟩

private theorem exec354 (live : s.ms = none) (ht : t = step i354 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    (t.regs.get .rax = s.mem.readSize .q (s.regs.get .rbp + s.regs.get .rax * 8)) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i354,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem op354 (ha : Admitted e m a) (h : At e 354 s) (r : Read a p)
    (loc : s.regs.get .rbp + s.regs.get .rax * 8 = addr p) :
    ∃ t, At e 359 t ∧ Segment e s t [entry e 354 i354] [rd p 8] ∧
      t.regs.get .rax = addr (u64At s.mem.read p) ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) ∧ t.mem = s.mem := by
  have acc : fnAccessOf i354 s = [rd p 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i354,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [rd,addr,BitVec.add_assoc] using loc
  generalize eq : step i354 s = t
  obtain ⟨pc,live,df,mem,x,regs⟩ := exec354 h.ready.live eq.symm
  rw [loc,readWord r.fit rfl] at x
  have ready := h.ready.change pc live df mem (regs _ (by decide))
  exact ⟨t,h.change ready mem (regs _ (by decide)),single ha h.ready i354 rfl (by decide)
    ⟨rfl,rfl⟩ eq.symm acc,x,regs,mem⟩

end Lantern.Proofs.X86_64.StorePrune
