import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Store

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


set_option linter.unusedSimpArgs false
theorem exec91 (live : s.ms = none) (ht : t = step i91 s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.mem = s.mem.writeSize .d (s.regs.get .rdx + 32) (addr 1) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i91,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult]
  exact ⟨live,rfl⟩

theorem domainWrite (ha : Admitted e m a) (h : Ready e 91 s)
    (dst : s.regs.get .rdx = addr (area e)) :
    ∃ t, Ready e 98 t ∧ Segment e s t [entry e 91 i91] [wr (area e+32) 4] ∧
      Stored s.mem.read t.mem.read (area e+32) 4 1 ∧ t.regs = s.regs := by
  have ptr : s.regs.get .rdx + 32 = addr (area e+32) := by rw [dst];exact (BitVec.ofNat_add ..).symm
  generalize st : step i91 s = t
  obtain ⟨pc,live,df,mem,regs⟩ := exec91 h.live st.symm
  rw [ptr] at mem
  have wrt := wroteD (stackFit ha (by unfold area;omega) (by unfold area;omega)) mem
  have seg := single ha h i91 rfl (by cases e.pr <;> decide) (by decide) st.symm
    (xs := [wr (area e+32) 4]) (by
      simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i91,Ea.addr,Ea.offset,Scale.toVal,wr,Size.bytes] at ptr ⊢
      exact ptr)
  exact ⟨t,keepWrite h wrt (frameSafe ha (by unfold area;omega) (by unfold area;omega))
    pc live df (by rw [regs]),seg,wrt,regs⟩


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
