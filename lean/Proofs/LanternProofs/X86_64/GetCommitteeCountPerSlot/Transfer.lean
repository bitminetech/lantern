import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Domain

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


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 5000000

set_option linter.unusedSimpArgs false

abbrev putQ (base : GPR) (off : Val) (src : Operand) (len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base, disp := off}) src,len⟩

abbrev getQ (d base : GPR) (off : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.reg d) (.mem {base := some base, disp := off}),len⟩

theorem storeRegStep (base : GPR) (off : Val) (d : GPR) (live : s.ms = none)
    (ht : t = step (putQ base off (.reg d) n) s) :
    t.rip = s.rip + addr n ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.mem = s.mem.writeSize .q (s.regs.get base + off) (s.regs.get d) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,putQ,getQ,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q]
  exact live

theorem storeReg (ha : Admitted e m a) (h : Ready e i s) (len : i < length e.pr ∧ i+n ≤ length e.pr)
    (base : GPR) (off : Val) (d : GPR)
    (op : instrAt e.pr (deltas e.layout e.pr) i = some (putQ base off (.reg d) n))
    (ptr : s.regs.get base + off = addr p) (fit : Fits p 8) (safe : ∀ z, Within p 8 z → ¬code e.env z)
    (lt : j < 2^64) (val : (s.regs.get d) = addr j) :
    ∃ t, Ready e (i+n) t ∧ Segment e s t [entry e i (putQ base off (.reg d) n)] [wr p 8] ∧
      Stored s.mem.read t.mem.read p 8 j ∧ t.regs = s.regs := by
  generalize st : step (putQ base off (.reg d) n) s = t
  obtain ⟨pc,live,df,mem,regs⟩ := storeRegStep base off _ h.live st.symm
  rw [ptr,val] at mem
  have wrt := wroteQ fit lt mem
  have seg := single ha h _ op len ⟨rfl,rfl⟩ st.symm
    (xs := [wr p 8]) (by
      simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,putQ,
        Ea.addr,Ea.offset,Scale.toVal,wr,Size.bytes] at ptr ⊢
      exact ptr)
  exact ⟨t,keepWrite h wrt safe pc live df (by rw [regs]),seg,wrt,regs⟩

theorem storeImmStep (base : GPR) (off : Val) (v : Val) (live : s.ms = none)
    (ht : t = step (putQ base off (.imm v) n) s) :
    t.rip = s.rip + addr n ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.mem = s.mem.writeSize .q (s.regs.get base + off) v ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,putQ,getQ,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q]
  exact live

theorem storeImm (ha : Admitted e m a) (h : Ready e i s) (len : i < length e.pr ∧ i+n ≤ length e.pr)
    (base : GPR) (off : Val) (v : Val)
    (op : instrAt e.pr (deltas e.layout e.pr) i = some (putQ base off (.imm v) n))
    (ptr : s.regs.get base + off = addr p) (fit : Fits p 8) (safe : ∀ z, Within p 8 z → ¬code e.env z)
    (lt : j < 2^64) (val : v = addr j) :
    ∃ t, Ready e (i+n) t ∧ Segment e s t [entry e i (putQ base off (.imm v) n)] [wr p 8] ∧
      Stored s.mem.read t.mem.read p 8 j ∧ t.regs = s.regs := by
  generalize st : step (putQ base off (.imm v) n) s = t
  obtain ⟨pc,live,df,mem,regs⟩ := storeImmStep base off _ h.live st.symm
  rw [ptr,val] at mem
  have wrt := wroteQ fit lt mem
  have seg := single ha h _ op len ⟨rfl,rfl⟩ st.symm
    (xs := [wr p 8]) (by
      simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,putQ,
        Ea.addr,Ea.offset,Scale.toVal,wr,Size.bytes] at ptr ⊢
      exact ptr)
  exact ⟨t,keepWrite h wrt safe pc live df (by rw [regs]),seg,wrt,regs⟩

theorem readRegStep (base : GPR) (off : Val) (d : GPR) (live : s.ms = none)
    (ht : t = step (getQ d base off n) s) :
    t.rip = s.rip + addr n ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.mem = s.mem ∧
    t.regs.get d = s.mem.readSize .q (s.regs.get base + off) ∧
    ∀ g, g ≠ d → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,putQ,getQ,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q]
  exact ⟨live,fun g hg => setReg_q_ne _ _ _ _ hg⟩

theorem readReg (ha : Admitted e m a) (h : Ready e i s) (len : i < length e.pr ∧ i+n ≤ length e.pr)
    (base : GPR) (off : Val) (d : GPR) (nd : d ≠ .rsp)
    (op : instrAt e.pr (deltas e.layout e.pr) i = some (getQ d base off n))
    (ptr : s.regs.get base + off = addr p) (fit : Fits p 8)
    (val : u64At s.mem.read p = j) :
    ∃ t, Ready e (i+n) t ∧ Segment e s t [entry e i (getQ d base off n)] [rd p 8] ∧
      t.mem = s.mem ∧ t.regs.get d = addr j ∧ ∀ k, k ≠ d → t.regs.get k = s.regs.get k := by
  generalize st : step (getQ d base off n) s = t
  obtain ⟨pc,live,df,mem,dst,regs⟩ := readRegStep base off _ h.live st.symm
  rw [ptr,readWord (s := s) fit val] at dst
  have seg := single ha h _ op len ⟨rfl,rfl⟩ st.symm
    (xs := [rd p 8]) (by
      simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,getQ,
        Ea.addr,Ea.offset,Scale.toVal,rd,Size.bytes] at ptr ⊢
      exact ptr)
  exact ⟨t,h.change pc live df mem (regs _ (Ne.symm nd)),seg,mem,dst,regs⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
