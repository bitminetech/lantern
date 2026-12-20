import LanternProofs.X86_64.StorePrune.Transition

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


theorem keepFrame {b : Lantern.Reference.Memory} (ha : Admitted e m a) (h : At e i s)
    (r : Write a p) (w : Stored (bytes s) b p 8 n) (lt : j < 7) :
    u64At b (slot e j) = (savedWord e j).toNat := by
  refine (wordEq (slotFit ha lt) ?_).trans (h.saved j lt)
  intro q hq
  apply w.away
  have hs := stacked ha (p:=slot e j) (n:=8) (by unfold slot;omega) (by unfold slot;omega) _ hq
  exact fun hp => (ha.entry.stackApart _ hs).2.2 (r.valid _ hp)

theorem keepBytes {b c : Lantern.Reference.Memory} (r : Write a p) (w : Stored b c p 8 n) :
    ∀ q, ¬Writable a q → c q = b q :=
  fun q hq => w.away q (fun hp => hq (r.valid q hp))
theorem keepWrite {k : Nat} (h : Ready e i s) (w : Stored s.mem.read t.mem.read p n j)
    (safe : ∀ z, Within p n z → ¬code e.env z)
    (pc : t.rip = s.rip + addr k) (live : t.ms = none)
    (df : t.flags.df = s.flags.df) (sp : t.regs.get .rsp = s.regs.get .rsp) :
    Ready e (i+k) t := by
  refine ⟨?_,live,df.trans h.df,?_,fun z hz =>
    (w.away _ (fun hp => safe _ hp hz)).trans (h.stable z hz)⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · unfold shallow;rw [sp];exact h.depth

theorem wroteQ {b c : X86.Mem} (fit : Fits p 8)
    (lt : n < 2^64) (mem : c = b.writeSize .q (addr p) (addr n)) :
    Stored b.read c.read p 8 n := by
  subst c
  exact ⟨(readLE_write8 b p (addr n) fit).trans (Nat.mod_eq_of_lt lt),
    writeSize_q_unchanged b _ (addr n) fit⟩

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

theorem storeReg (ha : Admitted e m a) (h : Ready e i s) (len : i < 436 ∧ i+n ≤ 436)
    (base : GPR) (off : Val) (d : GPR)
    (op : instrAt e.pr i = some (putQ base off (.reg d) n))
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

end Lantern.Proofs.X86_64.StorePrune
