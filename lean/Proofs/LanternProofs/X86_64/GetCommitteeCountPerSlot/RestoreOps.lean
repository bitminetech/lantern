import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.EnterArgs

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
set_option maxHeartbeats 8000000

abbrev restorePC (e : Setup) (bad : Bool) (k : Nat) :=
  (if bad then shortPC e + 5 else pos e 69) + k

theorem pop (ha : Admitted e m a) (h : Ready e i s)
    (g : GPR) (n : Nat) (op : instrAt e.pr (deltas e.layout e.pr) i = some ⟨.pop .q (.reg g),n⟩)
    (bd : i < length e.pr ∧ i+n ≤ length e.pr) (ng : GPR.rsp ≠ g)
    (lt : j < 6) (sp : s.regs.get .rsp = addr (slot e j)) (sec : Secured e s) :
    ∃ t, Ready e (i+n) t ∧ Segment e s t [entry e i ⟨.pop .q (.reg g),n⟩] [rd (slot e j) 8] ∧
      t.mem = s.mem ∧ t.regs.get .rsp = addr (slot e (j+1)) ∧ t.regs.get g = savedWord e j ∧
      ∀ k, k ≠ .rsp → k ≠ g → t.regs.get k = s.regs.get k := by
  let t := step ⟨.pop .q (.reg g),n⟩ s
  obtain ⟨live,mem,pc,flags,sp',val,regs⟩ := BuilderPaymentQuorum.step_pop_q s g n h.live ng
  have ptr : t.regs.get .rsp = addr (slot e (j+1)) := by
    rw [show t.regs.get .rsp = _ from sp',sp,show slot e (j+1) = slot e j+8 by unfold slot;omega]
    exact (BitVec.ofNat_add ..).symm
  change t.mem = _ at mem
  have ft := slotFit (j := j) ha (by omega)
  refine ⟨t,⟨?_,live,?_,?_,?_⟩,single ha h _ op bd ⟨rfl,rfl⟩ rfl ?_,mem,ptr,?_,regs⟩
  · rw [show t.rip = _ from pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [show t.flags = _ from flags];exact h.df
  · apply frameDepth (j := 280 + 8*(j+1)) ha _ (by omega)
    rw [← Nat.add_assoc];exact ptr
  · rw [mem];exact h.stable
  · exact congrArg (fun x => [DataAccess.mk false x 8]) sp
  · rw [show t.regs.get g = _ from val,sp,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ft,
      sec j (by omega),BitVec.ofNat_toNat];rfl

theorem releaseFrame (ha : Admitted e m a) (h : Ready e i s) (sp : s.regs.get .rsp = addr (frame e))
    (op : instrAt e.pr (deltas e.layout e.pr) i = some i477)
    (bd : i < length e.pr ∧ i+7 ≤ length e.pr) :
    ∃ t, Ready e (i+7) t ∧ Segment e s t [entry e i i477] [] ∧ t.mem = s.mem ∧
      t.regs.get .rsp = addr (slot e 0) ∧ ∀ k, k ≠ .rsp → t.regs.get k = s.regs.get k := by
  generalize st : step i477 s = t
  obtain ⟨pc,live,df,mem,next,regs⟩ := spadd h.live st.symm
  have ptr : t.regs.get .rsp = addr (slot e 0) := by
    rw [next,sp,slot,Nat.mul_zero,Nat.add_zero];exact (BitVec.ofNat_add ..).symm
  refine ⟨t,⟨?_,live,df.trans h.df,frameDepth (j := 280) ha ptr (by decide),?_⟩,
    single ha h _ op bd ⟨rfl,rfl⟩ st.symm rfl,mem,ptr,regs⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [mem];exact h.stable

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
