import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Snapshot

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

open BuilderPaymentQuorum (step_push_q step_pop_q)
theorem frameDepth (ha : Admitted e m a)
    (sp : s.regs.get .rsp = addr (frame e+j)) (le : j ≤ 328) : shallow e s := by
  unfold shallow
  rw [sp,returnTop ha,addr,addr,BitVec.ofNat_add,BitVec.ofNat_add]
  have eq : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  bv_omega

theorem push (ha : Admitted e m a) (h : Ready e i s)
    (g : GPR) (n : Nat) (op : instrAt e.pr (deltas e.layout e.pr) i = some ⟨.push .q (.reg g),n⟩)
    (bd : i < length e.pr ∧ i+n ≤ length e.pr)
    (lt : j < 6) (reg : s.regs.get g = savedWord e j)
    (sp : s.regs.get .rsp = addr (slot e (j+1)))
    (snap : Snapshot e m s.mem.read (j+1) 7) :
    ∃ t, Ready e (i+n) t ∧ Segment e s t [entry e i ⟨.push .q (.reg g),n⟩] [wr (slot e j) 8] ∧
      Snapshot e m t.mem.read j 7 ∧ t.regs.get .rsp = addr (slot e j) ∧
      ∀ k, k ≠ .rsp → t.regs.get k = s.regs.get k := by
  let t := step ⟨.push .q (.reg g),n⟩ s
  obtain ⟨live,mem,pc,flags,sp',regs⟩ := step_push_q s g n h.live
  have ptr : s.regs.get .rsp - 8#64 = addr (slot e j) := by
    rw [sp,show slot e (j+1) = slot e j+8 by unfold slot;omega,addr,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [ptr] at sp' mem
  have ft := slotFit (j := j) ha (by omega)
  have w : Stored s.mem.read t.mem.read (slot e j) 8 (savedWord e j).toNat := by
    change t.mem = _ at mem
    rw [mem,reg]
    exact ⟨(readLE_writeN _ _ _ _ ft (by decide)).trans (Nat.mod_eq_of_lt (savedWord e j).isLt),
      writeN_read_outside_within _ _ _ _ ft⟩
  have safe := frameSafe (p := slot e j) (n := 8) ha (by unfold slot;omega) (by unfold slot;omega)
  refine ⟨t,⟨?_,live,?_,?_,fun z hz => (w.away _ (fun hw => safe _ hw hz)).trans (h.stable _ hz)⟩,
    single ha h _ op bd ⟨rfl,rfl⟩ rfl ?_,snap.add ha w (by omega),sp',regs⟩
  · rw [show t.rip = _ from pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [show t.flags = _ from flags];exact h.df
  · apply frameDepth (j := 280 + 8*j) ha _ (by omega)
    rw [← Nat.add_assoc];exact sp'
  · exact congrArg (fun x => [DataAccess.mk true x 8]) ptr


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
