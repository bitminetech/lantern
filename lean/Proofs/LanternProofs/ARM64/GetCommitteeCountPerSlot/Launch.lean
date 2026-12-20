import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Invoke

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


def branchEvent (e : Setup) (i : Nat) (dest : BitVec 64) : Event :=
  ⟨atPC e i,addr (frame e),[],some dest⟩

theorem launch (ha : Admitted e m a) (h : Ready e i s)
    (hi : i < length e.pr / 4) (sp : s.sp = addr (frame e))
    (d dest : BitVec 64) (op : inst e i = .bl d) (go : atPC e i + d = dest) :
    ∃ t, Calling e t ∧ t.pc = dest ∧ get t 30 = atPC e (i+1) ∧ t.mem = s.mem ∧
      (∀ k, k < 30 → get t k = get s k) ∧
      ∀ ⦃f l⦄, Continuation e t f l → Segment e s f (branchEvent e i dest :: l) := by
  have target := (congrArg (· + d) h.pc).trans go
  let t := (put s 30 (s.pc+4)).setPC dest
  have act : e.env.prog.evalInst (.bl d) s = t := by
    unfold t;rw [← target];rfl
  refine ⟨t,⟨h.running,sp,h.stable,reload ha t h.stable⟩,rfl,?_,rfl,?_,?_⟩
  · unfold t;rw [getPc,getPutSame _ _ _ (by decide)];exact forward h.pc
  · intro k hk
    unfold t;rw [getPc,getPutOther]
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  · intro f l child last tail rest
    have code := (fetch ha h hi).trans (congrArg some op)
    have eventEq : e.env.mkEvent (.bl d) s = branchEvent e i dest := by
      exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,congrArg some target⟩
    rw [List.cons_append,← eventEq]
    apply DWalk.step h.running code (by simp [isReturn])
    rw [act];exact child rest

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
