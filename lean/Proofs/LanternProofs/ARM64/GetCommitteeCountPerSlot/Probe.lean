import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Assemble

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


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

def probeLog (e : Setup) (a : Args) := (startQueryLog e a ++ copyLog e) ++ endQueryLog e a

theorem setupFind (ha : Admitted e m a) (he : Entry m a) (present : a.cache ≠ 0)
    (h : Ready e (beforeCopy e 25) s) (anch : Anchor e a s)
    (before : Before (stack e.env) m s.mem.read8) (key : Key m s.mem.read8 a (area e)) :
    ∃ t, Ready e (findPC e) t ∧ Segment e s t (probeLog e a) ∧
      Anchor e a t ∧ get t 0 = addr (a.cache+24) ∧
      get t 1 = addr (area e+96) ∧ get t 2 = addr (area e+224) ∧
      Before (stack e.env) m t.mem.read8 ∧ Saved e s t ∧
      Query m t.mem.read8 a (area e+96) ∧ u64At t.mem.read8 (area e+232) = a.cache+24 := by
  have hc := he.cache
  rw [ite_eq_right present] at hc
  obtain ⟨s₁,h₁,l₁,left,cache,src,dst,first⟩ := startQuery ha he hc h anch before
  obtain ⟨s₂,h₂,l₂,next,sp,regs⟩ := copyKey ha hc h₁ first left.sp src dst
  have right : Anchor e a s₂ := ⟨sp.trans left.sp,
    (regs 19 (by decide) (by decide) (by decide)).trans left.state,
    (regs 20 (by decide) (by decide) (by decide)).trans left.ep,
    (regs 24 (by decide) (by decide) (by decide)).trans left.cache,
    (regs 22 (by decide) (by decide) (by decide)).trans left.out,
    (regs 18 (by decide) (by decide) (by decide)).trans left.k18⟩
  rw [show copyPC e+12 = beforeCopy e 45 by
    unfold copyPC beforeCopy;cases e.pr <;> rfl] at h₂
  obtain ⟨t,h₃,l₃,post⟩ := endQuery ha hc h₂ right next key
    ((regs 0 (by decide) (by decide) (by decide)).trans cache) ((regs 9 (by decide) (by decide) (by decide)).trans dst)
  exact ⟨t,h₃,(l₁.join l₂).join l₃,post⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
