import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Restore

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

open Lantern.Proofs.ARM64.lantern_app_store_slot (retStep)
def returnEvent (e : Setup) (bad : Bool) : Event :=
  ⟨atPC e (restorePC e bad 6),e.state.sp,[],none⟩

theorem finish (ha : Admitted e m a) (bad : Bool)
    (h : Ready e (restorePC e bad 6) s) (r : Restored e s) :
    ∃ f, DWalk e.env.prog e.env.mkEvent 0 s f [returnEvent e bad] ∧
      Returned e.env f ∧ f.mem = s.mem ∧ get f 0 = get s 0 := by
  have hi : restorePC e bad 6 < length e.pr / 4 := by
    unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> decide
  have op : inst e (restorePC e bad 6) = retInst := by
    unfold inst restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> rfl
  have hf := (fetch ha h hi).trans (congrArg some op)
  have run : DWalk e.env.prog e.env.mkEvent 0 s (s.setPC (get s 30)) [returnEvent e bad] := by
    have evr : e.env.mkEvent retInst s = returnEvent e bad :=
      Event.mk.injEq .. |>.mpr ⟨h.pc,r.sp,rfl,rfl⟩
    rw [← evr,← retStep e.env.prog s]
    exact .last h.running hf rfl h.running
  refine ⟨_,run,⟨r.k30,r.sp,?_,r.k18⟩,rfl,rfl⟩
  intro k lo hi'
  change get s k = get e.state k
  interval_cases k
  · exact r.k19
  · exact r.k20
  · exact r.k21
  · exact r.k22
  · exact r.k23
  · exact r.k24
  · exact r.k25
  · exact r.k26
  · exact r.k27
  · exact r.k28
  · exact r.k29

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
