import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Edges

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

variable {l : List Event}

theorem Computation.safe (ha : Admitted e m a) (he : Entry m a)
    (c : Computation e m a s t l) : Safe e a l := by
  cases c with
  | direct _ => exact (safeTestCache ha he).join (safeFallback ha he)
  | overflow _ _ seeded =>
    exact ((safeTestCache ha he).join (seeded.safe ha he)).join (safeFallback ha he)
  | checked present _ seeded keyed searched pick =>
    have hc : Cache m a := by simpa only [ite_eq_right present] using he.cache
    exact ((((safeTestCache ha he).join (seeded.safe ha he)).join (keyed.safe ha he)).join
      (searched.safe ha he hc)).join (safeLookup ha he pick)

theorem Execution.safe (ha : Admitted e m a) (he : Entry m a)
    (h : Execution e m a l) : Safe e a l := by
  cases h with
  | short _ => exact (safeBegin ha he).join ((safeEnd ha he true).join (safeReturn ha he true))
  | full _ performed => exact (safeBegin ha he).join ((performed.safe ha he).join
      ((safeEnd ha he false).join (safeReturn ha he false)))

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
