import LanternProofs.GetCommitteeCountPerSlot.Layout
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Callees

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



abbrev Ordered (l : Layout) (pr : Preset) :=
  l.Ordered .arm64 104 180 276 (length pr)

def deltas (l : Layout) (pr : Preset) : Calls :=
  ⟨l.seed - (l.entry + addr (seedSite pr)),
   l.key - (l.entry + addr (keySite pr)),
   l.find - (l.entry + addr (findSite pr))⟩

structure Targets (l : Layout) (pr : Preset) : Prop where
  seedRange : ((imm (deltas l pr).seed).signExtend 64 <<< 2) = (deltas l pr).seed
  keyRange : ((imm (deltas l pr).key).signExtend 64 <<< 2) = (deltas l pr).key
  findRange : ((imm (deltas l pr).find).signExtend 64 <<< 2) = (deltas l pr).find

theorem seedTarget (l : Layout) (pr : Preset) (h : Targets l pr) :
    l.entry + addr (seedSite pr) + ((imm (deltas l pr).seed).signExtend 64 <<< 2) = l.seed :=
  reaches _ _ h.seedRange

theorem keyTarget (l : Layout) (pr : Preset) (h : Targets l pr) :
    l.entry + addr (keySite pr) + ((imm (deltas l pr).key).signExtend 64 <<< 2) = l.key :=
  reaches _ _ h.keyRange

theorem findTarget (l : Layout) (pr : Preset) (h : Targets l pr) :
    l.entry + addr (findSite pr) + ((imm (deltas l pr).find).signExtend 64 <<< 2) = l.find :=
  reaches _ _ h.findRange

theorem inside (l : Layout) (pr : Preset) (h : Ordered l pr) :
    l.entry.toNat + (length pr) + Layout.shaSize .arm64 ≤ l.base.toNat + l.size := by
  have last := h.last
  have nz : 0 < (length pr) := by cases pr <;> decide
  rw [Layout.entry,Layout.atNat h.fit (by omega)]
  omega

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
