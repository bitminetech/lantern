import LanternProofs.GetCommitteeCountPerSlot.Layout
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Callees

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



abbrev Ordered (l : Layout) (pr : Preset) :=
  l.Ordered .x86_64 105 166 189 (length pr)

def deltas (l : Layout) (pr : Preset) : Calls :=
  ⟨l.seed - (l.entry + addr (seedSite pr) + 5),
   l.key - (l.entry + addr (keySite pr) + 5),
   l.find - (l.entry + addr (findSite pr) + 5)⟩

structure Targets (l : Layout) (pr : Preset) : Prop where
  seedRange : lantern_get_seed.SignedRel32 (deltas l pr).seed
  keyRange : lantern_get_seed.SignedRel32 (deltas l pr).key
  findRange : lantern_get_seed.SignedRel32 (deltas l pr).find

theorem seedTarget (l : Layout) (pr : Preset) (_h : Targets l pr) :
    l.entry + addr (seedSite pr) + 5 + (deltas l pr).seed = l.seed := reaches _ _

theorem keyTarget (l : Layout) (pr : Preset) (_h : Targets l pr) :
    l.entry + addr (keySite pr) + 5 + (deltas l pr).key = l.key := reaches _ _

theorem findTarget (l : Layout) (pr : Preset) (_h : Targets l pr) :
    l.entry + addr (findSite pr) + 5 + (deltas l pr).find = l.find := reaches _ _

theorem inside (l : Layout) (pr : Preset) (h : Ordered l pr) :
    l.entry.toNat + (length pr) + Layout.shaSize .x86_64 ≤ l.base.toNat + l.size := by
  have last := h.last
  have nz : 0 < (length pr) := by cases pr <;> decide
  rw [Layout.entry,Layout.atNat h.fit (by omega)]
  omega

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
