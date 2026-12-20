import LanternProofs.GetCommitteeCountPerSlot.Space
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Machine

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



variable {e : Setup} {a : Args} {m b : Lantern.Reference.Memory} {p : Lantern.Reference.Address} {i j n : Nat}

def top (e : Setup) := e.state.sp.toNat
def frame (e : Setup) := top e - 336
def area (e : Setup) := frame e + 96

theorem limits (h : Admitted e m a) :
    976 ≤ top e ∧ top e ≤ 2^64 ∧ top e % 16 = 0 := by

  exact ⟨h.entry.stackRoom,Nat.le_of_lt e.state.sp.isLt,h.entry.spAligned⟩

theorem stackRange (_h : Admitted e m a) :
    stack e.env p ↔ top e - 976 ≤ p.toNat ∧ p.toNat < top e := by
  rfl

theorem inFrame (h : Admitted e m a) (hp : Within (frame e) 336 p) : stack e.env p := by
  have := limits h
  apply (stackRange h).2
  unfold Within frame at hp
  omega

theorem space (h : Admitted e m a) :
    Space a (stack e.env) (image e.env) (area e) := by
  obtain ⟨lo,hi,al⟩ := limits h
  refine ⟨?_,?_,?_,h.entry.stackApart,h.entry.dataApart⟩
  · unfold area frame;omega
  · unfold Fits area frame;omega
  · intro p hp
    apply inFrame h
    unfold Within area at hp
    unfold Within;omega

theorem room (h : Admitted e m a) (he : Entry m a) : Local a (area e) :=
  (space h).localArea he

theorem frameFit (h : Admitted e m a) : Fits (frame e) 336 := by
  have := limits h
  unfold Fits frame;omega

theorem frameAligned (h : Admitted e m a) : frame e % 16 = 0 := by
  have := limits h
  unfold frame;omega

theorem bodyFit (h : Admitted e m a) : Fits e.layout.entry.toNat (length e.pr) := by
  have fit := h.layout.fit
  have last := h.layout.last
  have sha : Layout.shaSize .arm64 = 896 := rfl
  rw [sha] at last
  rw [Layout.entry,Layout.atNat fit (by omega)]
  unfold Fits at *
  omega

theorem bodyInside (h : Admitted e m a) (hp : Within e.layout.entry.toNat (length e.pr) p) :
    image e.env p := by

  exact Layout.within h.layout.fit (by have := h.layout.last;omega) hp


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
