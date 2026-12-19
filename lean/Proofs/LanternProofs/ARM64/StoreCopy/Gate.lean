import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.Pointers

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.StoreCopy
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

variable {site : Site}

def front (site : Site) (n : Nat) :=
  if n < 64 then baseOf site+11 else baseOf site+2

def rear (site : Site) (n : Nat) :=
  if n = 0 then endOf site else baseOf site+12

theorem runGate (ha : admitted e m a) (he : Entry m a)
    (vld : Valid a (region a site)) (h : Ready e (baseOf site) s)
    (ptr : Pointers s (region a site) idx) :
    ∃ t, Ready e (front site ((region a site).len - idx)) t ∧
      Segment e s t (gateLog e a site) ∧
      t.mem.read8 = s.mem.read8 ∧
      Keeps s t ∧ Pointers t (region a site) idx := by
  have small : ((region a site).len - idx) < 2^64 := by have := (vld.fits he).2.2;omega
  obtain ⟨s1,h1,p0,flags,m0,r0⟩ := compareImm ha h (by cases site <;> decide) 3 64 (by cases site <;> rfl)
  obtain ⟨t,h2,p1,m1,r1⟩ := branch ha h1 (by cases site <;> decide) .CC 40 (j:=baseOf site+11)
    (by cases site <;> unfold atPC <;> rw [BitVec.add_assoc] <;> rfl) (by cases site <;> rfl)
    (((region a site).len - idx) < 64) (by rw [flags,subZero,ptr.len,addrVal small];rfl)
  have eq (j : Nat) := (r1 j).trans (r0 j)
  refine ⟨t,h2,p0.join p1,by rw [m1,m0],⟨eq _,eq _,eq _,eq _,eq _⟩,
    ⟨(eq _).trans ptr.src,(eq _).trans ptr.dst,(eq _).trans ptr.len⟩⟩

theorem runTail (ha : admitted e m a) (he : Entry m a)
    (vld : Valid a (region a site)) (h : Ready e (baseOf site+11) s)
    (ptr : Pointers s (region a site) idx) :
    ∃ t, Ready e (rear site ((region a site).len - idx)) t ∧
      Segment e s t (tailLog e a site) ∧
      t.mem.read8 = s.mem.read8 ∧
      Keeps s t ∧ Pointers t (region a site) idx := by
  have small : ((region a site).len - idx) < 2^64 := by have := (vld.fits he).2.2;omega
  obtain ⟨t,h1,p0,m0,eq⟩ := cbz ha h (by cases site <;> decide) (j:=endOf site) 3 28
    (by cases site <;> unfold atPC <;> rw [BitVec.add_assoc] <;> rfl) (by cases site <;> rfl)
    (((region a site).len - idx) = 0) (by rw [ptr.len];exact addrZero small)
  exact ⟨t,h1,p0,by rw [m0],⟨eq _,eq _,eq _,eq _,eq _⟩,
    ⟨(eq _).trans ptr.src,(eq _).trans ptr.dst,(eq _).trans ptr.len⟩⟩

end Lantern.Proofs.ARM64.StoreCopy
