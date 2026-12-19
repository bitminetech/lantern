import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.BulkStep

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

theorem walkBulk (ha : admitted e m a) (he : Entry m a) (vld : Valid a (region a site))
    (fuel : idx+n*64+(region a site).len%64 = (region a site).len) (al : idx%8 = 0)
    (h : Ready e (front site ((region a site).len-(idx))) s)
    (ptr : Pointers s (region a site) idx) :
    ∃ t, Ready e (baseOf site+11) t ∧
      Segment e s t (eventsLog e a (chunks 64 site n idx)) ∧
      Moved s.mem.read8 t.mem.read8 ((region a site).src + idx) ((region a site).dst + idx) (n*64) ∧
      Keeps s t ∧
      Pointers t (region a site) (idx+n*64) := by
  induction n generalizing idx s with
  | zero =>
    have z : (region a site).len - idx < 64 := by omega
    rw [front,ite_eq_left z] at h
    exact ⟨s,h,fun _ _ w => w,Moved.empty ..,Keeps.refl,ptr⟩
  | succ n ih =>
    have hi : idx+64 ≤ (region a site).len := by omega
    rw [front,ite_eq_right (by omega)] at h
    obtain ⟨s1,h1,p1,m1,r1,t1⟩ :=
      runBulk ha he vld hi al h ptr
    obtain ⟨t,h2,p2,m2,r2,t2⟩ :=
      ih (idx:=idx+64) (by omega) (by omega) h1 t1
    have mv := vld.join he (i:=idx) (n:=64) (k:=n*64) (by omega) m1 m2
    rw [show 64+n*64 = (n+1)*64 by omega] at mv
    rw [show idx+64+n*64 = idx+(n+1)*64 by omega] at t2
    exact ⟨t,h2,p1.join p2,mv,r1.trans r2,t2⟩

end Lantern.Proofs.ARM64.StoreCopy
