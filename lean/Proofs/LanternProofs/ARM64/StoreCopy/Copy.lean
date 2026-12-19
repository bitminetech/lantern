import LanternProofs.ARM64.StoreCopy.WalkWord
import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.WalkBulk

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

theorem runCopy (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (site : Site)
    (h : Ready e (baseOf site) s)
    (ptrs : Pointers s (region a site) 0) :
    ∃ t, Ready e (endOf site) t ∧
      Segment e s t (eventsLog e a (copyPath 64 a site)) ∧
      Moved s.mem.read8 t.mem.read8 (region a site).src (region a site).dst (region a site).len ∧
      Keeps s t ∧
      Pointers t (region a site) (region a site).len := by

  have vld := validRegion he en site
  let q := region a site
  obtain ⟨s1,h1,p1,b1,r1,t1⟩ :=
    runGate ha he vld h ptrs
  have multiple : q.len%8 = 0 := vld.length
  have eq : q.len = (region a site).len := rfl
  obtain ⟨s2,h2,p2,b2,r2,t2⟩ :=
    walkBulk ha he vld (n:=q.len/64) (idx:=0) (by omega) (by decide) h1 t1
  obtain ⟨s3,h3,p3,b3,r3,t3⟩ :=
    runTail ha he vld h2 t2
  obtain ⟨t,h4,p4,b4,r4,t4⟩ :=
    walkWord ha he vld (n:=q.len%64/8) (idx:=0+q.len/64*64) (by omega) (by omega)
      h3 t3
  rw [b1] at b2
  rw [b3] at b4
  have mv := vld.join he (i:=0) (n:=q.len/64*64) (k:=q.len%64/8*8) (by omega) b2 b4
  rw [show q.len/64*64+q.len%64/8*8 = (region a site).len by omega] at mv
  rw [show 0+q.len/64*64+q.len%64/8*8 = (region a site).len by omega] at t4
  refine ⟨t,h4,?_,mv,r1.trans (r2.trans (r3.trans r4)),t4⟩
  simp only [copyPath,appLog,Nat.zero_add] at p3 p4 ⊢
  exact p1.join (p2.join (p3.join p4))

end Lantern.Proofs.ARM64.StoreCopy
