import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.Safe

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

theorem clear (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (lo : a.count ≤ idx) (fuel : idx+n = a.validators)
    (prg : Progress m a s.mem.read8 idx)
    (h : Ready e (if idx < a.validators then 94 else 101) s)
    (g5 : get s 5 = addr (a.validators - idx))
    (g7 : get s 7 = addr (cell a idx))
    (g4 : get s 4 = addr (2^64-1)) :
    ∃ t, Ready e 101 t ∧
      Segment e s t (eventsLog e a (clearCells n idx)) ∧
      Progress m a t.mem.read8 a.validators := by
  induction n generalizing idx s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    rw [Nat.add_zero] at fuel
    rw [fuel] at prg
    exact ⟨s,h,fun _ _ w => w,prg⟩
  | succ n ih =>
    have hi : idx < a.validators := by omega
    rw [ite_eq_left hi] at h
    obtain ⟨s1,h1,p1,b1,v1_5,v1_7,v1_4⟩ := runBlank0 ha he en hi h g5 g7 g4
    obtain ⟨s2,h2,p2,b2,v2_5,v2_7,v2_4⟩ := runBlank1 ha he en hi h1 v1_5 v1_7 v1_4
    obtain ⟨s3,h3,p3,b3,v3_5,v3_7,v3_4⟩ := runBlank2 ha he en hi h2 v2_5 v2_7 v2_4
    obtain ⟨s4,h4,p4,b4,v4_5,v4_7,v4_4⟩ := runBlank3 ha he en hi h3 v3_5 v3_7 v3_4
    obtain ⟨s5,h5,p5,b5,v5_5,v5_7,v5_4⟩ := runNext ha he en hi h4 v4_5 v4_7 v4_4
    have fit : Fits (cell a idx) 32 := by
      have := bounds he
      have := enough en
      unfold Fits cell StoreSize.validatorStride
      omega
    have z := filled fit b1 b2 b3 b4
    have next : Progress m a s5.mem.read8 (idx+1) := by
      rw [b5];exact prg.push he en lo hi z.1 z.2
    obtain ⟨s6,h6,p6,b6⟩ := ih (idx:=idx+1) (by omega) (by omega) next h5 v5_5 v5_7 v5_4
    exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6⟩

theorem complete (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (prg : Progress m a s.mem.read8 a.count)
    (h : Ready e 92 s)
    (g5 : get s 5 = addr (a.validators-a.count))
    (g7 : get s 7 = addr (cell a a.count)) :
    ∃ t, Ready e 101 t ∧
      Segment e s t (eventsLog e a (spare a)) ∧
      Progress m a t.mem.read8 a.validators := by
  obtain ⟨s1,h1,p1,b1,v1_5,v1_7⟩ := runCheck ha he en h g5 g7
  rw [spare]
  by_cases done : a.count = a.validators
  · rw [ite_eq_left done] at h1 ⊢
    exact ⟨s1,h1,p1,by rw [b1,← done];exact prg⟩
  rw [ite_eq_right done] at h1 ⊢
  obtain ⟨s2,h2,p2,b2,v2_5,v2_7,v2_4⟩ := runInit ha he h1 v1_5 v1_7
  have next : Progress m a s2.mem.read8 a.count := by rw [b2,b1];exact prg
  have lt : a.count < a.validators := by have := en.2.1;omega
  obtain ⟨s3,h3,p3,b3⟩ := clear ha he en (idx:=a.count) (n:=a.validators-a.count)
    (by omega) (by omega) next (by rw [ite_eq_left lt];exact h2) v2_5 v2_7 v2_4
  exact ⟨s3,h3,p1.join (p2.join (p3)),b3⟩

end Lantern.Proofs.ARM64.StoreCopy
