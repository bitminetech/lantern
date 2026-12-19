import LanternProofs.ProcessBuilderExitRequest.Stored
import LanternProofs.ARM64.ProcessBuilderExitRequest.Logs
namespace Lantern.Proofs.ARM64.ProcessBuilderExitRequest

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.ProcessBuilderExitRequest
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

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


variable {path : Tape} {pos acc : Nat}

theorem stepSearch (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.search idx)) (hs : Here e m a s (.search idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.search idx)) ∧
      Segment e s t (blockLog e a (.search idx)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6⟩ := runSearch ha he hp orig h g0 g1 g2 g3 g4 g5 g6
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,r4⟩
  · rename_i test
    rw [ite_eq_right test] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6⟩

theorem stepAdvance (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.advance idx)) (hs : Here e m a s (.advance idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.advance idx)) ∧
      Segment e s t (blockLog e a (.advance idx)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6⟩ := runAdvance ha he hp orig h g0 g1 g2 g3 g4 g5 g6
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6⟩

theorem stepAddressNext (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.addressNext idx k)) (hs : Here e m a s (.addressNext idx k)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.addressNext idx k)) ∧
      Segment e s t (blockLog e a (.addressNext idx k)) := by
  obtain ⟨h,orig,g0,g1,g2,g4,g5,g6,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r4,r5,r6,r7⟩ := runAddressNext ha he hp orig h g0 g1 g2 g4 g5 g6 g7
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(k+1 ≠ 20) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,r0,r2,r4,r5,r6⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r4,r5,r6,r7⟩

theorem stepBump (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.bump false idx pos acc)) (hs : Here e m a s (.bump false idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.bump false idx pos acc)) ∧
      Segment e s t (blockLog e a (.bump false idx pos acc)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6,r7⟩ := runBump ha he hp orig h g0 g1 g2 g3 g4 g5 g6 g7
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩

theorem stepBalance (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.balance idx acc)) (hs : Here e m a s (.balance idx acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.balance idx acc)) ∧
      Segment e s t (blockLog e a (.balance idx acc)) := by
  obtain ⟨h,orig,g0,g2,g4,g5,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r2,r4,r5⟩ := runBalance ha he hp orig h g0 g2 g4 g5 g7
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(acc ≠ 0) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,r0,r2,r4,r5⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,r4⟩


end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
