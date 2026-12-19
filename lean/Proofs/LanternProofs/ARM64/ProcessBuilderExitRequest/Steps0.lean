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

theorem stepInit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.init)) (hs : Here e m a s (.init)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.init)) ∧
      Segment e s t (blockLog e a (.init)) := by
  obtain ⟨h,orig,g0,g1,g2,g4⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6⟩ := runInit ha he hp orig h g0 g1 g2 g4
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6⟩

theorem stepHit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.hit idx)) (hs : Here e m a s (.hit idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.hit idx)) ∧
      Segment e s t (blockLog e a (.hit idx)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r4,r5,r6⟩ := runHit ha he hp orig h g0 g1 g2 g3 g4 g5 g6
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,r0,r1,r2,r4,r5,r6⟩

theorem stepAddressAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.addressAt idx k)) (hs : Here e m a s (.addressAt idx k)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.addressAt idx k)) ∧
      Segment e s t (blockLog e a (.addressAt idx k)) := by
  obtain ⟨h,orig,g0,g1,g2,g4,g5,g6,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r4,r5,r6,r7⟩ := runAddressAt ha he hp orig h g0 g1 g2 g4 g5 g6 g7
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(byte a idx k ≠ source a k) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r4,r5,r6,r7⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,r4⟩

theorem stepCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit false idx pos acc)) (hs : Here e m a s (.credit false idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.credit false idx pos acc)) ∧
      Segment e s t (blockLog e a (.credit false idx pos acc)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6,r7⟩ := runCredit ha he hp orig h g0 g1 g2 g3 g4 g5 g6 g7
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    unfold cap at test
    rw [ite_eq_right (Nat.not_le_of_gt test)] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩
  · rename_i test
    unfold cap at test
    rw [ite_eq_left (Nat.le_of_not_lt test)] at ht
    exact ⟨ht,mem.trans orig,r4⟩

theorem stepPayBump (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.bump true idx pos acc)) (hs : Here e m a s (.bump true idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.bump true idx pos acc)) ∧
      Segment e s t (blockLog e a (.bump true idx pos acc)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6,r7⟩ := runPayBump ha he hp orig h g0 g1 g2 g3 g4 g5 g6 g7
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(pos+1 ≠ length a) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,r0,r2,r4,r5,r7⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩

theorem stepInvalid (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.invalid)) (hs : Here e m a s (.invalid)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.invalid)) ∧
      Segment e s t (blockLog e a (.invalid)) := by
  obtain ⟨h,orig,g4⟩ := hs
  obtain ⟨t,ht,p,mem,r0⟩ := runInvalid ha he hp orig h g4
  rw [orig] at mem
  obtain ⟨fr,data⟩ := overflow he mem
  exact ⟨t,⟨ht,fr,r0,data⟩,p⟩


end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
