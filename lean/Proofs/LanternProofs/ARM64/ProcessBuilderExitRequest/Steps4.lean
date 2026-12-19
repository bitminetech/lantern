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

theorem stepKeyNext (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.keyNext idx k)) (hs : Here e m a s (.keyNext idx k)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.keyNext idx k)) ∧
      Segment e s t (blockLog e a (.keyNext idx k)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6,r7⟩ := runKeyNext ha he hp orig h g0 g1 g2 g3 g4 g5 g6 g7
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(k+4 ≠ 48) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩

theorem stepBeginAddress (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginAddress idx)) (hs : Here e m a s (.beginAddress idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.beginAddress idx)) ∧
      Segment e s t (blockLog e a (.beginAddress idx)) := by
  obtain ⟨h,orig,g0,g1,g2,g4,g5,g6⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r4,r5,r6,r7⟩ := runBeginAddress ha he hp orig h g0 g1 g2 g4 g5 g6
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,r0,r1,r2,r4,r5,r6,r7⟩

theorem stepOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner false idx pos acc)) (hs : Here e m a s (.owner false idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.owner false idx pos acc)) ∧
      Segment e s t (blockLog e a (.owner false idx pos acc)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6,r7⟩ := runOwner ha he hp orig h g0 g1 g2 g3 g4 g5 g6 g7
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(idx ≠ (item a false pos).builderIndex.toNat) from fun h => h test.symm)] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩
  · rename_i test
    rw [ite_eq_left (Ne.symm test)] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩

theorem stepPayCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit true idx pos acc)) (hs : Here e m a s (.credit true idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.credit true idx pos acc)) ∧
      Segment e s t (blockLog e a (.credit true idx pos acc)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6,r7⟩ := runPayCredit ha he hp orig h g0 g1 g2 g3 g4 g5 g6 g7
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

theorem stepValid (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.valid)) (hs : Here e m a s (.valid)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.valid)) ∧
      Segment e s t (blockLog e a (.valid)) := by
  obtain ⟨h,orig,g4⟩ := hs
  obtain ⟨t,ht,p,mem,r0⟩ := runValid ha he hp h g4
  rw [orig] at mem
  obtain ⟨fr,data⟩ := unchanged he mem
  exact ⟨t,⟨ht,fr,r0,data⟩,p⟩


end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
