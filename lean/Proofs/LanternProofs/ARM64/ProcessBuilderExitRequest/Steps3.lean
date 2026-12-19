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

theorem stepKeyAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.keyAt idx k)) (hs : Here e m a s (.keyAt idx k)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.keyAt idx k)) ∧
      Segment e s t (blockLog e a (.keyAt idx k)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6,r7⟩ := runKeyAt ha he hp orig h g0 g1 g2 g3 g4 g5 g6 g7
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(key a idx k ≠ want a k) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6⟩

theorem stepCheckExit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkExit idx)) (hs : Here e m a s (.checkExit idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.checkExit idx)) ∧
      Segment e s t (blockLog e a (.checkExit idx)) := by
  obtain ⟨h,orig,g0,g1,g2,g4,g5,g6⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r4,r5,r6⟩ := runCheckExit ha he hp orig h g0 g1 g2 g4 g5 g6
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(¬far a idx) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r4,r5,r6⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,r4⟩

theorem stepQueue (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.queue idx pos acc)) (hs : Here e m a s (.queue idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.queue idx pos acc)) ∧
      Segment e s t (blockLog e a (.queue idx pos acc)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6,r7⟩ := runQueue ha he hp orig h g0 g1 g2 g3 g4 g5 g6 g7
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,r0,r2,r4,r5,r6,r7⟩
  · rename_i test
    rw [ite_eq_right test] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩

theorem stepPayOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner true idx pos acc)) (hs : Here e m a s (.owner true idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.owner true idx pos acc)) ∧
      Segment e s t (blockLog e a (.owner true idx pos acc)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6,r7⟩ := runPayOwner ha he hp orig h g0 g1 g2 g3 g4 g5 g6 g7
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(idx ≠ (item a true pos).builderIndex.toNat) from fun h => h test.symm)] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩
  · rename_i test
    rw [ite_eq_left (Ne.symm test)] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩

theorem stepWrite (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.write idx)) (hs : Here e m a s (.write idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.write idx)) ∧
      Segment e s t (blockLog e a (.write idx)) := by
  obtain ⟨h,orig,g4,g5,g8⟩ := hs
  obtain ⟨t,ht,p,mem,r4⟩ := runWrite ha he hp orig h g4 g5 g8
  rw [orig] at mem
  obtain ⟨b,hb,pb,wb,ret⟩ := runValid ha he True.intro ht r4
  obtain ⟨fr,data⟩ := updateState he hp mem wb
  exact ⟨b,⟨hb,fr,ret,data⟩,p.join pb⟩


end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
