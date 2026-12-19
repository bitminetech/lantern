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

theorem stepBeginKey (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginKey idx)) (hs : Here e m a s (.beginKey idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.beginKey idx)) ∧
      Segment e s t (blockLog e a (.beginKey idx)) := by
  obtain ⟨h,orig,g0,g1,g2,g3,g4,g5,g6⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6,r7⟩ := runBeginKey ha he hp orig h g0 g1 g2 g3 g4 g5 g6
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩

theorem stepCheckDeposit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkDeposit idx)) (hs : Here e m a s (.checkDeposit idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.checkDeposit idx)) ∧
      Segment e s t (blockLog e a (.checkDeposit idx)) := by
  obtain ⟨h,orig,g0,g1,g2,g4,g5,g6⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r4,r5,r6⟩ := runCheckDeposit ha he hp orig h g0 g1 g2 g4 g5 g6
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(¬active a idx) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,r0,r1,r2,r4,r5,r6⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,r4⟩

theorem stepBeginQueue (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginQueue idx)) (hs : Here e m a s (.beginQueue idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.beginQueue idx)) ∧
      Segment e s t (blockLog e a (.beginQueue idx)) := by
  obtain ⟨h,orig,g0,g2,g4,g5,g6⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6,r7⟩ := runBeginQueue ha he hp orig h g0 g2 g4 g5 g6
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩

theorem stepBeginPay (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginPay idx acc)) (hs : Here e m a s (.beginPay idx acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.beginPay idx acc)) ∧
      Segment e s t (blockLog e a (.beginPay idx acc)) := by
  obtain ⟨h,orig,g0,g2,g4,g5,g6,g7⟩ := hs
  obtain ⟨t,ht,p,mem,r0,r1,r2,r3,r4,r5,r6,r7⟩ := runBeginPay ha he hp orig h g0 g2 g4 g5 g6 g7
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,r0,r1,r2,r3,r4,r5,r6,r7⟩

theorem stepEpochAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.epochAt idx)) (hs : Here e m a s (.epochAt idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.epochAt idx)) ∧
      Segment e s t (blockLog e a (.epochAt idx)) := by
  obtain ⟨h,orig,g0,g2,g4,g5⟩ := hs
  obtain ⟨t,ht,p,mem,r4,r5,r8⟩ := runEpochAt ha he hp orig h g0 g2 g4 g5
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    unfold cap at test
    rw [ite_eq_right (Nat.not_le_of_gt test)] at ht
    exact ⟨ht,mem.trans orig,r4,r5,r8⟩
  · rename_i test
    unfold cap at test
    rw [ite_eq_left (Nat.le_of_not_lt test)] at ht
    exact ⟨ht,mem.trans orig,r4⟩


end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
