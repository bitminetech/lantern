import LanternProofs.ProcessBuilderExitRequest.Stored
import LanternProofs.X86_64.ProcessBuilderExitRequest.Logs
namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


variable {path : Tape} {pos acc : Nat}

theorem stepBeginKey (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginKey idx)) (hs : Here e m a s (.beginKey idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.beginKey idx)) ∧
      Segment e s t (blockLog e a (.beginKey idx)) (blockData e a (.beginKey idx)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩ := runBeginKey ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩

theorem stepCheckDeposit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkDeposit idx)) (hs : Here e m a s (.checkDeposit idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.checkDeposit idx)) ∧
      Segment e s t (blockLog e a (.checkDeposit idx)) (blockData e a (.checkDeposit idx)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,gr8,gr9,gr10⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rr8,rr9,rr10⟩ := runCheckDeposit ha he hp orig h grdi grsi grdx gr8 gr9 gr10
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(¬active a idx) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rr8,rr9,rr10⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,rr8⟩

theorem stepBeginQueue (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginQueue idx)) (hs : Here e m a s (.beginQueue idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.beginQueue idx)) ∧
      Segment e s t (blockLog e a (.beginQueue idx)) (blockData e a (.beginQueue idx)) := by
  obtain ⟨h,orig,grdi,grdx,gr8,gr9,gr10⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩ := runBeginQueue ha he hp orig h grdi grdx gr8 gr9 gr10
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩

theorem stepBeginPay (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginPay idx acc)) (hs : Here e m a s (.beginPay idx acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.beginPay idx acc)) ∧
      Segment e s t (blockLog e a (.beginPay idx acc)) (blockData e a (.beginPay idx acc)) := by
  obtain ⟨h,orig,grdi,grdx,gr8,gr9,gr10,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩ := runBeginPay ha he hp orig h grdi grdx gr8 gr9 gr10 gr11
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩

theorem stepEpochAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.epochAt idx)) (hs : Here e m a s (.epochAt idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.epochAt idx)) ∧
      Segment e s t (blockLog e a (.epochAt idx)) (blockData e a (.epochAt idx)) := by
  obtain ⟨h,orig,grdi,grdx,gr8,gr9⟩ := hs
  obtain ⟨t,ht,p,mem,rr8,rr9,rrax⟩ := runEpochAt ha he hp orig h grdi grdx gr8 gr9
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    unfold cap at test
    rw [ite_eq_right (Nat.not_le_of_gt test)] at ht
    exact ⟨ht,mem.trans orig,rr8,rr9,rrax⟩
  · rename_i test
    unfold cap at test
    rw [ite_eq_left (Nat.le_of_not_lt test)] at ht
    exact ⟨ht,mem.trans orig,rr8⟩


end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
