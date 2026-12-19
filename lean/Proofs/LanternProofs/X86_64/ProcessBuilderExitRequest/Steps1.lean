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

theorem stepSearch (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.search idx)) (hs : Here e m a s (.search idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.search idx)) ∧
      Segment e s t (blockLog e a (.search idx)) (blockData e a (.search idx)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10⟩ := runSearch ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,rr8⟩
  · rename_i test
    rw [ite_eq_right test] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10⟩

theorem stepAdvance (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.advance idx)) (hs : Here e m a s (.advance idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.advance idx)) ∧
      Segment e s t (blockLog e a (.advance idx)) (blockData e a (.advance idx)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10⟩ := runAdvance ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10⟩

theorem stepAddressNext (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.addressNext idx k)) (hs : Here e m a s (.addressNext idx k)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.addressNext idx k)) ∧
      Segment e s t (blockLog e a (.addressNext idx k)) (blockData e a (.addressNext idx k)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,gr8,gr9,gr10,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rr8,rr9,rr10,rr11⟩ := runAddressNext ha he hp orig h grdi grsi grdx gr8 gr9 gr10 gr11
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(k+1 ≠ 20) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrdx,rr8,rr9,rr10⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rr8,rr9,rr10,rr11⟩

theorem stepBump (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.bump false idx pos acc)) (hs : Here e m a s (.bump false idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.bump false idx pos acc)) ∧
      Segment e s t (blockLog e a (.bump false idx pos acc)) (blockData e a (.bump false idx pos acc)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩ := runBump ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩

theorem stepBalance (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.balance idx acc)) (hs : Here e m a s (.balance idx acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.balance idx acc)) ∧
      Segment e s t (blockLog e a (.balance idx acc)) (blockData e a (.balance idx acc)) := by
  obtain ⟨h,orig,grdi,grdx,gr8,gr9,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrdx,rr8,rr9⟩ := runBalance ha he hp orig h grdi grdx gr8 gr9 gr11
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(acc ≠ 0) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrdx,rr8,rr9⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,rr8⟩


end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
