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

theorem stepInit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.init)) (hs : Here e m a s (.init)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.init)) ∧
      Segment e s t (blockLog e a (.init)) (blockData e a (.init)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,gr8⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10⟩ := runInit ha he hp orig h grdi grsi grdx gr8
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10⟩

theorem stepHit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.hit idx)) (hs : Here e m a s (.hit idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.hit idx)) ∧
      Segment e s t (blockLog e a (.hit idx)) (blockData e a (.hit idx)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rr8,rr9,rr10⟩ := runHit ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rr8,rr9,rr10⟩

theorem stepAddressAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.addressAt idx k)) (hs : Here e m a s (.addressAt idx k)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.addressAt idx k)) ∧
      Segment e s t (blockLog e a (.addressAt idx k)) (blockData e a (.addressAt idx k)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,gr8,gr9,gr10,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rr8,rr9,rr10,rr11⟩ := runAddressAt ha he hp orig h grdi grsi grdx gr8 gr9 gr10 gr11
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(byte a idx k ≠ source a k) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rr8,rr9,rr10,rr11⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,rr8⟩

theorem stepCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit false idx pos acc)) (hs : Here e m a s (.credit false idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.credit false idx pos acc)) ∧
      Segment e s t (blockLog e a (.credit false idx pos acc)) (blockData e a (.credit false idx pos acc)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩ := runCredit ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    unfold cap at test
    rw [ite_eq_right (Nat.not_le_of_gt test)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩
  · rename_i test
    unfold cap at test
    rw [ite_eq_left (Nat.le_of_not_lt test)] at ht
    exact ⟨ht,mem.trans orig,rr8⟩

theorem stepPayBump (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.bump true idx pos acc)) (hs : Here e m a s (.bump true idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.bump true idx pos acc)) ∧
      Segment e s t (blockLog e a (.bump true idx pos acc)) (blockData e a (.bump true idx pos acc)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩ := runPayBump ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(pos+1 ≠ length a) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrdx,rr8,rr9,rr11⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩

theorem stepInvalid (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.invalid)) (hs : Here e m a s (.invalid)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.invalid)) ∧
      Segment e s t (blockLog e a (.invalid)) (blockData e a (.invalid)) := by
  obtain ⟨h,orig,gr8⟩ := hs
  obtain ⟨t,ht,p,mem,rrax⟩ := runInvalid ha he hp orig h gr8
  rw [orig] at mem
  obtain ⟨fr,data⟩ := overflow he mem
  exact ⟨t,⟨ht,fr,rrax,data⟩,p⟩


end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
