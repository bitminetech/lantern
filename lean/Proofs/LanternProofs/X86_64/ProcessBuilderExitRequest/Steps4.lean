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

theorem stepKeyNext (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.keyNext idx k)) (hs : Here e m a s (.keyNext idx k)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.keyNext idx k)) ∧
      Segment e s t (blockLog e a (.keyNext idx k)) (blockData e a (.keyNext idx k)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩ := runKeyNext ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(k+4 ≠ 48) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩

theorem stepBeginAddress (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginAddress idx)) (hs : Here e m a s (.beginAddress idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.beginAddress idx)) ∧
      Segment e s t (blockLog e a (.beginAddress idx)) (blockData e a (.beginAddress idx)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,gr8,gr9,gr10⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rr8,rr9,rr10,rr11⟩ := runBeginAddress ha he hp orig h grdi grsi grdx gr8 gr9 gr10
  refine ⟨t,?_,p⟩
  exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rr8,rr9,rr10,rr11⟩

theorem stepOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner false idx pos acc)) (hs : Here e m a s (.owner false idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.owner false idx pos acc)) ∧
      Segment e s t (blockLog e a (.owner false idx pos acc)) (blockData e a (.owner false idx pos acc)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩ := runOwner ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(idx ≠ (item a false pos).builderIndex.toNat) from fun h => h test.symm)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩
  · rename_i test
    rw [ite_eq_left (Ne.symm test)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩

theorem stepPayCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit true idx pos acc)) (hs : Here e m a s (.credit true idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.credit true idx pos acc)) ∧
      Segment e s t (blockLog e a (.credit true idx pos acc)) (blockData e a (.credit true idx pos acc)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩ := runPayCredit ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10 gr11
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

theorem stepValid (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.valid)) (hs : Here e m a s (.valid)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.valid)) ∧
      Segment e s t (blockLog e a (.valid)) (blockData e a (.valid)) := by
  obtain ⟨h,orig,gr8⟩ := hs
  obtain ⟨t,ht,p,mem,rrax⟩ := runValid ha he hp h gr8
  rw [orig] at mem
  obtain ⟨fr,data⟩ := unchanged he mem
  exact ⟨t,⟨ht,fr,rrax,data⟩,p⟩


end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
