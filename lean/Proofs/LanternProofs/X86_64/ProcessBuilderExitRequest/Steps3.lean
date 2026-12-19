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

theorem stepKeyAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.keyAt idx k)) (hs : Here e m a s (.keyAt idx k)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.keyAt idx k)) ∧
      Segment e s t (blockLog e a (.keyAt idx k)) (blockData e a (.keyAt idx k)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩ := runKeyAt ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(key a idx k ≠ want a k) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10⟩

theorem stepCheckExit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkExit idx)) (hs : Here e m a s (.checkExit idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.checkExit idx)) ∧
      Segment e s t (blockLog e a (.checkExit idx)) (blockData e a (.checkExit idx)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,gr8,gr9,gr10⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rr8,rr9,rr10⟩ := runCheckExit ha he hp orig h grdi grsi grdx gr8 gr9 gr10
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(¬far a idx) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rr8,rr9,rr10⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,rr8⟩

theorem stepQueue (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.queue idx pos acc)) (hs : Here e m a s (.queue idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.queue idx pos acc)) ∧
      Segment e s t (blockLog e a (.queue idx pos acc)) (blockData e a (.queue idx pos acc)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩ := runQueue ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrdx,rr8,rr9,rr10,rr11⟩
  · rename_i test
    rw [ite_eq_right test] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩

theorem stepPayOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner true idx pos acc)) (hs : Here e m a s (.owner true idx pos acc)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.owner true idx pos acc)) ∧
      Segment e s t (blockLog e a (.owner true idx pos acc)) (blockData e a (.owner true idx pos acc)) := by
  obtain ⟨h,orig,grdi,grsi,grdx,grcx,gr8,gr9,gr10,gr11⟩ := hs
  obtain ⟨t,ht,p,mem,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩ := runPayOwner ha he hp orig h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  refine ⟨t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(idx ≠ (item a true pos).builderIndex.toNat) from fun h => h test.symm)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩
  · rename_i test
    rw [ite_eq_left (Ne.symm test)] at ht
    exact ⟨ht,mem.trans orig,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rr10,rr11⟩

theorem stepWrite (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.write idx)) (hs : Here e m a s (.write idx)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.write idx)) ∧
      Segment e s t (blockLog e a (.write idx)) (blockData e a (.write idx)) := by
  obtain ⟨h,orig,gr8,gr9,grax⟩ := hs
  obtain ⟨t,ht,p,mem,rr8⟩ := runWrite ha he hp orig h gr8 gr9 grax
  rw [orig] at mem
  obtain ⟨b,hb,pb,wb,ret⟩ := runValid ha he True.intro ht rr8
  obtain ⟨fr,data⟩ := updateState he hp mem wb
  exact ⟨b,⟨hb,fr,ret,data⟩,p.join pb⟩


end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
