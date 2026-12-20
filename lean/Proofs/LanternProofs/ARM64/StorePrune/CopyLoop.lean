import LanternProofs.ARM64.StorePrune.Iteration

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem Piece.nil (e : Setup) (a : Args) (s : State) :
    Piece e a s s []  0 :=
  ⟨(Block.nil e a s).run,(Block.nil e a s).valid,(Block.nil e a s).cost,(Block.nil e a s).unchanged⟩

theorem runCopy {f : Nat} {b : Lantern.Reference.Memory}
    (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (lt : j < i) (size : k+n = stride a.preset/8)
    (start : Remaining e m a f i j k n s) (inv : Lantern.Reference.StorePrune.Prefix b (bytes s) a i j (8 * k)) :
    ∃ t, Fixed e m a f i j t ∧ Piece e a s t (copyLog e a i j n k) (6*n+1) ∧ Moved b (bytes t) a i j := by
  induction n generalizing k s with
  | zero =>
    rw [Nat.add_zero] at size
    rw [size,(wordsFit a).2.2] at inv
    simp only [Remaining,ite_true] at start
    rw [copyLog]
    exact ⟨s,start,(Piece.nil _ _ _).relax (by decide),inv.complete⟩
  | succ n ih =>
    simp only [Remaining,Nat.succ_ne_zero,ite_false] at start
    obtain ⟨u,h,w,next⟩ := runWord ha he ok hi lt size start inv
    obtain ⟨t,r,v,done⟩ := ih (k:=k+1) (by omega) h next
    refine ⟨t,r,?_,done⟩
    rw [copyLog]
    exact (w.join v).relax (by omega)

end Lantern.Proofs.ARM64.StorePrune
