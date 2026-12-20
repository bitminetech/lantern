import LanternProofs.X86_64.StorePrune.Iteration

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Cpu} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem Piece.nil (e : Setup) (a : Args) (s : Cpu) :
    Piece e a s s [] []  0 :=
  ⟨(Block.nil e a s).run,(Block.nil e a s).valid,(Block.nil e a s).cost,(Block.nil e a s).unchanged⟩

theorem runCopy {f : Nat} {b : Lantern.Reference.Memory}
    (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (lt : j < i) (size : k+n = stride a.preset/8)
    (start : Remaining e m a f i j k n s) (inv : Lantern.Reference.StorePrune.Prefix b (bytes s) a i j (8 * k)) :
    ∃ t, Fixed e m a f i j t ∧ Piece e a s t (copyLog e a i j n k) (copyData a i j n k) (6*n+1) ∧ Moved b (bytes t) a i j := by
  induction n generalizing k s with
  | zero =>
    rw [Nat.add_zero] at size
    rw [size,(wordsFit a).2.2] at inv
    obtain ⟨h,grbx,gr12,grbp,gr14,gr13,gr15,gr8,gr9,grdx,gr10,grsi,grdi,grcx⟩ := start
    obtain ⟨u,hu,w,g,mu⟩ := op304End ha h grcx
    refine ⟨u,⟨hu,
      ((congrArg (fun x : Regs => x.get .rbx) g).trans (grbx)),
      ((congrArg (fun x : Regs => x.get .r12) g).trans (gr12)),
      ((congrArg (fun x : Regs => x.get .rbp) g).trans (grbp)),
      ((congrArg (fun x : Regs => x.get .r14) g).trans (gr14)),
      ((congrArg (fun x : Regs => x.get .r13) g).trans (gr13)),
      ((congrArg (fun x : Regs => x.get .r15) g).trans (gr15)),
      ((congrArg (fun x : Regs => x.get .r8) g).trans (gr8)),
      ((congrArg (fun x : Regs => x.get .r9) g).trans (gr9)),
      ((congrArg (fun x : Regs => x.get .rdx) g).trans (grdx)),
      ((congrArg (fun x : Regs => x.get .r10) g).trans (gr10))⟩,?_,by unfold bytes;rw [mu];exact inv.complete⟩
    rw [copyLog,copyData]
    exact ⟨w,fun _ h => False.elim (List.not_mem_nil h),Nat.le_refl _,fun _ _ => by unfold bytes;rw [mu]⟩
  | succ n ih =>
    unfold Remaining at start
    obtain ⟨u,h,w,next⟩ := runWord ha he ok hi lt size start inv
    obtain ⟨t,r,v,done⟩ := ih (k:=k+1) (by omega) h next
    refine ⟨t,r,?_,done⟩
    rw [copyLog,copyData]
    exact (w.join v).relax (by omega)

end Lantern.Proofs.X86_64.StorePrune
