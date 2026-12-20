import LanternProofs.RISCV64.StorePrune.Iteration

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem Piece.nil (e : Setup) (a : Args) (s : Final) :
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

end Lantern.Proofs.RISCV64.StorePrune
