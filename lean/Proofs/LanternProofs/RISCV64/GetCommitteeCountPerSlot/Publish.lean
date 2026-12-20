import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Return


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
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
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

open ForkDataRoot (Put)
theorem status0 (ha : Admitted e m a) (h : Ready e (finalPos e 16) u s)
    (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (restorePC e false 0) v t ∧ Segment e u s v t [quiet e (finalPos e 16)] ∧
      Put s t 10 0 := by
  exact write16 ha h (by unfold finalPos;cases e.pr <;> decide) (by unfold finalPos;cases e.pr <;> decide) (by unfold finalPos;cases e.pr <;> decide) i426
    (by unfold finalPos;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold finalPos;cases e.pr <;> exact decode426 _ _ _ h.board)
    (lantern_seen_size.retireCLi u s h.agree h.board 10 0) rfl 10 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem status1 (ha : Admitted e m a) (h : Ready e (shortPC e) u s)
    (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (restorePC e true 0) v t ∧ Segment e u s v t [quiet e (shortPC e)] ∧
      Put s t 10 1 := by
  exact write16 ha h (by unfold shortPC;cases e.pr <;> decide) (by unfold shortPC;cases e.pr <;> decide) (by unfold shortPC;cases e.pr <;> decide) i454
    (by unfold shortPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold shortPC;cases e.pr <;> exact decode454 _ _ _ h.board)
    (lantern_seen_size.retireCLi u s h.agree h.board 10 1) rfl 10 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)


theorem outKept (ha : Admitted e m a) (sec : Secured e s)
    (w : Stored s.mem t.mem a.out 8 (answer m a)) : Secured e t := by
  apply sec.keep
  intro j hj
  have fit := stackFit (p := frame e+240) (n := 88) ha (by omega) (by omega)
  have ins : Within (frame e+240) 88 (addr (frame e+240+j)) := by
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
    omega
  exact w.away _ ((space ha).apart _ (stacked ha (by omega) (by omega) _ ins)).2.2

theorem answerFit (m : Lantern.Reference.Memory) (a : Args) : answer m a < 2^64 := by
  unfold answer
  exact (count a.preset m a.state a.epoch).toBitVec.isLt

theorem output (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (finalPos e 12) u s) {s₀ : CPU} (c : Calculated e m a s₀ s) :
    ∃ v t, Ready e (finalPos e 16) v t ∧ Segment e u s v t [rwEvent e (finalPos e 12) true a.out 8] ∧
      (∀ j, t.reg j = s.reg j) ∧ Stored s.mem t.mem a.out 8 (answer m a) := by
  exact dataWrite ha h c.sp (by unfold finalPos;cases e.pr <;> decide)
    (by unfold finalPos;cases e.pr <;> decide) 5 20 0
    (by unfold finalPos;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold finalPos;cases e.pr <;> exact decode422 _ _ _ h.board)
    he.outputFit he.outputAligned (fun p hp => (ha.entry.writePerm p hp).2) (space ha).out
    (by rw [c.out];exact BitVec.add_zero _) (answerFit m a) c.value

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
