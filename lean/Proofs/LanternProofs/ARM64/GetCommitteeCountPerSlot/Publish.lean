import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Return

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

open Lantern.Proofs.ARM64.lantern_app_store_slot (movZStep)
theorem status0 (ha : Admitted e m a) (h : Ready e (pos e 17) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e (restorePC e false 0) t ∧ Segment e s t [ev e (pos e 17)] ∧
      get t 0 = 0 ∧ (∀ k, k < 31 → k ≠ 0 → get t k = get s k) ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold pos beginAt;cases e.pr <;> decide) (op := movZ 0 0) (by unfold inst;unfold pos beginAt;cases e.pr <;> rfl) rfl rfl
    0 (by decide) 0 (by rw [movZStep];rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem status1 (ha : Admitted e m a) (h : Ready e (shortPC e) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e (restorePC e true 0) t ∧ Segment e s t [ev e (shortPC e)] ∧
      get t 0 = 1 ∧ (∀ k, k < 31 → k ≠ 0 → get t k = get s k) ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold shortPC;cases e.pr <;> decide) (op := movZ 0 1) (by unfold inst;unfold shortPC;cases e.pr <;> rfl) rfl rfl
    0 (by decide) 1 (by rw [movZStep];rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)


theorem outKept (ha : Admitted e m a) (sec : Secured e s)
    (w : Stored s.mem.read8 t.mem.read8 a.out 8 (answer m a)) : Secured e t := by
  apply sec.keep
  intro j hj
  have fit := stackFit (p := frame e+0) (n := 96) ha (by omega) (by omega)
  have ins : Within (frame e+0) 96 (addr (frame e+0+j)) := by
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
    omega
  exact w.away _ ((space ha).apart _ (stacked ha (by omega) (by omega) _ ins)).2.2

theorem answerFit (m : Lantern.Reference.Memory) (a : Args) : answer m a < 2^64 := by
  unfold answer
  exact (count a.preset m a.state a.epoch).toBitVec.isLt

theorem output (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (pos e 16) s) {s₀ : State} (c : Calculated e m a s₀ s) :
    ∃ t, Ready e (pos e 17) t ∧ Segment e s t [ev e (pos e 16) (wr a.out 8)] ∧
      Stored s.mem.read8 t.mem.read8 a.out 8 (answer m a) ∧ (∀ j, get t j = get s j) ∧ t.sp = s.sp := by
  have can : s.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 _ _ (fun _ hj => h.stable.write
      (ha.entry.writePerm _ (Lantern.ARM64.ForkDataRoot.byteIn he.outputFit hj)).2)
  exact dataWrite ha h (by unfold pos beginAt;cases e.pr <;> decide) c.sp he.outputFit can
    (space ha).out 9 22 0 (by unfold inst pos beginAt;cases e.pr <;> rfl)
    (by rw [c.out];exact BitVec.add_zero _) (answerFit m a) c.value

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
