import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.CopyKey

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

abbrev beforeCopy (e : Setup) (j : Nat) := (if e.pr = .mainnet then 15 else 13) + j
abbrev mv (d k : Nat) : Instr := .logicalShift .W64 .ORR (r d) .xzr (r k) .LSL 0
abbrev scale (d : Nat) : Instr := .bitfield .W64 .UBFM (r d) (r d) 61 60

theorem mvStep (pg : Program) (s : State) (d k : Nat) :
    pg.evalInst (mv d k) s = (put s d (get s k)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.writeReg,State.readReg,evalLogical,shiftVal,shift64]


theorem exec1 (ha : Admitted e m a) (h : Ready e 1 s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e (1+1) t ∧ Segment e s t [ev e 1] ∧
      get t 29 = s.sp + 0 ∧ (∀ k, k < 31 → k ≠ 29 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by cases e.pr <;> decide) (op := addStack 29 0) (by unfold inst opAt;cases e.pr <;> rfl)
    rfl rfl 29 (by decide) _ (addStackStep _ _ 29 0) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec7 (ha : Admitted e m a) (h : Ready e 7 s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e (7+1) t ∧ Segment e s t [ev e 7] ∧
      get t 19 = get s 0 ∧ (∀ k, k < 31 → k ≠ 19 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by cases e.pr <;> decide) (op := mv 19 0) (by unfold inst opAt;cases e.pr <;> rfl)
    rfl rfl 19 (by decide) _ (mvStep _ _ 19 0) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec8 (ha : Admitted e m a) (h : Ready e 8 s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e (8+1) t ∧ Segment e s t [ev e 8] ∧
      get t 20 = get s 1 ∧ (∀ k, k < 31 → k ≠ 20 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by cases e.pr <;> decide) (op := mv 20 1) (by unfold inst opAt;cases e.pr <;> rfl)
    rfl rfl 20 (by decide) _ (mvStep _ _ 20 1) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec9 (ha : Admitted e m a) (h : Ready e 9 s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e (9+1) t ∧ Segment e s t [ev e 9] ∧
      get t 24 = get s 2 ∧ (∀ k, k < 31 → k ≠ 24 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by cases e.pr <;> decide) (op := mv 24 2) (by unfold inst opAt;cases e.pr <;> rfl)
    rfl rfl 24 (by decide) _ (mvStep _ _ 24 2) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec10 (ha : Admitted e m a) (h : Ready e 10 s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e (10+1) t ∧ Segment e s t [ev e 10] ∧
      get t 21 = get s 3 ∧ (∀ k, k < 31 → k ≠ 21 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by cases e.pr <;> decide) (op := mv 21 3) (by unfold inst opAt;cases e.pr <;> rfl)
    rfl rfl 21 (by decide) _ (mvStep _ _ 21 3) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec11 (ha : Admitted e m a) (h : Ready e 11 s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e (11+1) t ∧ Segment e s t [ev e 11] ∧
      get t 22 = get s 4 ∧ (∀ k, k < 31 → k ≠ 22 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by cases e.pr <;> decide) (op := mv 22 4) (by unfold inst opAt;cases e.pr <;> rfl)
    rfl rfl 22 (by decide) _ (mvStep _ _ 22 4) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec15 (ha : Admitted e m a) (h : Ready e (beforeCopy e 0) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 0)+1) t ∧ Segment e s t [ev e (beforeCopy e 0)] ∧
      get t 9 = get s 9 <<< (3 : Nat) ∧ (∀ k, k < 31 → k ≠ 9 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := scale 9) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 9 (by decide) _ (rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec16 (ha : Admitted e m a) (h : Ready e (beforeCopy e 1) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 1)+1) t ∧ Segment e s t [ev e (beforeCopy e 1)] ∧
      get t 9 = get s 9 + 24 ∧ (∀ k, k < 31 → k ≠ 9 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := immOp .ADD 9 9 24) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 9 (by decide) _ (Lantern.ARM64.ForkDataRoot.addImm _ _ 9 9 24) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec17 (ha : Admitted e m a) (h : Ready e (beforeCopy e 2) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 2)+1) t ∧ Segment e s t [ev e (beforeCopy e 2)] ∧
      get t 10 = 1 ∧ (∀ k, k < 31 → k ≠ 10 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := movZ 10 1) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 10 (by decide) _ (rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec19 (ha : Admitted e m a) (h : Ready e (beforeCopy e 4) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 4)+1) t ∧ Segment e s t [ev e (beforeCopy e 4)] ∧
      get t 10 = 0 ∧ (∀ k, k < 31 → k ≠ 10 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := movZ 10 0) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 10 (by decide) _ (rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec26 (ha : Admitted e m a) (h : Ready e (beforeCopy e 11) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 11)+1) t ∧ Segment e s t [ev e (beforeCopy e 11)] ∧
      get t 0 = get s 19 ∧ (∀ k, k < 31 → k ≠ 0 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := mv 0 19) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 0 (by decide) _ (mvStep _ _ 0 19) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec27 (ha : Admitted e m a) (h : Ready e (beforeCopy e 12) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 12)+1) t ∧ Segment e s t [ev e (beforeCopy e 12)] ∧
      get t 1 = get s 20 ∧ (∀ k, k < 31 → k ≠ 1 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := mv 1 20) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 1 (by decide) _ (mvStep _ _ 1 20) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec28 (ha : Admitted e m a) (h : Ready e (beforeCopy e 13) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 13)+1) t ∧ Segment e s t [ev e (beforeCopy e 13)] ∧
      get t 2 = s.sp + 96 ∧ (∀ k, k < 31 → k ≠ 2 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := addStack 2 96) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 2 (by decide) _ (addStackStep _ _ 2 96) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec29 (ha : Admitted e m a) (h : Ready e (beforeCopy e 14) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 14)+1) t ∧ Segment e s t [ev e (beforeCopy e 14)] ∧
      get t 9 = 1 ∧ (∀ k, k < 31 → k ≠ 9 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := .moveWide .W32 .MOVZ (r 9) 1 0) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 9 (by decide) _ (rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec31 (ha : Admitted e m a) (h : Ready e (beforeCopy e 16) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 16)+1) t ∧ Segment e s t [ev e (beforeCopy e 16)] ∧
      get t 3 = get s 2 ∧ (∀ k, k < 31 → k ≠ 3 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := mv 3 2) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 3 (by decide) _ (mvStep _ _ 3 2) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec32 (ha : Admitted e m a) (h : Ready e (beforeCopy e 17) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 17)+1) t ∧ Segment e s t [ev e (beforeCopy e 17)] ∧
      get t 2 = get s 2 + 32 ∧ (∀ k, k < 31 → k ≠ 2 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := immOp .ADD 2 2 32) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 2 (by decide) _ (Lantern.ARM64.ForkDataRoot.addImm _ _ 2 2 32) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec35 (ha : Admitted e m a) (h : Ready e (beforeCopy e 20) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 20)+1) t ∧ Segment e s t [ev e (beforeCopy e 20)] ∧
      get t 0 = get s 19 ∧ (∀ k, k < 31 → k ≠ 0 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := mv 0 19) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 0 (by decide) _ (mvStep _ _ 0 19) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec36 (ha : Admitted e m a) (h : Ready e (beforeCopy e 21) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 21)+1) t ∧ Segment e s t [ev e (beforeCopy e 21)] ∧
      get t 1 = get s 20 ∧ (∀ k, k < 31 → k ≠ 1 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := mv 1 20) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 1 (by decide) _ (mvStep _ _ 1 20) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec37 (ha : Admitted e m a) (h : Ready e (beforeCopy e 22) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 22)+1) t ∧ Segment e s t [ev e (beforeCopy e 22)] ∧
      get t 2 = s.sp + 96 ∧ (∀ k, k < 31 → k ≠ 2 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := addStack 2 96) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 2 (by decide) _ (addStackStep _ _ 2 96) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec40 (ha : Admitted e m a) (h : Ready e (beforeCopy e 25) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 25)+1) t ∧ Segment e s t [ev e (beforeCopy e 25)] ∧
      get t 0 = get s 24 ∧ (∀ k, k < 31 → k ≠ 0 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := mv 0 24) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 0 (by decide) _ (mvStep _ _ 0 24) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec42 (ha : Admitted e m a) (h : Ready e (beforeCopy e 27) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 27)+1) t ∧ Segment e s t [ev e (beforeCopy e 27)] ∧
      get t 2 = s.sp + 96 ∧ (∀ k, k < 31 → k ≠ 2 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := addStack 2 96) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 2 (by decide) _ (addStackStep _ _ 2 96) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec43 (ha : Admitted e m a) (h : Ready e (beforeCopy e 28) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 28)+1) t ∧ Segment e s t [ev e (beforeCopy e 28)] ∧
      get t 9 = s.sp + 192 ∧ (∀ k, k < 31 → k ≠ 9 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := addStack 9 192) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 9 (by decide) _ (addStackStep _ _ 9 192) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec44 (ha : Admitted e m a) (h : Ready e (beforeCopy e 29) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 29)+1) t ∧ Segment e s t [ev e (beforeCopy e 29)] ∧
      get t 10 = 1 ∧ (∀ k, k < 31 → k ≠ 10 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := movZ 10 1) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 10 (by decide) _ (rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec46 (ha : Admitted e m a) (h : Ready e (beforeCopy e 31) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 31)+1) t ∧ Segment e s t [ev e (beforeCopy e 31)] ∧
      get t 10 = 4 ∧ (∀ k, k < 31 → k ≠ 10 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := movZ 10 4) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 10 (by decide) _ (rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec61 (ha : Admitted e m a) (h : Ready e (beforeCopy e 46) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 46)+1) t ∧ Segment e s t [ev e (beforeCopy e 46)] ∧
      get t 10 = get s 10 <<< (3 : Nat) ∧ (∀ k, k < 31 → k ≠ 10 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := scale 10) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 10 (by decide) _ (rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec62 (ha : Admitted e m a) (h : Ready e (beforeCopy e 47) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 47)+1) t ∧ Segment e s t [ev e (beforeCopy e 47)] ∧
      get t 10 = get s 10 + 152 ∧ (∀ k, k < 31 → k ≠ 10 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := immOp .ADD 10 10 152) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 10 (by decide) _ (Lantern.ARM64.ForkDataRoot.addImm _ _ 10 10 152) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec64 (ha : Admitted e m a) (h : Ready e (beforeCopy e 49) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 49)+1) t ∧ Segment e s t [ev e (beforeCopy e 49)] ∧
      get t 0 = get s 0 + 24 ∧ (∀ k, k < 31 → k ≠ 0 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := immOp .ADD 0 0 24) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 0 (by decide) _ (Lantern.ARM64.ForkDataRoot.addImm _ _ 0 0 24) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec66 (ha : Admitted e m a) (h : Ready e (beforeCopy e 51) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 51)+1) t ∧ Segment e s t [ev e (beforeCopy e 51)] ∧
      get t 1 = get s 9 ∧ (∀ k, k < 31 → k ≠ 1 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := mv 1 9) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 1 (by decide) _ (mvStep _ _ 1 9) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec67 (ha : Admitted e m a) (h : Ready e (beforeCopy e 52) s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e ((beforeCopy e 52)+1) t ∧ Segment e s t [ev e (beforeCopy e 52)] ∧
      get t 2 = get s 9 + 128 ∧ (∀ k, k < 31 → k ≠ 2 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by unfold beforeCopy;cases e.pr <;> decide) (op := immOp .ADD 2 9 128) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
    rfl rfl 2 (by decide) _ (Lantern.ARM64.ForkDataRoot.addImm _ _ 2 9 128) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
