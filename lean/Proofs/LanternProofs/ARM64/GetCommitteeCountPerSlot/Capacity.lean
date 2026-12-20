import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.CapacityOps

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

attribute [local irreducible] required

open Lantern.Proofs.ARM64.lantern_app_store_slot (cmpStep subC addRegStep)

def capacityLog (e : Setup) (a : Args) := loadSizeLog e a ++ [
    ev e (beforeCopy e 0),
    ev e (beforeCopy e 1),
    ev e (beforeCopy e 2),
    ev e (beforeCopy e 3),
    ev e (beforeCopy e 4),
    ev e (beforeCopy e 5),
    ev e (beforeCopy e 6),
    ev e (beforeCopy e 7) (rd a.scratch 8),
    ev e (beforeCopy e 8),
    ev e (beforeCopy e 9)]

theorem capacity (ha : Admitted e m a) (he : Entry m a)
    (h0 : Ready e 12 s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem.read8) (scratch : get s 21 = addr a.scratch) :
    ∃ t, Ready e (if a.room < required m a then shortPC e else (beforeCopy e 10)) t ∧
      Segment e s t (capacityLog e a) ∧ t.mem = s.mem ∧ Anchor e a t := by

  have sp0 := base.sp
  obtain ⟨s1,h1,l1,m1,p1,v1,r1⟩ := loadSize ha he h0 sp0 before base.state
  have sp1 := p1.trans sp0
  obtain ⟨s2,h2,l2,v2,r2,m2,p2⟩ := exec15 ha h1 sp1
  have sp2 := p2.trans sp1
  obtain ⟨s3,h3,l3,v3,r3,m3,p3⟩ := exec16 ha h2 sp2
  have sp3 := p3.trans sp2
  obtain ⟨s4,h4,l4,v4,r4,m4,p4⟩ := exec17 ha h3 sp3
  have sp4 := p4.trans sp3
  obtain ⟨s5,h5,l5,v5,r5,m5,p5⟩ := register ha h4 (by unfold beforeCopy;cases e.pr <;> decide)
    (op := multiply) (by unfold inst beforeCopy;cases e.pr <;> rfl) rfl rfl 9 (by decide)
    _ (multiplyStep _ _ v4) [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,sp4,rfl,rfl⟩)
  have sp5 := p5.trans sp4
  obtain ⟨s6,h6,l6,v6,r6,m6,p6⟩ := exec19 ha h5 sp5
  have sp6 := p6.trans sp5
  obtain ⟨s7,h7,l7,v7,r7,m7,p7⟩ := register ha h6 (by unfold beforeCopy;cases e.pr <;> decide)
    (op := highRoom) (by unfold inst beforeCopy;cases e.pr <;> rfl) rfl rfl 10 (by decide)
    _ (highStep _ _ v6) [] (Event.mk.injEq .. |>.mpr ⟨h6.pc,sp6,rfl,rfl⟩)
  have sp7 := p7.trans sp6
  obtain ⟨s8,h8,l8,v8,r8,m8,p8⟩ := register ha h7 (by unfold beforeCopy;cases e.pr <;> decide)
    (op := regOp .ADD (r 9) (r 9) (r 10)) (by unfold inst beforeCopy;cases e.pr <;> rfl) rfl rfl 9 (by decide)
    _ (addRegStep _ _ 9 9 10) [] (Event.mk.injEq .. |>.mpr ⟨h7.pc,sp7,rfl,rfl⟩)
  have sp8 := p8.trans sp7
  obtain ⟨s9,h9,l9,v9,r9,m9,p9⟩ := readAt ha h8 (by unfold beforeCopy;cases e.pr <;> decide)
    10 21 0 (by decide) (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl) sp8
    (inRead ha h8 (scratchInput he).fit (scratchInput he).readable)
    (by rw [r8 21 (by decide) (by decide),r7 21 (by decide) (by decide),r6 21 (by decide) (by decide),r5 21 (by decide) (by decide),r4 21 (by decide) (by decide),r3 21 (by decide) (by decide),r2 21 (by decide) (by decide),r1 21 (by decide) (by decide) (by decide),scratch];exact BitVec.add_zero _)
    _ ((scratchInput he).agree (space ha) (by rw [m8,m7,m6,m5,m4,m3,m2,m1];exact before))
  have sp9 := p9.trans sp8
  have need : get s9 9 = addr (required m a) := by
    rw [r9 9 (by decide) (by decide),v8,r7 9 (by decide) (by decide),r6 9 (by decide) (by decide),v5,r4 9 (by decide) (by decide),v3,v2,v1,v7]
    exact needShift m a
  let c := (s9.setPState (cmpState (get s9 10) (get s9 9))).advancePC
  have op : inst e (beforeCopy e 8) = regOp .SUBS .xzr (r 10) (r 9) := (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl)
  have l10 : Segment e s9 c [ev e (beforeCopy e 8)] :=
    one ha h9 (by unfold beforeCopy;cases e.pr <;> decide) op rfl rfl (cmpStep _ _ 10 9)
      (Event.mk.injEq .. |>.mpr ⟨h9.pc,sp9,rfl,rfl⟩)
  have h10 : Ready e (beforeCopy e 9) c :=
    ⟨forward (s := s9.setPState _) h9.pc,h9.running,h9.stable⟩
  have test : ConditionHolds .CC c.pstate = true ↔ a.room < required m a := by
    change (!(cmpState (get s9 10) (get s9 9)).c) = true ↔ _
    rw [cmpState,subC,v9,need,roomBound he,needBound he]
    simp
  obtain ⟨t,ht,l11,mt,lastSp,stay⟩ := takeBranch ha h10 (by unfold beforeCopy;cases e.pr <;> decide)
    sp9 .CC (if e.pr = .mainnet then 364 else 348) (j := shortPC e)
    (by unfold atPC beforeCopy shortPC;rw [BitVec.add_assoc];cases e.pr <;> rfl)
    (by unfold inst opAt;unfold beforeCopy;cases e.pr <;> rfl) _ test
  have keep_sp : s9.sp = addr (frame e) := sp9
  have keep_state : get s9 19 = addr a.state := by rw [r9 19 (by decide) (by decide),r8 19 (by decide) (by decide),r7 19 (by decide) (by decide),r6 19 (by decide) (by decide),r5 19 (by decide) (by decide),r4 19 (by decide) (by decide),r3 19 (by decide) (by decide),r2 19 (by decide) (by decide),r1 19 (by decide) (by decide) (by decide),base.state]
  have keep_ep : get s9 20 = addr a.epoch := by rw [r9 20 (by decide) (by decide),r8 20 (by decide) (by decide),r7 20 (by decide) (by decide),r6 20 (by decide) (by decide),r5 20 (by decide) (by decide),r4 20 (by decide) (by decide),r3 20 (by decide) (by decide),r2 20 (by decide) (by decide),r1 20 (by decide) (by decide) (by decide),base.ep]
  have keep_cache : get s9 24 = addr a.cache := by rw [r9 24 (by decide) (by decide),r8 24 (by decide) (by decide),r7 24 (by decide) (by decide),r6 24 (by decide) (by decide),r5 24 (by decide) (by decide),r4 24 (by decide) (by decide),r3 24 (by decide) (by decide),r2 24 (by decide) (by decide),r1 24 (by decide) (by decide) (by decide),base.cache]
  have keep_out : get s9 22 = addr a.out := by rw [r9 22 (by decide) (by decide),r8 22 (by decide) (by decide),r7 22 (by decide) (by decide),r6 22 (by decide) (by decide),r5 22 (by decide) (by decide),r4 22 (by decide) (by decide),r3 22 (by decide) (by decide),r2 22 (by decide) (by decide),r1 22 (by decide) (by decide) (by decide),base.out]
  have keep_k18 : get s9 18 = get e.state 18 := by rw [r9 18 (by decide) (by decide),r8 18 (by decide) (by decide),r7 18 (by decide) (by decide),r6 18 (by decide) (by decide),r5 18 (by decide) (by decide),r4 18 (by decide) (by decide),r3 18 (by decide) (by decide),r2 18 (by decide) (by decide),r1 18 (by decide) (by decide) (by decide),base.k18]
  have same : s9.mem = s.mem := by rw [m9,m8,m7,m6,m5,m4,m3,m2,m1]
  exact ⟨t,ht,l1.join (((((((((l2.join l3).join l4).join l5).join l6).join l7).join l8).join l9).join l10).join l11),mt.trans same,⟨lastSp.trans keep_sp,
      (stay 19).trans keep_state,
      (stay 20).trans keep_ep,
      (stay 24).trans keep_cache,
      (stay 22).trans keep_out,
      (stay 18).trans keep_k18⟩⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
