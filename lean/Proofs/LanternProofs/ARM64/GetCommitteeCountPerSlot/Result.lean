import LanternProofs.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Cycle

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


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
attribute [local irreducible] tally total cursor answer

open Lantern.Proofs.ARM64.lantern_app_store_slot (cmpStep subC)
abbrev down (p : Preset) : Instr := .bitfield .W64 .UBFM (r 9) (r 9) (divisorShift p) 63
abbrev cap (p : Preset) : Instr := movZ 10 (BitVec.ofNat 16 (maximum p))
abbrev cmp10 := regOp .SUBS .xzr (r 9) (r 10)
abbrev cmp1 : Instr := .addSubImm .W64 .SUBS .xzr (r 9) 1 false
abbrev upper : Instr := .condSelect .W64 .CSEL (r 9) (r 9) (r 10) .CC
abbrev lower : Instr := .condSelect .W64 .CSINC (r 9) (r 9) .xzr .CS

theorem shiftDown (pg : Program) (s : State) (p : Preset) :
    pg.evalInst (down p) s = (put s 9 (get s 9 >>> divisorShift p)).advancePC := by cases p <;> rfl
theorem loadCap (pg : Program) (s : State) (p : Preset) :
    pg.evalInst (cap p) s = (put s 10 (addr (maximum p))).advancePC := by cases p <;> rfl
theorem takeUpper (pg : Program) (s : State) :
    pg.evalInst upper s = (put s 9 (if !s.pstate.c then get s 9 else get s 10)).advancePC := by
  cases h : s.pstate.c <;>
    simp only [Program.evalInst,execInstWithSvc,upper,execCondSelect,State.readReg,State.writeReg,
      ConditionHolds,h,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte]
theorem takeLower (pg : Program) (s : State) :
    pg.evalInst lower s = (put s 9 (if s.pstate.c then get s 9 else 1)).advancePC := by
  cases h : s.pstate.c <;>
    simp only [Program.evalInst,execInstWithSvc,lower,execCondSelect,State.readReg,State.writeReg,
      ConditionHolds,h,Bool.false_eq_true,↓reduceIte];rfl

def resultLog (e : Setup) := [ev e (pos e 10),ev e (pos e 11),ev e (pos e 12),
  ev e (pos e 13),ev e (pos e 14),ev e (pos e 15)]

theorem finishCount (ha : Admitted e m a) (ok : Completed m a n)
    (h : Ready e (pos e 10) s) (sp : s.sp = addr (frame e)) (val : get s 9 = addr n) :
    ∃ t, Ready e (pos e 16) t ∧ Segment e s t (resultLog e) ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      get t 9 = addr (answer m a) ∧ ∀ k, k < 31 → k ≠ 9 → k ≠ 10 → get t k = get s k := by
  have c0 : inst e (pos e 10) = down e.pr := by unfold inst pos;cases e.pr <;> rfl
  obtain ⟨s1,h1,p0,x0,r0,m0,sp0⟩ := register ha h (by unfold pos;cases e.pr <;> decide)
    c0 rfl rfl 9 (by decide) _ (shiftDown ..) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  have v1 : get s1 9 = divided a.preset n := by rw [x0,val,ha.preset];rfl
  have c1 : inst e (pos e 11) = cap e.pr := by unfold inst pos;cases e.pr <;> rfl
  obtain ⟨s2,h2,p1,x1,r1,m1,sp1⟩ := register ha h1 (by unfold pos;cases e.pr <;> decide)
    c1 rfl rfl 10 (by decide) _ (loadCap ..) [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,sp0.trans sp,rfl,rfl⟩)
  rw [ha.preset] at x1
  have v2 := (r1 9 (by decide) (by decide)).trans v1
  have st2 := sp1.trans (sp0.trans sp)
  let s3 := (s2.setPState (cmpState (get s2 9) (get s2 10))).advancePC
  have h3 : Ready e (pos e 13) s3 :=
    ⟨forward (s := s2.setPState _) h2.pc,h2.running,h2.stable⟩
  have c2 : inst e (pos e 12) = cmp10 := by unfold inst pos;cases e.pr <;> rfl
  have p2 : Segment e s2 s3 [ev e (pos e 12)] :=
    one ha h2 (by unfold pos;cases e.pr <;> decide) c2 rfl rfl (cmpStep ..)
      (Event.mk.injEq .. |>.mpr ⟨h2.pc,st2,rfl,rfl⟩)
  have c3 : inst e (pos e 13) = upper := by unfold inst pos;cases e.pr <;> rfl
  obtain ⟨s4,h4,p3,x3,r3,m3,sp3⟩ := register ha h3 (by unfold pos;cases e.pr <;> decide)
    c3 rfl rfl 9 (by decide) _ (takeUpper ..) [] (Event.mk.injEq .. |>.mpr ⟨h3.pc,st2,rfl,rfl⟩)
  have v4 : get s4 9 = capped a.preset n := by
    rw [x3,show s3.pstate = cmpState (get s2 9) (get s2 10) from rfl,
      show get s3 9 = get s2 9 from rfl,show get s3 10 = get s2 10 from rfl,
      cmpState,subC,x1,v2,maximumNat]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_le,capped]
  have st4 := sp3.trans st2
  let s5 := (s4.setPState (cmpState (get s4 9) 1)).advancePC
  have h5 : Ready e (pos e 15) s5 :=
    ⟨forward (s := s4.setPState _) h4.pc,h4.running,h4.stable⟩
  have c4 : inst e (pos e 14) = cmp1 := by unfold inst pos;cases e.pr <;> rfl
  have p4 : Segment e s4 s5 [ev e (pos e 14)] :=
    one ha h4 (by unfold pos;cases e.pr <;> decide) c4 rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h4.pc,st4,rfl,rfl⟩)
  have c5 : inst e (pos e 15) = lower := by unfold inst pos;cases e.pr <;> rfl
  obtain ⟨s6,h6,p5,x5,r5,m5,sp5⟩ := register ha h5 (by unfold pos;cases e.pr <;> decide)
    c5 rfl rfl 9 (by decide) _ (takeLower ..) [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,st4,rfl,rfl⟩)
  refine ⟨s6,h6,p0.join (p1.join (p2.join (p3.join (p4.join p5)))),
    m5.trans (m3.trans (m1.trans m0)),sp5.trans (sp3.trans (sp1.trans sp0)),?_,?_⟩
  · rw [x5,show s5.pstate = cmpState (get s4 9) 1 from rfl,show get s5 9 = get s4 9 from rfl,
      cmpState,subC,v4,← capResult ok]
    simp only [decide_eq_true_eq]
    generalize capped a.preset n = x
    split_ifs <;> first | rfl | bv_omega
  · intro k hk n9 n10
    exact (r5 k hk n9).trans ((r3 k hk n9).trans ((r1 k hk n10).trans (r0 k hk n9)))

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
