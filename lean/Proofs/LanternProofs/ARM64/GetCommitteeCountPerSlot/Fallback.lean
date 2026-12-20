import LanternProofs.ARM64.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Initialize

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

attribute [local irreducible] baseOffset

open Lantern.Proofs.ARM64.lantern_app_store_slot (subC addRegStep movZStep)
open Lantern.ARM64


def checkLog (e : Setup) := [ev e (checkLimit e),ev e (checkLimit e+1),ev e (checkLimit e+2)]

theorem branchLow (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (checkLimit e) s) (sp : s.sp = addr (frame e))
    (val : get s 5 = addr (total m a)) :
    ∃ t, Ready e (if total m a < low a.preset then pos e 16 else startIndex e) t ∧
      Segment e s t (checkLog e) ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      get t 9 = 1 ∧ ∀ k, k < 31 → k ≠ 9 → get t k = get s k := by
  have c0 : inst e (checkLimit e) = movZ 9 1 := by unfold inst checkLimit;cases e.pr <;> rfl
  obtain ⟨u,h1,p0,x0,r0,m0,sp0⟩ := register ha h (by unfold checkLimit;cases e.pr <;> decide) c0 rfl rfl
    9 (by decide) 1 (by rw [movZStep];rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  let v := (u.setPState (cmpState (get u 5) (addr (low e.pr)))).advancePC
  have cmp : inst e (checkLimit e+1) = limit e.pr := by unfold inst checkLimit;cases e.pr <;> rfl
  have p : Segment e u v [ev e (checkLimit e+1)] :=
    one ha h1 (by unfold checkLimit;cases e.pr <;> decide) cmp (by cases e.pr <;> rfl)
      (by cases e.pr <;> rfl) (testLimit ..)
      (Event.mk.injEq .. |>.mpr ⟨h1.pc,sp0.trans sp,by cases e.pr <;> rfl,by cases e.pr <;> rfl⟩)
  have h2 : Ready e (checkLimit e+2) v :=
    ⟨forward (s := u.setPState _) h1.pc,h1.running,h1.stable⟩
  have test : ConditionHolds .CC v.pstate = true ↔ total m a < low a.preset := by
    change (!(cmpState (get u 5) (addr (low e.pr))).c) = true ↔ _
    rw [cmpState,subC,r0 _ (by decide) (by decide),val,inputCount he,
      Lantern.Reference.GetCommitteeCountPerSlot.lowNat,ha.preset]
    simp
  obtain ⟨t,ht,w,mem,sp',rest⟩ := takeBranch ha h2 (by unfold checkLimit;cases e.pr <;> decide)
    (sp0.trans sp) .CC (if e.pr = .mainnet then 92 else 84) (j := pos e 16)
    (by unfold atPC pos checkLimit;rw [BitVec.add_assoc];cases e.pr <;> rfl)
    (by unfold inst checkLimit;cases e.pr <;> rfl) _ test
  rw [show checkLimit e+2+1 = startIndex e by unfold checkLimit startIndex;cases e.pr <;> rfl] at ht
  exact ⟨_,ht,p0.join (p.join w),mem.trans m0,sp'.trans sp0,(rest 9).trans x0,
    fun k hk d => (rest k).trans (r0 k hk d)⟩

def fallbackLog (e : Setup) (m : Lantern.Reference.Memory) (a : Args) :=
  loadCountLog e a ++ (checkLog e ++
  if total m a < low a.preset then [] else loadBaseLog e a ++
    ([ev e (afterIndex e),ev e (afterIndex e+1) (rd a.epoch 8),ev e (afterIndex e+2)] ++
      ((route m a 0).flatMap (lapLog e) ++ resultLog e)))

theorem fallback (ha : Admitted e m a) (he : Entry m a) (h : Ready e (startCheck e) s)
    (before : Before (stack e.env) m s.mem.read8) (sp : s.sp = addr (frame e))
    (state : get s 19 = addr a.state) (ep : get s 20 = addr a.epoch) :
    ∃ t, Ready e (pos e 16) t ∧ Segment e s t (fallbackLog e m a) ∧
      Fixed e s t ∧ get t 9 = addr (answer m a) := by
  obtain ⟨s1,h1,p1,m1,sp1,x1,r1⟩ := loadCount ha he h sp before state
  obtain ⟨s2,h2,p2,m2,sp2,x2,r2⟩ := branchLow ha he h1 (sp1.trans sp) x1
  have mem := m2.trans m1
  have keep (k : Nat) (hk : k < 31) (i : k ≠ 16) (j : k ≠ 5) (l : k ≠ 9) :=
    (r2 k hk l).trans (r1 k hk i j)
  have base := sp2.trans (sp1.trans sp)
  unfold fallbackLog
  by_cases lo : total m a < low a.preset
  · rw [ite_eq_left lo] at h2
    rw [ite_eq_left lo,List.append_nil]
    refine ⟨_,h2,p1.join p2,⟨mem,base,keep _ (by decide) (by decide) (by decide) (by decide),
      keep _ (by decide) (by decide) (by decide) (by decide)⟩,?_⟩
    rw [x2,short he lo];rfl
  rw [ite_eq_right lo] at h2
  rw [ite_eq_right lo]
  obtain ⟨s3,h3,p3,m3,sp3,x3,r3⟩ := loadBase ha he h2 base (by rw [mem];exact before)
    ((keep _ (by decide) (by decide) (by decide) (by decide)).trans state)
  have c4 : inst e (afterIndex e) = regOp .ADD (r 4) (r 19) (r 4) := by
    unfold inst afterIndex;cases e.pr <;> rfl
  obtain ⟨s4,h4,p4,x4,r4,m4,sp4⟩ := register ha h3 (by unfold afterIndex;cases e.pr <;> decide)
    c4 rfl rfl 4 (by decide) _ (addRegStep ..) []
    (Event.mk.injEq .. |>.mpr ⟨h3.pc,sp3.trans base,rfl,rfl⟩)
  have input := epochInput he
  have loc : get s4 20 + addr 0 = addr a.epoch := by
    rw [r4 _ (by decide) (by decide),r3 _ (by decide) (by decide) (by decide),
      keep _ (by decide) (by decide) (by decide) (by decide),ep]
    exact BitVec.add_zero _
  obtain ⟨s5,h5,p5,x5,r5,m5,sp5⟩ := readAt ha h4 (by unfold afterIndex;cases e.pr <;> decide)
    3 20 0 (by decide) (by unfold inst afterIndex;cases e.pr <;> rfl)
    (sp4.trans (sp3.trans base)) (inRead ha h4 input.fit input.readable) loc _
    (input.agree (space ha) (by rw [m4,m3,mem];exact before))
  have c6 : inst e (afterIndex e+2) = movZ 9 0 := by unfold inst afterIndex;cases e.pr <;> rfl
  obtain ⟨s6,h6,p6,x6,r6,m6,sp6⟩ := register ha h5 (by unfold afterIndex;cases e.pr <;> decide)
    c6 rfl rfl 9 (by decide) 0 (by rw [movZStep];rfl) []
    (Event.mk.injEq .. |>.mpr ⟨h5.pc,sp5.trans (sp4.trans (sp3.trans base)),rfl,rfl⟩)
  have rest (k : Nat) (hk : k < 31) (d : k ≠ 16) (b : k ≠ 4) (c : k ≠ 3) (f : k ≠ 9) :=
    (r6 k hk f).trans ((r5 k hk c).trans ((r4 k hk b).trans (r3 k hk d b)))
  have init : Loop e s m a 0 s6 := by
    refine ⟨?_,⟨by rw [m6,m5,m4,m3,mem],sp6.trans (sp5.trans (sp4.trans (sp3.trans base))),?_,?_⟩,
      ?_,?_,(r6 _ (by decide) (by decide)).trans x5,?_⟩
    · rw [show pos e 0 = afterIndex e+1+1+1 by unfold pos afterIndex;cases e.pr <;> rfl];exact h6
    · rw [rest _ (by decide) (by decide) (by decide) (by decide) (by decide),
        keep _ (by decide) (by decide) (by decide) (by decide)]
    · rw [rest _ (by decide) (by decide) (by decide) (by decide) (by decide),
        keep _ (by decide) (by decide) (by decide) (by decide)]
    · rw [r6 _ (by decide) (by decide),r5 _ (by decide) (by decide),x4,x3,
        r3 _ (by decide) (by decide) (by decide),keep _ (by decide) (by decide) (by decide) (by decide),
        state,cursorEq,Nat.mul_zero,Nat.add_zero,addr,addr,addr,BitVec.ofNat_add]
    · rw [rest _ (by decide) (by decide) (by decide) (by decide) (by decide),r2 _ (by decide) (by decide),
        x1,Nat.sub_zero]
    · rw [x6];unfold tally;rfl
  obtain ⟨u,n,path,post,ok,_⟩ := scanExecution ha he before (beginScan (Nat.le_of_not_lt lo)) init
  obtain ⟨t,ht,fin,mem',sp',val,other⟩ := finishCount ha ok post.ready post.fixed.sp post.count
  exact ⟨t,ht,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (path.join fin)))))),
    ⟨mem'.trans post.fixed.mem,sp'.trans post.fixed.sp,
      (other _ (by decide) (by decide) (by decide)).trans post.fixed.k18,
      (other _ (by decide) (by decide) (by decide)).trans post.fixed.k22⟩,val⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
