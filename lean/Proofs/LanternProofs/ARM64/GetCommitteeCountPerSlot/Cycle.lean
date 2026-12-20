import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Advance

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

structure Fixed (e : Setup) (init s : State) : Prop where
  mem : s.mem = init.mem
  sp : s.sp = addr (frame e)
  k18 : get s 18 = get init 18
  k22 : get s 22 = get init 22

variable {init : State}

structure Loop (e : Setup) (init : State) (m : Lantern.Reference.Memory) (a : Args)
    (i : Nat) (s : State) : Prop where
  ready : Ready e (pos e 0) s
  fixed : Fixed e init s
  ptr : get s 4 = addr (cursor m a i)
  left : get s 5 = addr (total m a - i)
  epoch : get s 3 = addr (u64At m a.epoch)
  count : get s 9 = addr (tally m a i)

structure EndScan (e : Setup) (init : State) (n : Nat) (s : State) : Prop where
  ready : Ready e (pos e 10) s
  fixed : Fixed e init s
  count : get s 9 = addr n


theorem iteration (ha : Admitted e m a) (he : Entry m a)
    (orig : Before (stack e.env) m init.mem.read8)
    (sc : Scanning m a i) (loop : Loop e init m a i s) :
    ∃ t, Segment e s t (lapLog e (lap m a i)) ∧
      (if (lap m a i).next then Loop e init m a (i+1) t else EndScan e init (tally m a (i+1)) t) := by
  have before : Before (stack e.env) m s.mem.read8 := loop.fixed.mem.symm ▸ orig
  obtain ⟨s1,h1,p1,x1,r1,m1,sp1⟩ := scanRead ha he sc loop.ready (by unfold pos;cases e.pr <;> decide)
    loop.fixed.sp before loop.ptr 10 104 (by decide) (by decide) (by unfold inst pos;cases e.pr <;> rfl)
  obtain ⟨s2,h2,p2,x2,r2,m2,sp2⟩ := scanRead ha he sc h1 (by unfold pos;cases e.pr <;> decide)
    (sp1.trans loop.fixed.sp) (by rw [m1];exact before) ((r1 4 (by decide) (by decide)).trans loop.ptr)
    11 112 (by decide) (by decide) (by unfold inst pos;cases e.pr <;> rfl)
  have r (k : Nat) (hk : k < 31) (a1 : k ≠ 10) (a2 : k ≠ 11) : get s2 k = get s k :=
    (r2 k hk a2).trans (r1 k hk a1)
  have sp := sp2.trans (sp1.trans loop.fixed.sp)
  obtain ⟨s5,h5,p5,x5,r5,m5,sp5⟩ := activeStepCPU ha h2 sp
    ((r2 10 (by decide) (by decide)).trans x1) x2
    ((r 3 (by decide) (by decide) (by decide)).trans loop.epoch)
    ((r 9 (by decide) (by decide) (by decide)).trans loop.count)
  obtain ⟨s7,h7,p7,m7,sp7,r7⟩ := testCap ha h5 (sp5.trans sp) _ (sc.bound he).2 x5
  have r' (k : Nat) (hk : k < 31) (a1 : k ≠ 10) (a2 : k ≠ 11) (a3 : k ≠ 9) : get s7 k = get s k :=
    (r7 k).trans ((r5 k hk a3).trans (r k hk a1 a2))
  have fixed : Fixed e init s7 :=
    ⟨m7.trans (m5.trans (m2.trans (m1.trans loop.fixed.mem))),sp7.trans (sp5.trans sp),
      (r' 18 (by decide) (by decide) (by decide) (by decide)).trans loop.fixed.k18,
      (r' 22 (by decide) (by decide) (by decide) (by decide)).trans loop.fixed.k22⟩
  have acc := (r7 9).trans x5
  have path := p1.join (p2.join (p5.join p7))
  by_cases sat : cutoff a.preset ≤ tally m a (i+1)
  · rw [ite_eq_left sat] at h7
    refine ⟨s7,?_,?_⟩
    · simp only [lapLog,lap,decide_eq_true sat,↓reduceIte,List.append_nil]
      exact path
    · simp only [Lap.next,lap,decide_eq_true sat,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      exact ⟨h7,fixed,acc⟩
  rw [ite_eq_right sat] at h7
  obtain ⟨f,hf,pf,ptr,left,mem,stack',regs⟩ := advance ha he sc h7 fixed.sp
    ((r' 4 (by decide) (by decide) (by decide) (by decide)).trans loop.ptr)
    ((r' 5 (by decide) (by decide) (by decide) (by decide)).trans loop.left)
  have kept : Fixed e init f :=
    ⟨mem.trans fixed.mem,stack'.trans fixed.sp,
      (regs 18 (by decide) (by decide) (by decide)).trans fixed.k18,
      (regs 22 (by decide) (by decide) (by decide)).trans fixed.k22⟩
  have res := (regs 9 (by decide) (by decide) (by decide)).trans acc
  refine ⟨f,?_,?_⟩
  · simp only [lapLog,lap,decide_eq_true_eq,ite_eq_right sat]
    exact path.join pf
  · simp only [Lap.next,lap,decide_eq_false sat,Bool.not_false,Bool.true_and,decide_eq_true_eq]
    split at hf
    · rename_i yes
      rw [ite_eq_left yes]
      exact ⟨hf,kept,ptr,left,(regs 3 (by decide) (by decide) (by decide)).trans
        ((r' 3 (by decide) (by decide) (by decide) (by decide)).trans loop.epoch),res⟩
    · rename_i no
      rw [ite_eq_right no]
      exact ⟨hf,kept,res⟩

theorem scanExecution (ha : Admitted e m a) (he : Entry m a)
    (orig : Before (stack e.env) m init.mem.read8)
    (sc : Scanning m a i) (loop : Loop e init m a i s) :
    ∃ t n, Segment e s t ((route m a i).flatMap (lapLog e)) ∧ EndScan e init n t ∧
      Completed m a n ∧ n = tally m a (i+(route m a i).length) :=
  runScan (Segment e) (lapLog e) (Loop e init m a) (EndScan e init) he
    (fun x y => x.join y) (fun _ _ => iteration ha he orig) sc loop

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
