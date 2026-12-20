import LanternProofs.GetCommitteeCountPerSlot.Selection
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.SelectBranch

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



attribute [local irreducible] selected stride Lantern.Reference.GetCommitteeCountPerSlot.row

def selectLog (e : Setup) :=
  [ev e (pickPC e 0),ev e (pickPC e 1) (rd (area e+216) 8),
    ev e (pickPC e 2) (rd (area e+224) 8 ++ rd (area e+232) 8),ev e (pickPC e 3),
    ev e (pickPC e 4),ev e (pickPC e 5),ev e (pickPC e 6)]

theorem selectPath (ha : Admitted e m a) (h : Ready e (pickPC e 0) s) (sp : s.sp = addr (frame e))
    (pick : Selection m s.mem.read8 a (area e) i) :
    ∃ t, Ready e (if i = CommitteeFind.missing then startCheck e else pickPC e 7) t ∧
      Segment e s t (selectLog e) ∧ Fixed e s t ∧
      get t 19 = get s 19 ∧ get t 20 = get s 20 ∧ get t 0 = addr (selected a i) := by
  have c1 : inst e (pickPC e 0) = addStack 9 192 := by unfold inst pickPC;cases e.pr <;> rfl
  obtain ⟨s1,h1,p1,x1,r1,m1,sp1⟩ := register ha h (by unfold pickPC;cases e.pr <;> decide)
    c1 rfl rfl 9 (by decide) _ (addStackStep ..) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  have loc : get s1 9 + addr 120 = addr (area e+216) := by
    rw [x1,sp];simp only [area,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  obtain ⟨s2,h2,p2,x2,r2,m2,sp2⟩ := readAt ha h1 (by unfold pickPC;cases e.pr <;> decide)
    10 9 120 (by decide) (by unfold inst pickPC;cases e.pr <;> rfl) (sp1.trans sp)
    (stackRead (p := area e+216) ha h1 (by unfold area;omega) (by unfold area;omega))
    loc (stride a) (by rw [m1];exact pick.width)
  have loc2 : get s2 9 + addr 128 = addr (area e+224) := by
    rw [r2 _ (by decide) (by decide),x1,sp];simp only [area,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  obtain ⟨s3,h3,p3,x3,y3,r3,m3,sp3⟩ := readPair ha h2 (by unfold pickPC;cases e.pr <;> decide)
    (sp2.trans (sp1.trans sp)) 11 12 9 128 (by decide) (by decide) (by decide)
    (by unfold inst pickPC;cases e.pr <;> rfl) loc2 (by unfold area;omega) (by unfold area;omega)
  rw [m2,m1,pick.index] at x3
  rw [m2,m1,show area e+224+8 = area e+232 from rfl,pick.table] at y3
  have base := sp3.trans (sp2.trans (sp1.trans sp))
  have c4 : inst e (pickPC e 3) = computeRow := by unfold inst pickPC;cases e.pr <;> rfl
  obtain ⟨s4,h4,p4,x4,r4,m4,sp4⟩ := register ha h3 (by unfold pickPC;cases e.pr <;> decide)
    c4 rfl rfl 0 (by decide) _ (computeStep ..) [] (Event.mk.injEq .. |>.mpr ⟨h3.pc,base,rfl,rfl⟩)
  let s5 := (s4.setPState (AddWithCarry64 (get s4 11) 1 false).2).advancePC
  have c5 : inst e (pickPC e 4) = checkIndex := by unfold inst pickPC;cases e.pr <;> rfl
  have p5 : Segment e s4 s5 [ev e (pickPC e 4)] :=
    one ha h4 (by unfold pickPC;cases e.pr <;> decide) c5 rfl rfl (checkStep ..)
      (Event.mk.injEq .. |>.mpr ⟨h4.pc,sp4.trans base,rfl,rfl⟩)
  have h5 : Ready e (pickPC e 5) s5 :=
    ⟨forward (s := s4.setPState _) h4.pc,h4.running,h4.stable⟩
  have c6 : inst e (pickPC e 5) = pickRow := by unfold inst pickPC;cases e.pr <;> rfl
  obtain ⟨s6,h6,p6,x6,r6,m6,sp6⟩ := register ha h5 (by unfold pickPC;cases e.pr <;> decide)
    c6 rfl rfl 0 (by decide) _ (pickStep ..) [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,sp4.trans base,rfl,rfl⟩)
  have val : get s6 0 = addr (selected a i) := by
    rw [x6]
    change (if (AddWithCarry64 (get s4 11) 1 false).2.z then 0 else get s4 0) = _
    simp only [zeroIndex]
    rw [r4 11 (by decide) (by decide),x4,r3 10 (by decide) (by decide) (by decide),x2,x3,y3]
    exact pick.address
  obtain ⟨t,ht,w,mem,sp',regs⟩ := toScan ha h6 (sp6.trans (sp4.trans base))
    (i = CommitteeFind.missing) (by rw [val,pick.zero])
  have keep (k : Nat) (hk : k < 31) (d : k ≠ 0) (f : k ≠ 9) (g : k ≠ 10)
      (l : k ≠ 11) (n : k ≠ 12) : get t k = get s k := by
    rw [regs,r6 _ hk d,show get s5 k = get s4 k from rfl,r4 _ hk d,r3 _ hk l n,r2 _ hk g,r1 _ hk f]
  refine ⟨t,ht,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join w))))),
    ⟨mem.trans (m6.trans (m4.trans (m3.trans (m2.trans m1)))),sp'.trans (sp6.trans (sp4.trans base)),
      ?_,?_⟩,?_,?_,(regs 0).trans val⟩
  all_goals apply keep <;> decide

def lookupLog (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  selectLog e ++ if i = CommitteeFind.missing then fallbackLog e m a else
    [ev e (pickPC e 7) (rd (row a i+16) 8),ev e (pickPC e 8)] ++ resultLog e

theorem lookupPath (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (pickPC e 0) s) (before : Before (stack e.env) m s.mem.read8)
    (sp : s.sp = addr (frame e)) (state : get s 19 = addr a.state) (ep : get s 20 = addr a.epoch)
    (pick : Selection m s.mem.read8 a (area e) i) :
    ∃ t, Ready e (pos e 16) t ∧ Segment e s t (lookupLog e m a i) ∧
      Fixed e s t ∧ get t 9 = addr (answer m a) := by
  obtain ⟨u,hu,start,init,st,epoch,val⟩ := selectPath ha h sp pick
  have orig : Before (stack e.env) m u.mem.read8 := by rw [init.mem];exact before
  unfold lookupLog
  by_cases miss : i = CommitteeFind.missing
  · rw [ite_eq_left miss] at hu
    rw [ite_eq_left miss]
    obtain ⟨t,ht,path,fixed,res⟩ := fallback ha he hu orig init.sp (st.trans state) (epoch.trans ep)
    exact ⟨_,ht,start.join path,
      ⟨fixed.mem.trans init.mem,fixed.sp,fixed.k18.trans init.k18,fixed.k22.trans init.k22⟩,res⟩
  rw [ite_eq_right miss] at hu
  rw [ite_eq_right miss]
  have input := pick.input miss
  obtain ⟨s1,h1,p1,x,r,mem,sp1⟩ := readAt ha hu (by unfold pickPC;cases e.pr <;> decide)
    9 0 16 (by decide) (by unfold inst pickPC;cases e.pr <;> rfl) init.sp (inRead ha hu input.fit input.readable)
    (by rw [val,selected,ite_eq_right miss,addr,addr,addr,BitVec.ofNat_add]) _ (input.agree (space ha) orig)
  obtain ⟨v,hv,path,mv,sv,rv⟩ := toCount ha h1 (sp1.trans init.sp)
  obtain ⟨t,ht,fin,mem',sp',res,other⟩ := finishCount ha (pick.hit miss).2 hv
    (sv.trans (sp1.trans init.sp)) ((rv _).trans x)
  exact ⟨t,ht,start.join (p1.join (path.join fin)),⟨by rw [mem',mv,mem,init.mem],
    sp'.trans (sv.trans (sp1.trans init.sp)),
    by rw [other _ (by decide) (by decide) (by decide),rv,r _ (by decide) (by decide),init.k18],
    by rw [other _ (by decide) (by decide) (by decide),rv,r _ (by decide) (by decide),init.k22]⟩,res⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
