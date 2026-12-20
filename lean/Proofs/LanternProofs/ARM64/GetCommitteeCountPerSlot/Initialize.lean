import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Header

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

def loadCountLog (e : Setup) (a : Args) :=
  if e.pr = .mainnet then [ev e (startCheck e),ev e (startCheck e+1),ev e (startCheck e+2) (rd (countAddr a) 8)]
  else [ev e (startCheck e) (rd (countAddr a) 8)]

theorem loadCount (ha : Admitted e m a) (he : Entry m a) (h : Ready e (startCheck e) s)
    (sp : s.sp = addr (frame e)) (before : Before (stack e.env) m s.mem.read8)
    (state : get s 19 = addr a.state) :
    ∃ t, Ready e (checkLimit e) t ∧ Segment e s t (loadCountLog e a) ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      get t 5 = addr (total m a) ∧ ∀ k, k < 31 → k ≠ 16 → k ≠ 5 → get t k = get s k := by
  have input := countInput he
  cases hp : e.pr
  · have c0 : inst e (startCheck e) = movZ 16 304 := by unfold inst startCheck;rw [hp];rfl
    obtain ⟨s1,h1,p0,x0,r0,m0,sp0⟩ := register ha h (by unfold startCheck;rw [hp];decide) c0 rfl rfl
      16 (by decide) 304 (by rw [movZStep];rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
    have c1 : inst e (startCheck e+1) = extendHigh := by unfold inst startCheck;rw [hp];rfl
    obtain ⟨s2,h2,p1,x1,r1,m1,sp1⟩ := register ha h1 (by unfold startCheck;rw [hp];decide) c1 rfl rfl
      16 (by decide) _ (extendEval _ _ _ x0 (by decide)) []
      (Event.mk.injEq .. |>.mpr ⟨h1.pc,sp0.trans sp,rfl,rfl⟩)
    have loc : get s2 19 + get s2 16 = addr (countAddr a) := by
      rw [r1 _ (by decide) (by decide),r0 _ (by decide) (by decide),state,x1]
      unfold countAddr countOffset
      rw [← ha.preset,hp,addr,addr,BitVec.ofNat_add];rfl
    obtain ⟨t,ht,path,x,r,m',sp'⟩ := regRead ha h2 (by unfold startCheck;rw [hp];decide)
      (sp1.trans (sp0.trans sp)) (by rw [m1,m0];exact before) _ 5 input (by decide)
      (by unfold inst startCheck;rw [hp];rfl) loc
    refine ⟨t,?_,?_,m'.trans (m1.trans m0),sp'.trans (sp1.trans sp0),x,fun k hk n16 nd =>
      (r k hk nd).trans ((r1 k hk n16).trans (r0 k hk n16))⟩
    · rw [show checkLimit e = startCheck e+3 by unfold checkLimit startCheck;rw [hp];rfl]
      exact ht
    · rw [loadCountLog,ite_eq_left hp];exact p0.join (p1.join path)
  · have loc : get s 19 + addr 4400 = addr (countAddr a) := by
      unfold countAddr countOffset
      rw [state,← ha.preset,hp,addr,addr,addr,BitVec.ofNat_add]
      rfl
    obtain ⟨t,ht,path,x,r,m',sp'⟩ := readAt ha h (by unfold startCheck;rw [hp];decide)
      5 19 4400 (by decide) (by unfold inst startCheck;rw [hp];rfl) sp
      (inRead ha h input.fit input.readable) loc _ (input.agree (space ha) before)
    refine ⟨t,?_,?_,m',sp',x,fun k hk _ nd => r k hk nd⟩
    · rw [show checkLimit e = startCheck e+1 by unfold checkLimit startCheck;rw [hp];rfl]
      exact ht
    · rw [loadCountLog,hp];exact path

def loadBaseLog (e : Setup) (a : Args) :=
  if e.pr = .mainnet then [ev e (startIndex e),ev e (startIndex e+1),ev e (startIndex e+2) (rd (dataAddr a) 8)]
  else [ev e (startIndex e) (rd (dataAddr a) 8)]

theorem loadBase (ha : Admitted e m a) (he : Entry m a) (h : Ready e (startIndex e) s)
    (sp : s.sp = addr (frame e)) (before : Before (stack e.env) m s.mem.read8)
    (state : get s 19 = addr a.state) :
    ∃ t, Ready e (afterIndex e) t ∧ Segment e s t (loadBaseLog e a) ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      get t 4 = addr (baseOffset m a) ∧ ∀ k, k < 31 → k ≠ 16 → k ≠ 4 → get t k = get s k := by
  have input := baseInput he
  cases hp : e.pr
  · have c0 : inst e (startIndex e) = movZ 16 296 := by unfold inst startIndex;rw [hp];rfl
    obtain ⟨s1,h1,p0,x0,r0,m0,sp0⟩ := register ha h (by unfold startIndex;rw [hp];decide) c0 rfl rfl
      16 (by decide) 296 (by rw [movZStep];rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
    have c1 : inst e (startIndex e+1) = extendHigh := by unfold inst startIndex;rw [hp];rfl
    obtain ⟨s2,h2,p1,x1,r1,m1,sp1⟩ := register ha h1 (by unfold startIndex;rw [hp];decide) c1 rfl rfl
      16 (by decide) _ (extendEval _ _ _ x0 (by decide)) []
      (Event.mk.injEq .. |>.mpr ⟨h1.pc,sp0.trans sp,rfl,rfl⟩)
    have loc : get s2 19 + get s2 16 = addr (dataAddr a) := by
      rw [r1 _ (by decide) (by decide),r0 _ (by decide) (by decide),state,x1]
      unfold dataAddr dataOffset
      rw [← ha.preset,hp,addr,addr,BitVec.ofNat_add];rfl
    obtain ⟨t,ht,path,x,r,m',sp'⟩ := regRead ha h2 (by unfold startIndex;rw [hp];decide)
      (sp1.trans (sp0.trans sp)) (by rw [m1,m0];exact before) _ 4 input (by decide)
      (by unfold inst startIndex;rw [hp];rfl) loc
    refine ⟨t,?_,?_,m'.trans (m1.trans m0),sp'.trans (sp1.trans sp0),x,fun k hk n16 nd =>
      (r k hk nd).trans ((r1 k hk n16).trans (r0 k hk n16))⟩
    · rw [show afterIndex e = startIndex e+3 by unfold afterIndex startIndex;rw [hp];rfl]
      exact ht
    · rw [loadBaseLog,ite_eq_left hp];exact p0.join (p1.join path)
  · have loc : get s 19 + addr 4392 = addr (dataAddr a) := by
      unfold dataAddr dataOffset
      rw [state,← ha.preset,hp,addr,addr,addr,BitVec.ofNat_add]
      rfl
    obtain ⟨t,ht,path,x,r,m',sp'⟩ := readAt ha h (by unfold startIndex;rw [hp];decide)
      4 19 4392 (by decide) (by unfold inst startIndex;rw [hp];rfl) sp
      (inRead ha h input.fit input.readable) loc _ (input.agree (space ha) before)
    refine ⟨t,?_,?_,m',sp',x,fun k hk _ nd => r k hk nd⟩
    · rw [show afterIndex e = startIndex e+1 by unfold afterIndex startIndex;rw [hp];rfl]
      exact ht
    · rw [loadBaseLog,hp];exact path

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
