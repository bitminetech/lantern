import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Publish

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

def endLog (e : Setup) (a : Args) (bad : Bool) : List Event :=
  (if bad then [ev e (shortPC e)] else [ev e (pos e 16) (wr a.out 8),ev e (pos e 17)]) ++ restoreLog e bad

def returnLog (e : Setup) (bad : Bool) := [returnEvent e bad]

inductive Execution (e : Setup) (m : Lantern.Reference.Memory) (a : Args) : List Event → Prop where
  | short (lt : a.room < required m a)
    : Execution e m a (beginLog e a ++ (endLog e a true ++ returnLog e true))
  | full (le : required m a ≤ a.room) {s t : State} {l : List Event}
    (performed : Computation e m a s t l)
    : Execution e m a (beginLog e a ++ (l ++ (endLog e a false ++ returnLog e false)))

theorem unchangedOutput (ha : Admitted e m a) (he : Entry m a)
    (prev : Before (stack e.env) m s.mem.read8) : SameBytes m s.mem.read8 a.out 8 := by
  intro j hj
  have fit := he.outputFit
  have inc : Within a.out 8 (addr (a.out+j)) := by
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
    omega
  exact prev _ fun hs => ((space ha).apart _ hs).2.2 inc

theorem executed (ha : Admitted e m a) (he : Entry m a) :
    ∃ (f : State) (l : List Event), DWalk e.env.prog e.env.mkEvent 0 e.state f l ∧
      Execution e m a l ∧ Returned e.env f ∧
      result m a (get f 0).toNat f.mem.read8 ∧ After (stack e.env) a m f.mem.read8 := by
  obtain ⟨s0,h0,l0,b0,q0,base⟩ := beginCount ha he
  by_cases small : a.room < required m a
  · rw [ite_eq_left small] at h0
    obtain ⟨s3,h3,l3,v3,r3,m3,p3⟩ := status1 ha h0 base.sp
    have q3 : Secured e s3 := by unfold Secured;rw [m3];exact q0
    have sp3 := p3.trans base.sp
    obtain ⟨s4,h4,l4,m4,v4,restored⟩ := restore ha true h3 sp3 q3
      (by rw [r3 18 (by decide) (by decide),base.k18])
    obtain ⟨f,ret,returned,mf,vf⟩ := finish ha true h4 restored
    have tail := l3.join l4
    refine ⟨f,_,l0 (tail ret),.short small,returned,?_,?_⟩
    · rw [result,vf,v4,v3,mf,m4,m3,ite_eq_right (Nat.not_le.mpr small)]
      exact ⟨rfl,unchangedOutput ha he b0⟩
    · rw [mf,m4,m3];exact b0.after a
  · rw [ite_eq_right small] at h0
    have size := Nat.le_of_not_lt small
    obtain ⟨s1,l,h1,walk,comp,c⟩ := calculate ha he h0 base b0
    obtain ⟨s2,h2,l2,w,r2,p2⟩ := output ha he h1 c
    have q2 := outKept ha (q0.keep c.saved) w
    have sp2 := p2.trans c.sp
    obtain ⟨s3,h3,l3,v3,r3,m3,p3⟩ := status0 ha h2 sp2
    have q3 : Secured e s3 := by unfold Secured;rw [m3];exact q2
    have sp3 := p3.trans sp2
    obtain ⟨s4,h4,l4,m4,v4,restored⟩ := restore ha false h3 sp3 q3
      (by rw [r3 18 (by decide) (by decide),r2 18,c.k18])
    obtain ⟨f,ret,returned,mf,vf⟩ := finish ha false h4 restored
    have tail := (l2.join l3).join l4
    refine ⟨f,_,l0 (walk (tail ret)),.full size comp,returned,?_,?_⟩
    · rw [result,vf,v4,v3,mf,m4,m3,ite_eq_left size]
      exact ⟨rfl,by simpa only [answer] using answerFit m a,by unfold answer at w;exact w.value⟩
    · rw [mf,m4,m3]
      exact ⟨fun p hs ho => (w.away p ho).trans (c.before p hs)⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
