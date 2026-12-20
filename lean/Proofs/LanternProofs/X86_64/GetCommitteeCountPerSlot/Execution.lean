import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Publish

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

def endLog (e : Setup) (_a : Args) (bad : Bool) : Log :=
  (if bad then [entry e (shortPC e) i495] else [entry e (pos e 63) i471,entry e (pos e 67) i475]) ++ restoreLog e bad

def endAccess (e : Setup) (a : Args) (bad : Bool) :=
  (if bad then [] else [wr a.out 8]) ++ restoreAccess e

structure Ended (e : Setup) (a : Args) (s : Cpu) (bad : Bool) : Prop where
  proof : ∃ t, Segment e s t (endLog e a bad) (endAccess e a bad) ∧
    fnAccessList (obs t (returnLog e bad)) = returnAccess e ∧
    calls e.env (obs t (returnLog e bad)) = [] ∧
    ∀ x ∈ obs t (returnLog e bad), shallow e x.1

inductive Execution (e : Setup) (m : Lantern.Reference.Memory) (a : Args) : Log → Prop where
  | short (lt : a.room < required m a)
    {s : Cpu} (startRun : Segment e e.cpu s (beginLog e a) (beginAccess e a)) (done : Ended e a s true)
    : Execution e m a (beginLog e a ++ (endLog e a true ++ returnLog e true))
  | full (le : required m a ≤ a.room) {s t : Cpu} {l : Log}
    (startRun : Segment e e.cpu s (beginLog e a) (beginAccess e a))
    (performed : Computation e m a s t l) (done : Ended e a t false)
    : Execution e m a (beginLog e a ++ (l ++ (endLog e a false ++ returnLog e false)))

theorem unchangedOutput (ha : Admitted e m a) (he : Entry m a)
    (prev : Before (stack e.env) m s.mem.read) : SameBytes m s.mem.read a.out 8 := by
  intro j hj
  have fit := he.outputFit
  have inc : Within a.out 8 (addr (a.out+j)) := by
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
    omega
  exact prev _ fun hs => ((space ha).apart _ hs).2.2 inc

theorem executed (ha : Admitted e m a) (he : Entry m a) :
    ∃ (f : Cpu) (l : Log), Run (fetch e) e.cpu l f ∧ closes 0 l = true ∧
      Execution e m a l ∧ Returned e.env f ∧
      result m a (f.regs.get .rax).toNat f.mem.read ∧ After (stack e.env) a m f.mem.read := by
  obtain ⟨s0,h0,l0,b0,q0,base⟩ := beginCount ha he
  by_cases small : a.room < required m a
  · rw [ite_eq_left small] at h0
    obtain ⟨s3,h3,l3,v3,r3,m3⟩ := status1 ha h0
    have q3 : Secured e s3 := by unfold Secured;rw [m3];exact q0
    have sp3 : s3.regs.get .rsp = addr (frame e) := by rw [r3 _ (by decide),base.sp]
    obtain ⟨s4,h4,l4,m4,v4,restored⟩ := restore ha true h3 sp3 q3
    obtain ⟨f,ret,close,returned,mf,vf,acc,calls,depth⟩ := finish ha true h4 restored
    have tail := l3.join l4
    have ended : Ended e a s0 true := ⟨s4,tail,acc,calls,depth⟩
    have done := tail.path.run.append ret
    have closed := tail.path.close _ close
    refine ⟨f,_,l0.run.append done,l0.path.close _ closed,.short small l0 ended,returned,?_,?_⟩
    · rw [result,vf,v4,v3,mf,m4,m3,ite_eq_right (Nat.not_le.mpr small)]
      exact ⟨rfl,unchangedOutput ha he b0⟩
    · rw [mf,m4,m3];exact b0.after a
  · rw [ite_eq_right small] at h0
    have size := Nat.le_of_not_lt small
    obtain ⟨s1,l,h1,walk,comp,c⟩ := calculate ha he h0 base b0
    obtain ⟨s2,h2,l2,w,r2⟩ := output ha he h1 c
    have q2 := outKept ha (q0.keep c.saved) w
    obtain ⟨s3,h3,l3,v3,r3,m3⟩ := status0 ha h2
    have q3 : Secured e s3 := by unfold Secured;rw [m3];exact q2
    have sp3 : s3.regs.get .rsp = addr (frame e) := by rw [r3 _ (by decide),r2,c.sp]
    obtain ⟨s4,h4,l4,m4,v4,restored⟩ := restore ha false h3 sp3 q3
    obtain ⟨f,ret,close,returned,mf,vf,acc,calls,depth⟩ := finish ha false h4 restored
    have tail := (l2.join l3).join l4
    have ended : Ended e a s1 false := ⟨s4,tail,acc,calls,depth⟩
    have done := tail.path.run.append ret
    have closed := tail.path.close _ close
    refine ⟨f,_,l0.run.append (walk.run.append done),l0.path.close _ (walk.close _ closed),.full size l0 comp ended,returned,?_,?_⟩
    · rw [result,vf,v4,v3,mf,m4,m3,ite_eq_left size]
      exact ⟨rfl,by simpa only [answer] using answerFit m a,by unfold answer at w;exact w.value⟩
    · rw [mf,m4,m3]
      exact ⟨fun p hs ho => (w.away p ho).trans (c.before p hs)⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
