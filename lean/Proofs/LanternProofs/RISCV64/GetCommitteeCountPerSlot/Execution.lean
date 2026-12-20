import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Publish


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

def endLog (e : Setup) (a : Args) (bad : Bool) : List Event :=
  (if bad then [quiet e (shortPC e)] else [rwEvent e (finalPos e 12) true a.out 8,quiet e (finalPos e 16)]) ++ restoreLog e bad

def returnLog (e : Setup) (bad : Bool) := [returnEvent e bad]

inductive Execution (e : Setup) (m : Lantern.Reference.Memory) (a : Args) : List Event → Prop where
  | short (lt : a.room < required m a)
    : Execution e m a (beginLog e a ++ (endLog e a true ++ returnLog e true))
  | full (le : required m a ≤ a.room) {s t : CPU} {l : List Event}
    (performed : Computation e m a s t l)
    : Execution e m a (beginLog e a ++ (l ++ (endLog e a false ++ returnLog e false)))

theorem unchangedOutput (ha : Admitted e m a) (he : Entry m a)
    (prev : Before (stack e.env) m s.mem) : SameBytes m s.mem a.out 8 := by
  intro j hj
  have fit := he.outputFit
  have inc : Within a.out 8 (addr (a.out+j)) := by
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
    omega
  exact prev _ fun hs => ((space ha).apart _ hs).2.2 inc

theorem executed (ha : Admitted e m a) (he : Entry m a) :
    ∃ (f : Final) (l : List Event), Walk e.layout e.sail e.cpu f.sail f.cpu l ∧
      Execution e m a l ∧ Returned e.env f ∧
      result m a (f.cpu.reg 10).toNat f.cpu.mem ∧ After (stack e.env) a m f.cpu.mem := by
  obtain ⟨u0,s0,h0,l0,b0,q0,base⟩ := beginCount ha he
  by_cases small : a.room < required m a
  · rw [ite_eq_left small] at h0
    obtain ⟨u3,s3,h3,l3,r3⟩ := status1 ha h0 base.sp
    have m3 := r3.mem
    have v3 := r3.value
    have q3 : Secured e s3 := by unfold Secured;rw [m3];exact q0
    have sp3 := (r3.other 2 (by decide)).trans base.sp
    obtain ⟨u4,s4,h4,l4,m4,v4,restored⟩ := restore ha true h3 sp3 q3
      (by rw [r3.other 3 (by decide),base.k3])
      (by rw [r3.other 4 (by decide),base.k4])
      (by rw [r3.other 8 (by decide),base.k8])
      (by rw [r3.other 27 (by decide),base.k27])
    obtain ⟨f,ret,returned,mf,vf⟩ := finish ha true h4 restored
    have tail := l3.join l4
    refine ⟨f,_,l0.1 (tail.1 ret),.short small,returned,?_,?_⟩
    · rw [result,vf,v4,v3,mf,m4,m3,ite_eq_right (Nat.not_le.mpr small)]
      exact ⟨rfl,unchangedOutput ha he b0⟩
    · rw [mf,m4,m3];exact b0.after a
  · rw [ite_eq_right small] at h0
    have size := Nat.le_of_not_lt small
    obtain ⟨u1,s1,l,h1,walk,comp,c⟩ := calculate ha he h0 base b0
    obtain ⟨u2,s2,h2,l2,r2,w⟩ := output ha he h1 c
    have q2 := outKept ha (q0.keep c.saved) w
    have sp2 := (r2 2).trans c.sp
    obtain ⟨u3,s3,h3,l3,r3⟩ := status0 ha h2 sp2
    have m3 := r3.mem
    have v3 := r3.value
    have q3 : Secured e s3 := by unfold Secured;rw [m3];exact q2
    have sp3 := (r3.other 2 (by decide)).trans sp2
    obtain ⟨u4,s4,h4,l4,m4,v4,restored⟩ := restore ha false h3 sp3 q3
      (by rw [r3.other 3 (by decide),r2 3,c.k3])
      (by rw [r3.other 4 (by decide),r2 4,c.k4])
      (by rw [r3.other 8 (by decide),r2 8,c.k8])
      (by rw [r3.other 27 (by decide),r2 27,c.k27])
    obtain ⟨f,ret,returned,mf,vf⟩ := finish ha false h4 restored
    have tail := (l2.join l3).join l4
    refine ⟨f,_,l0.1 (walk (tail.1 ret)),.full size comp,returned,?_,?_⟩
    · rw [result,vf,v4,v3,mf,m4,m3,ite_eq_left size]
      exact ⟨rfl,by simpa only [answer] using answerFit m a,by unfold answer at w;exact w.value⟩
    · rw [mf,m4,m3]
      exact ⟨fun p hs ho => (w.away p ho).trans (c.before p hs)⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
