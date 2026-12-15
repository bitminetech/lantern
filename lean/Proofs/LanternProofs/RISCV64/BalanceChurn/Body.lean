import LanternProofs.RISCV64.BalanceChurn.Epilogue

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BalanceChurn

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.BalanceChurn

variable {k : Kind} {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def successEv (k : Kind) (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  cfgEv e k ++ loadEv k e a ++ divEv k e a ++ chooseEv k e m a ++ roundEv k e ++ lastEv e k ++ storeEv e a

theorem success (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (r : Resume e m a t) (ok : good m a) (ready : Ready k e l u t 22) :
    ∃ w s, Segment e u t w s (successEv k e m a) ∧ Ready k e l w s 68 ∧ Post k e m a s := by
  obtain ⟨_,_,p0,f0,h0,c0,d0⟩ := takeConfig h v ready r
  obtain ⟨_,_,p1,f1,h1,c1,d1,s1,q1⟩ := readPair h v ent r ok f0 h0 c0 d0
  obtain ⟨_,_,p2,f2,h2,d2,q2,lo⟩ := divide h v ent r f1 h1 c1 d1 s1 q1
  obtain ⟨_,_,p3,f3,h3,d3,amt⟩ := chooseMax h v f2 d2 q2 lo
  obtain ⟨_,_,p4,f4,h4,d4,value⟩ := roundDown h v f3 d3 amt
  obtain ⟨_,_,p5,f5,h5,out,value'⟩ := lateDest h v f4 d4 (by rw [h4,h3,h2]; exact r.out)
  obtain ⟨_,_,p6,f6,post⟩ := storeResult h v ent r ok f5 (h5.trans (h4.trans (h3.trans h2)))
    out (by rw [value',value])
  exact ⟨_,_,((((((p0.join p1).join p2).join p3).join p4).join p5).join p6),f6,post⟩

def restEv (k : Kind) (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  [⟨e.base + BitVec.ofNat 64 (20),frame e,[],none⟩] ++ (if good m a then successEv k e m a else []) ++ epiEv e

theorem afterCall (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (r : Resume e m a t) (ready : Ready k e l u t 20) :
    ∃ w s, SailDWalk e.canRead 0 u t w s (restEv k e m a) ∧ Returned e ⟨w,s⟩ ∧ ScalarBoard w ∧ Post k e m a s := by
  obtain ⟨u1,s1,p,f,r1⟩ := testStatus h v ready r
  unfold restEv
  unfold branchPC at f
  by_cases ok : good m a
  · rw [ite_eq_left ok] at f ⊢
    obtain ⟨_,_,seg,f',post⟩ := success h v ent r1 ok f
    obtain ⟨_,_,walk,ret,board,done⟩ := leaveFrame h v f' post
    exact ⟨_,_,(p.join seg) walk,ret,board,done⟩
  rw [ite_eq_right ok] at f ⊢
  have post : Post k e m a s1 := by
    refine ⟨r1.caller,fun p _ ns => (r1.outside p ns).trans (v.memory _),?_⟩
    with_reducible refine Lantern.Reference.BalanceCall.finish (f := s1.mem) r1.status ent ?_ ?_
    · intro _ p hp
      exact (r1.outside _ (fun st => (v.stackApart p st).2.2 hp)).trans (v.memory _)
    · exact fun eq => (ok (r1.status.symm.trans eq)).elim
  obtain ⟨_,_,walk,ret,board,done⟩ := leaveFrame h v f post
  exact ⟨_,_,p walk,ret,board,done⟩

end Lantern.Proofs.RISCV64.BalanceChurn
