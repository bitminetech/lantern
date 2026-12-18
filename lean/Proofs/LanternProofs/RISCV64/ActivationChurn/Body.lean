import LanternProofs.RISCV64.ActivationChurn.Epilogue

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

open Lantern.Proofs.RISCV64.BalanceChurn (SailDWalk)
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

open Lantern.Reference.ActivationChurn

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def successEv (k : Kind) (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  [cfgEv k e] ++ loadEv k e a ++ chooseEv k e m a ++ [destEv k e] ++ storeEv k e a

theorem success (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (r : Resume k e m a t) (ok : good m a) (ready : Ready k e l u t (body k + 10)) :
    ∃ w s, Segment e u t w s (successEv k e m a) ∧ Ready k e l w s (body k + 32) ∧ Post k e m a s := by
  obtain ⟨_,_,p0,f0,h0,c0⟩ := reloadCfg h v ready r.cfg
  obtain ⟨_,_,p1,f1,h1,total,q⟩ := readPair h v ent r ok f0 h0 c0
  obtain ⟨_,_,p2,f2,h2,amt⟩ := chooseMin h v f1 total q
  obtain ⟨_,_,p3,f3,h3,out,value⟩ := reloadDest h v f2 (by rw [h2,h1]; exact r.out)
  obtain ⟨_,_,p4,f4,post⟩ := storeResult h v ent r ok f3 (h3.trans (h2.trans h1))
    out (by rw [value,amt])
  exact ⟨_,_,((((p0.join p1).join p2).join p3).join p4),f4,post⟩

def restEv (k : Kind) (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  [⟨e.base + BitVec.ofNat 64 (body k + 8),frame e,[],none⟩] ++ (if good m a then successEv k e m a else []) ++ epiEv k e

theorem afterCall (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (r : Resume k e m a t) (ready : Ready k e l u t (body k + 8)) :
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
    with_reducible refine Lantern.Reference.ActivationCall.finish (f := s1.mem) r1.status ent ?_ ?_
    · intro _ p hp
      exact (r1.outside _ (fun st => (v.stackApart p st).2.2 hp)).trans (v.memory _)
    · exact fun eq => (ok (r1.status.symm.trans eq)).elim
  obtain ⟨_,_,walk,ret,board,done⟩ := leaveFrame h v f post
  exact ⟨_,_,p walk,ret,board,done⟩

end Lantern.Proofs.RISCV64.ActivationChurn
