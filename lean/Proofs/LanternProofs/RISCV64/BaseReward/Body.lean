import LanternProofs.RISCV64.BaseReward.Compute

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BaseReward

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

open Lantern.Reference.GetBaseRewardPerIncrement

variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def restEv (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (ys : List Event) :=
  [⟨e.base+16#64,frame e,[],none⟩] ++
    (if good m a then rootTrace e l ++ (ys ++ (mathTrace e ++ storeEv e a)) else []) ++ epiEv e

structure RootPath (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (ys : List Event) : Prop where
  steps : ys.length ≤ 394
  path : good m a → ys.map Event.pc = lantern_integer_squareroot.pcs l.root (total m a)
  access : good m a → ys.flatMap Event.accesses = rootAccess e
  flat : ∀ ev ∈ ys, ev.sp = frame e ∧ ev.target = none

theorem afterCall (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (r : Resume e m a t) (ready : Ready e l u t 16) :
    ∃ w s ys, RootPath e m a l ys ∧ SailDWalk e.canRead 0 u t w s (restEv e m a l ys) ∧
      Returned e ⟨w,s⟩ ∧ ScalarBoard w ∧ Post e m a s := by
  obtain ⟨u1,s1,p,f,r1⟩ := testStatus h v ready r
  unfold branchPC at f
  by_cases ok : good m a
  · rw [ite_eq_left ok] at f
    obtain ⟨u2,s2,pre,mem,lift⟩ := callRoot h v f r1.outside
    obtain ⟨u3,s3,ys,root,walk,pcs,len,ac,flat⟩ := rootRun h v r1 pre mem ok
    obtain ⟨u4,s4,math,loaded,eq,dest,amt⟩ := compute h v root
    obtain ⟨u5,s5,store,last,post⟩ := storeResult h v ent root ok loaded eq dest amt
    obtain ⟨w,z,finish,ret,board,done'⟩ := leaveFrame h v last post
    refine ⟨w,z,ys,⟨len,fun _ => pcs,fun _ => ac,flat⟩,?_,ret,board,done'⟩
    unfold restEv
    rw [ite_eq_left ok,List.append_assoc,List.append_assoc,List.append_assoc]
    exact p (lift (nested walk ((math.join store) finish)))
  rw [ite_eq_right ok] at f
  have post : Post e m a s1 := by
    refine ⟨r1.caller,fun p _ ns => (r1.outside p ns).trans (v.memory _),?_⟩
    with_reducible refine Lantern.Reference.GetBaseRewardPerIncrement.finish (f := s1.mem) r1.status ?_ ?_
    · intro _ p hp
      exact (r1.outside _ (fun st => (v.stackApart p st).2.2 hp)).trans (v.memory _)
    · exact fun eq => (ok (r1.status.symm.trans eq)).elim
  obtain ⟨_,_,walk,ret,board,done⟩ := leaveFrame h v f post
  refine ⟨_,_,[],⟨by decide,fun yes => (ok yes).elim,fun yes => (ok yes).elim,by simp⟩,?_,ret,board,done⟩
  unfold restEv
  rw [ite_eq_right ok]
  exact p walk

end Lantern.Proofs.RISCV64.BaseReward
