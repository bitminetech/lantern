import LanternProofs.RISCV64.ValidatorReward.Epilogue

noncomputable section
namespace Lantern.Proofs.RISCV64.ValidatorReward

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

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)
variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open BalanceCall (Inputs inputs status)

open GetTotalActiveBalance (validatorsOffset validatorsCountOffset validatorsPartOffset)

def rootPart (e : Env) (a : Args) (l : Site) (ys : List Event) :=
  if l.k then rootTrace e a l ++ ys else []

def restEv (e : Env) (m : Memory) (a : Args) (l : Site) (ys : List Event) :=
  [⟨e.base+22#64,frame e a,[],none⟩] ++ (if good m a then rootPart e a l ys ++
    (lookupTrace e m a l ++ (mathTrace e a l ++ storeEv e a l)) else []) ++ epiEv e a l

structure RootPath (e : Env) (m : Memory) (a : Args) (l : Site) (ys : List Event) : Prop where
  steps : ys.length ≤ 394
  path : good m a → l.k = true → ys.map Event.pc = lantern_integer_squareroot.pcs l.root (total m a)
  access : good m a → l.k = true → ys.flatMap Event.accesses = rootAccess e a
  flat : ∀ ev ∈ ys, ev.sp = frame e a ∧ ev.target = none

theorem prepare (h : Layout e a l) (v : Valid e m a) (r : Resume e m a t)
    (ready : Ready e a l u t 24) (ok : good m a) :
    ∃ w s ys, RootPath e m a l ys ∧ Segment e u t w s (rootPart e a l ys) ∧ RootDone e m a l w s := by
  cases hk : l.k
  · refine ⟨u,t,[],⟨by decide,by simp [hk],by simp [hk],by simp⟩,?_,later h hk r ready ok⟩
    rw [rootPart,hk];intro z f xs rest;exact rest
  · obtain ⟨u2,s2,pre,mem,lift⟩ := callRoot h v hk ready r.outside
    obtain ⟨u3,s3,ys,root,walk,pcs,len,ac,flat⟩ := rootRun h v r hk pre mem ok
    refine ⟨u3,s3,ys,⟨len,fun _ _ => pcs,fun _ _ => ac,flat⟩,?_,root⟩
    rw [rootPart,hk,ite_eq_left rfl];exact lift walk

theorem afterCall (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (r : Resume e m a t) (ready : Ready e a l u t 22) :
    ∃ w s ys, RootPath e m a l ys ∧ Walk e.canRead u t w s (restEv e m a l ys) ∧
      Returned e ⟨w,s⟩ ∧ ScalarBoard w ∧ Post e m a s := by
  obtain ⟨u1,s1,p,f,r1⟩ := testStatus h v ready r
  unfold branchPC at f
  by_cases ok : good m a
  · rw [ite_eq_left ok] at f
    obtain ⟨u2,s2,ys,path,part,root⟩ := prepare h v r1 f ok
    obtain ⟨u3,s3,start,look,mem,eff⟩ := lookup h v ent root
    have math : ∃ u4 s4, Segment e u3 s3 u4 s4 (mathTrace e a l) ∧ Ready e a l u4 s4 (off100 l) ∧
        s4.mem = s2.mem ∧ s4.reg 28#5 = addr a.out ∧ (s4.reg 5#5).toNat = reward m a := by
      cases hk : l.k
      · exact compute_later h v hk ok root start mem eff
      · exact compute_phase0 h v hk ent root start mem eff
    obtain ⟨u4,s4,run,loaded,eq,dest,amt⟩ := math
    obtain ⟨u5,s5,store,last,post⟩ := storeResult h v ent root ok loaded eq dest amt
    obtain ⟨w,z,finish,ret,board,done'⟩ := leaveFrame h v last post
    refine ⟨w,z,ys,path,?_,ret,board,done'⟩
    rw [restEv,ite_eq_left ok,List.append_assoc]
    exact p ((part.join (look.join (run.join store))) finish)
  rw [ite_eq_right ok] at f
  have post : Post e m a s1 := by
    refine ⟨r1.caller,fun p _ ns => (r1.outside p ns).trans (v.memory _),?_⟩
    have st : (s1.reg 10#5).toNat = GetBaseReward.code m a := r1.status
    with_reducible refine GetBaseReward.finish (f := s1.mem) ent st ?_ ?_
    · intro _ p hp
      exact (r1.outside _ (fun st => (v.stackApart p st).2.2 hp)).trans (v.memory _)
    · exact fun eq => (ok (r1.status.symm.trans eq)).elim
  obtain ⟨_,_,walk,ret,board,done⟩ := leaveFrame h v f post
  refine ⟨_,_,[],⟨by decide,fun yes => (ok yes).elim,fun yes => (ok yes).elim,by simp⟩,?_,ret,board,done⟩
  rw [restEv,ite_eq_right ok]
  exact p walk

end Lantern.Proofs.RISCV64.ValidatorReward
