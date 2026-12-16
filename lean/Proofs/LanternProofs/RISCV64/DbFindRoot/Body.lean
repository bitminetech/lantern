import LanternProofs.RISCV64.DbFindRoot.Compute

noncomputable section
namespace Lantern.Proofs.RISCV64.DbFindRoot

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

open Lantern.Reference.DbFindRoot

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open Lantern.Reference (Memory)

def reload (e : Env) (a : Args) : List Event :=
  [⟨e.base+36#64,frame e a,[⟨false,cell e a 8,8⟩],none⟩]

def restEv (e : Env) (m : Memory) (a : Args) (l : Site) :=
  testTrace e a ++ ((if found m a = missing then [] else calcTrace e a) ++
    (reload e a ++ (storeEv e a l ++ epiEv e a l)))

theorem afterCall (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (r : Resume e m a t) (ready : Ready e a l u t 16) :
    ∃ w s, Walk e.canRead u t w s (restEv e m a l) ∧
      Returned e ⟨w,s⟩ ∧ ScalarBoard w ∧ Post e m a s := by
  obtain ⟨w,s,p,rs,mem,x⟩ := checkIndex h v ent r ready
  unfold branchPC at rs
  have select : ∃ z f, Segment e w s z f (if found m a = missing then [] else calcTrace e a) ∧
      Ready e a l z f 36 ∧ f.mem = t.mem ∧ f.reg 10#5 = addr (ref m a) := by
    rw [expected]
    by_cases miss : found m a = missing
    · rw [ite_eq_left miss] at rs
      rw [ite_eq_left miss,ite_eq_left miss]
      exact ⟨w,s,fun _ _ _ q => q,rs,mem,by rw [x,miss]⟩
    rw [ite_eq_right miss] at rs
    rw [ite_eq_right miss,ite_eq_right miss]
    exact compute h v ent r rs mem x
  obtain ⟨z,f,q,rf,mf,vf⟩ := select
  have dim := dims a
  obtain ⟨u1,s1,h1,p0,m1,v1,r1⟩ := putStep (pc:=38) h v rf (at36 l)
    (retire_62a2 (rf.act h v) (by rw [rf.stack];exact cellWin v 8 (by omega))
      (by rw [rf.stack];exact cellAligned v 8 (by omega) (by decide))
      (by rw [rf.stack];exact cellSpan v 8 (by omega)))
    5#5 (read64Mem f.mem (cell e a 8)) [⟨false,cell e a 8,8⟩] (by decide) (by decide)
    (by decide) rfl rfl (by unfold cell;rw [← rf.stack];rfl) (by unfold cell;rw [← rf.stack];rfl) rfl


  have dest : s1.reg 5#5 = addr a.out := by rw [v1,mf,r.out]
  have amt : (s1.reg 10#5).toNat = ref m a := by
    rw [r1 _ (by decide) (by decide),vf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ent.refLt]
  obtain ⟨u2,s2,store,last,post⟩ := storeResult h v ent r h1 (m1.trans mf) dest amt
  obtain ⟨_,_,walk,ret,board,done⟩ := leaveFrame h v last post
  exact ⟨_,_,p (q (p0 (store walk))),ret,board,done⟩

end Lantern.Proofs.RISCV64.DbFindRoot
