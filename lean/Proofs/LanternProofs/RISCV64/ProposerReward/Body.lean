import LanternProofs.RISCV64.ProposerReward.Epilogue

noncomputable section
namespace Lantern.Proofs.RISCV64.ProposerReward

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

open Lantern.Reference.GetProposerReward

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

open BalanceCall (Inputs inputs status)

open GetTotalActiveBalance (validatorsOffset validatorsCountOffset validatorsPartOffset)

def mathTrace (e : Env) (a : Args) : List Event :=
  [⟨e.base+18#64,frame e a,[⟨false,cell e a 8,8⟩],none⟩,⟨e.base+20#64,frame e a,[],none⟩,
   ⟨e.base+22#64,frame e a,[],none⟩,⟨e.base+26#64,frame e a,[⟨false,cell e a 0,8⟩],none⟩]

theorem compute (h : Layout e a l) (v : Valid e m a) (r : Resume e m a t)
    (ready : Ready e a l u t 18) (ok : good m a) :
    ∃ w s, Segment e u t w s (mathTrace e a) ∧ Ready e a l w s 28 ∧
      s.mem = t.mem ∧ s.reg 6#5 = addr a.out ∧ (s.reg 5#5).toNat = reward m a := by
  have dim := dims a
  have held := r.result ok
  have value : (read64Mem t.mem (cell e a 8)).toNat = GetBaseReward.reward m a := by
    have read := read64Mem_eq_u64At t.mem _ (cellFits v 8 (by omega))
    rw [addrNat] at read
    exact read.trans held.2
  obtain ⟨u1,s1,h1,p0,m1,v1,_⟩ := putStep (pc:=20) h v ready (at18 l)
    (retire_62a2 (ready.act h v) (by rw [ready.stack];exact cellWin v 8 (by omega))
      (by rw [ready.stack];exact cellAligned v 8 (by omega) (by decide))
      (by rw [ready.stack];exact cellSpan v 8 (by omega)))
    5#5 (read64Mem t.mem (cell e a 8)) [⟨false,cell e a 8,8⟩] (by decide) (by decide)
    (by decide) rfl rfl (by unfold cell;rw [← ready.stack];rfl) (by unfold cell;rw [← ready.stack];rfl) rfl
  obtain ⟨u2,s2,h2,p1,m2,v2,r2⟩ := putStep (pc:=22) h v h1 (at20 l)
    (retire_4321 (h1.act h v)) 6#5 8#64 [] (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl
  have nz : s2.reg 6#5 ≠ 0#64 := by rw [v2];decide
  obtain ⟨u3,s3,h3,p2,m3,v3,_⟩ := putStep (pc:=26) h v h2 (at22 l)
    (retire_0262d2b3 (h2.act h v) nz) 5#5
    (BitVec.ofNat 64 ((s2.reg 5#5).toNat / (s2.reg 6#5).toNat)) [] (by decide) (by decide)
    (by decide) rfl rfl (by
      change cpuPut (cpuAdvance s2 4) 5#5 (if s2.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else
        BitVec.ofNat 64 ((s2.reg 5#5).toNat / (s2.reg 6#5).toNat)) = _
      rw [ite_eq_right nz]) rfl rfl
  obtain ⟨u4,s4,h4,p3,m4,v4,r4⟩ := putStep (pc:=28) h v h3 (at26 l)
    (retire_6302 (h3.act h v) (by rw [h3.stack];exact cellWin v 0 (by omega))
      (by rw [h3.stack];exact cellAligned v 0 (by omega) (by decide))
      (by rw [h3.stack];exact cellSpan v 0 (by omega)))
    6#5 (read64Mem s3.mem (cell e a 0)) [⟨false,cell e a 0,8⟩] (by decide) (by decide)
    (by decide) rfl rfl (by unfold cell;rw [← h3.stack];rfl) (by unfold cell;rw [← h3.stack];rfl) rfl
  refine ⟨u4,s4,p0.join (p1.join (p2.join p3)),h4,?_,?_,?_⟩
  · rw [m4,m3,m2,m1]
  · rw [v4,m3,m2,m1,r.out]
  · rw [r4 _ (by decide) (by decide),v3,v2,r2 _ (by decide) (by decide),v1,value,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) held.1)]
    rfl

def restEv (e : Env) (m : Memory) (a : Args) (l : Site) :=
  [⟨e.base+16#64,frame e a,[],none⟩] ++
    (if good m a then mathTrace e a ++ storeEv e a l else []) ++ epiEv e a l

theorem afterCall (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (r : Resume e m a t) (ready : Ready e a l u t 16) :
    ∃ w s, Walk e.canRead u t w s (restEv e m a l) ∧
      Returned e ⟨w,s⟩ ∧ ScalarBoard w ∧ Post e m a s := by
  obtain ⟨u1,s1,p,f,r1⟩ := testStatus h v ready r
  unfold branchPC at f
  by_cases ok : good m a
  · rw [ite_eq_left ok] at f
    obtain ⟨u4,s4,run,loaded,eq,dest,amt⟩ := compute h v r1 f ok
    obtain ⟨u5,s5,store,last,post⟩ := storeResult h v ent r1 ok loaded eq dest amt
    obtain ⟨w,z,finish,ret,board,done'⟩ := leaveFrame h v last post
    refine ⟨w,z,?_,ret,board,done'⟩
    rw [restEv,ite_eq_left ok,List.append_assoc]
    exact p ((run.join store) finish)
  rw [ite_eq_right ok] at f
  have post : Post e m a s1 := by
    refine ⟨r1.caller,fun p _ ns => (r1.outside p ns).trans (v.memory _),?_⟩
    have st : (s1.reg 10#5).toNat = GetBaseReward.code m a := r1.status
    with_reducible refine GetProposerReward.finish (f := s1.mem) ent st ?_ ?_
    · intro _ p hp
      exact (r1.outside _ (fun st => (v.stackApart p st).2.2 hp)).trans (v.memory _)
    · exact fun eq => (ok (r1.status.symm.trans eq)).elim
  obtain ⟨_,_,walk,ret,board,done⟩ := leaveFrame h v f post
  refine ⟨_,_,?_,ret,board,done⟩
  rw [restEv,ite_eq_right ok]
  exact p walk

end Lantern.Proofs.RISCV64.ProposerReward
