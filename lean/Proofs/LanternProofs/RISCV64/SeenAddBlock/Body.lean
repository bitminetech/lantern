import LanternProofs.RISCV64.SeenAddBlock.Epilogue

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBlock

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

open Lantern.Reference.SeenAddBlock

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



def goodTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  copy4Trace e a m ++ (⟨e.base+206#64,frame e a,[],none⟩ :: epiEv e a 208)

def fullTrace (e : Env) (a : Args) :=
  (⟨e.base+214#64,frame e a,[],none⟩ : Event) :: epiEv e a 216

def appendTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  countTrace e a ++ (copy0Trace e a m ++ (copy2Trace e a m ++
    (⟨e.base+196#64,frame e a,[],none⟩ :: goodTrace e m a)))

def tailTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if found m a = missing then
    missTrace e a ++ (limitTrace e a ++ (⟨e.base+148#64,frame e a,[],none⟩ ::
      if a.count < capacity a then appendTrace e m a else fullTrace e a))
  else hitTrace e a ++ goodTrace e m a

theorem commit (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (c : Cursor e a l u s 198) (loc : Locals e m a s) (pr : Progress (stack e) m a 4 s.mem)
    (dst : s.reg 10#5 = addr (dest m a)) :
    ∃ z f, Walk e.canRead u s z f (goodTrace e m a) ∧ Returned e ⟨z,f⟩ ∧ Post e m a f := by
  obtain ⟨u1,s1,c1,p1,k1,r1⟩ := copy4 h v ent c loc pr dst
  obtain ⟨u2,s2,c2,p2,m2,x2,_⟩ := putStep (pc:=208) h v c1 (at206 l) (retire_4501 (c1.act h v))
    10#5 0#64 [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have post : Post e m a s2 := by
    refine ⟨by rw [m2];exact k1.caller,by rw [m2];exact r1.stable,?_⟩
    rw [m2,x2];exact r1.finish
  obtain ⟨w,t,walk,ret,_,res⟩ := leaveFrame h v c2 post (at208 l) (at210 l) (at212 l)
  exact ⟨w,t,p1 (p2 walk),ret,res⟩

theorem afterCall (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (r : Resume e m a l u s) :
    ∃ z f, Walk e.canRead u s z f (tailTrace e m a) ∧ Returned e ⟨z,f⟩ ∧ Post e m a f := by
  have loc : Locals e m a s := ⟨r.caller,r.payload,r.slot⟩
  have same : Unchanged (stack e) m a s.mem := fun q ns _ => (r.outside q ns).trans (v.memory q)
  unfold tailTrace
  split
  · rename_i miss
    obtain ⟨u1,s1,c1,p1,m1,_⟩ := missPath h v ent r miss
    have out : Outside e s1 := by intro q ns;rw [m1];exact r.outside q ns
    obtain ⟨u2,s2,c2,p2,m2,tab,cnt,cap,seen,key,stride⟩ := limit h v ent c1 out
      (by rw [m1];exact r.seen) (by rw [m1];exact r.root)
    obtain ⟨u3,s3,c3,p3,m3,r3⟩ := checkSpace h v ent c2 cnt cap
    have mem := m3.trans (m2.trans m1)
    have stable : Unchanged (stack e) m a s3.mem := mem.symm ▸ same
    unfold capPC at c3
    split
    · rename_i ok
      rw [ite_eq_left ok] at c3
      obtain ⟨u4,s4,c4,p4,k4,g4,d4,x4⟩ := increment h v ent c3 (loc.same mem) stable miss (.inr ok)
        ((r3 _).trans cnt) ((r3 _).trans stride) ((r3 _).trans tab) ((r3 _).trans seen) ((r3 _).trans key)
      obtain ⟨u5,s5,c5,p5,k5,g5,d5,x5⟩ := copy0 h v ent c4 k4 g4 d4 x4 miss
      obtain ⟨u6,s6,c6,p6,k6,g6,d6,_⟩ := copy2 h v ent c5 k5 g5 d5 x5 miss
      obtain ⟨u7,s7,c7,p7,m7,d7,_⟩ := putStep (pc:=198) h v c6 (at196 l) (retire_8516 (c6.act h v))
        10#5 (s6.reg 5#5) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
      obtain ⟨z,f,w,ret,res⟩ := commit h v ent c7 (k6.same m7) (m7.symm ▸ g6) (d7.trans d6)
      exact ⟨z,f,p1 (p2 (p3 (p4 (p5 (p6 (p7 w)))))),ret,res⟩
    · rename_i no
      rw [ite_eq_right no] at c3
      have fail : ¬sufficient m a := by simp [sufficient,miss,no]
      obtain ⟨u4,s4,c4,p4,m4,v4,_⟩ := putStep (pc:=216) h v c3 (at214 l) (retire_4505 (c3.act h v))
        10#5 1#64 [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
      have post : Post e m a s4 := by
        refine ⟨by rw [m4,mem];exact r.caller,m4.symm ▸ stable,?_⟩
        rw [v4];exact fullResult fail
      obtain ⟨z,f,w,ret,_,res⟩ := leaveFrame h v c4 post (at216 l) (at218 l) (at220 l)
      exact ⟨z,f,p1 (p2 (p3 (p4 w))),ret,res⟩
  · rename_i hit
    obtain ⟨u1,s1,c1,p1,m1,d1⟩ := hitPath h v ent r hit
    have pr := startHit ent hit (fun q rd =>
      (r.outside q (fun st => (v.stackApart q st).2.1 rd)).trans (v.memory q)) same
    obtain ⟨z,f,w,ret,res⟩ := commit h v ent c1 (loc.same m1) (m1.symm ▸ pr) d1
    exact ⟨z,f,p1 w,ret,res⟩

end Lantern.Proofs.RISCV64.SeenAddBlock
