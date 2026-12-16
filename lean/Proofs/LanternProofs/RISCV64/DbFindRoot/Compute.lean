import LanternProofs.RISCV64.DbFindRoot.Epilogue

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

def calcTrace (e : Env) (a : Args) : List Event :=
  [⟨e.base+28#64,frame e a,[⟨false,cell e a 0,8⟩],none⟩,
   ⟨e.base+30#64,frame e a,[⟨false,addr (a.table+8),8⟩],none⟩,
   ⟨e.base+34#64,frame e a,[],none⟩]

theorem compute (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (r : Resume e m a t)
    (ready : Ready e a l u s 28) (mem : s.mem = t.mem) (val : s.reg 10#5 = addr (found m a)) :
    ∃ w f, Segment e u s w f (calcTrace e a) ∧ Ready e a l w f 36 ∧
      f.mem = t.mem ∧ f.reg 10#5 = addr (found m a + first m a) := by
  have dim := dims a
  obtain ⟨u1,s1,h1,p0,m1,v1,r1⟩ := putStep (pc:=30) h v ready (at28 l)
    (retire_6282 (ready.act h v) (by rw [ready.stack];exact cellWin v 0 (by omega))
      (by rw [ready.stack];exact cellAligned v 0 (by omega) (by decide))
      (by rw [ready.stack];exact cellSpan v 0 (by omega)))
    5#5 (read64Mem s.mem (cell e a 0)) [⟨false,cell e a 0,8⟩] (by decide) (by decide)
    (by decide) rfl rfl (by unfold cell;rw [← ready.stack];rfl) (by unfold cell;rw [← ready.stack];rfl) rfl


  have ea : s1.reg 5#5 + 8#64 = addr (a.table+8) := by
    rw [v1,mem,r.db];exact (BitVec.ofNat_add ..).symm
  obtain ⟨win,al,perm⟩ := readAccess h v ent.firstFit (by have := ent.tableAligned;omega)
    (fun q hw => .inl (ent.readFirst q hw))
  have word : read64Mem s1.mem (addr (a.table+8)) = addr (first m a) := by
    apply BitVec.eq_of_toNat_eq
    unfold first
    rw [m1,mem,read64Mem_eq_u64At _ _ ent.firstFit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt ..),
      r.read.table ent (d:=8) (by have := ent.headerFit;omega)]
  have ins : cpuStep s1 op0082b283 = cpuPut (cpuAdvance s1 4) 5#5 (addr (first m a)) := by
    change cpuPut (cpuAdvance s1 4) 5#5 (read64Mem s1.mem (s1.reg 5#5 + 8#64)) = _
    rw [ea,word]
  have ev : mkEvent s1 op0082b283 = ⟨s1.pc,s1.reg 2#5,[⟨false,addr (a.table+8),8⟩],none⟩ := by
    rw [← ea];rfl
  obtain ⟨u2,s2,h2,p1,m2,v2,r2⟩ := putStep (pc:=34) h v h1 (at30 l)
    (retire_0082b283 (h1.act h v) (by rwa [ea]) (by rwa [ea]) (by rwa [ea]))
    5#5 _ _ (by decide) (by decide) (by decide) rfl rfl ins ev rfl
  obtain ⟨u3,s3,h3,p2,m3,v3,_⟩ := putStep (pc:=36) h v h2 (at34 l)
    (retire_9516 (h2.act h v)) 10#5 (s2.reg 10#5 + s2.reg 5#5) [] (by decide) (by decide)
    (by decide) rfl rfl rfl rfl rfl
  refine ⟨u3,s3,p0.join (p1.join p2),h3,m3.trans (m2.trans (m1.trans mem)),?_⟩
  rw [v3,v2,r2 _ (by decide) (by decide),r1 _ (by decide) (by decide),val]
  exact (BitVec.ofNat_add ..).symm

end Lantern.Proofs.RISCV64.DbFindRoot
