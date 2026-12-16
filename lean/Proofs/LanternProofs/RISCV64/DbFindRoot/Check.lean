import LanternProofs.RISCV64.DbFindRoot.Test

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

theorem readAccess (h : Layout e a l) (v : Valid e m a) {b : Nat} (fit : Fits b 8)
    (al : b % 8 = 0) (rd : ∀ q, Within b 8 q → Readable a q) :
    RAMWindow (addr b) 8 ∧ (addr b).toNat % 8 = 0 ∧ canReadSpan e.canRead (addr b) 8 = true := by
  have lt : (addr b).toNat = b := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
  have perm (j : Nat) (hj : j < 8) : e.canRead (addr b + addr j) 1 = true := by
    apply v.readPerm
    apply rd
    unfold Within
    rw [BitVec.toNat_add,lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
    omega
  exact ⟨ramWindow_of_canRead8 _ h.ram fit perm,by rw [lt,al],canReadSpan_of perm⟩

def testTrace (e : Env) (a : Args) : List Event :=
  [⟨e.base+16#64,frame e a,[⟨false,cell e a 8,8⟩],none⟩,
   ⟨e.base+18#64,frame e a,[⟨false,addr a.out,8⟩],none⟩,
   ⟨e.base+22#64,frame e a,[],none⟩,⟨e.base+24#64,frame e a,[],none⟩]

theorem checkIndex (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (r : Resume e m a t)
    (ready : Ready e a l u t 16) :
    ∃ w s, Segment e u t w s (testTrace e a) ∧ Ready e a l w s (branchPC m a) ∧
      s.mem = t.mem ∧ s.reg 10#5 = addr (found m a) := by
  have dim := dims a
  obtain ⟨u1,s1,h1,p0,m1,v1,_⟩ := putStep (pc:=18) h v ready (at16 l)
    (retire_62a2 (ready.act h v) (by rw [ready.stack];exact cellWin v 8 (by omega))
      (by rw [ready.stack];exact cellAligned v 8 (by omega) (by decide))
      (by rw [ready.stack];exact cellSpan v 8 (by omega)))
    5#5 (read64Mem t.mem (cell e a 8)) [⟨false,cell e a 8,8⟩] (by decide) (by decide)
    (by decide) rfl rfl (by unfold cell;rw [← ready.stack];rfl) (by unfold cell;rw [← ready.stack];rfl) rfl

  have ea : s1.reg 5#5 + 0#64 = addr a.out := by rw [v1,r.out,BitVec.add_zero]
  obtain ⟨win,al,perm⟩ := readAccess h v ent.outFits ent.outAligned (fun _ hw => .inr hw)
  have val : read64Mem s1.mem (addr a.out) = addr (found m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [m1,read64Mem_eq_u64At _ _ ent.outFits,r.result.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ent.foundLt]
  have ins : cpuStep s1 op0002b503 = cpuPut (cpuAdvance s1 4) 10#5 (addr (found m a)) := by
    change cpuPut (cpuAdvance s1 4) 10#5 (read64Mem s1.mem (s1.reg 5#5 + 0#64)) = _
    rw [ea,val]
  have ev : mkEvent s1 op0002b503 = ⟨s1.pc,s1.reg 2#5,[⟨false,addr a.out,8⟩],none⟩ := by
    rw [← ea];rfl
  obtain ⟨u2,s2,h2,p1,m2,v2,_⟩ := putStep (pc:=22) h v h1 (at18 l)
    (retire_0002b503 (h1.act h v) (by rwa [ea]) (by rwa [ea]) (by rwa [ea]))
    10#5 _ _ (by decide) (by decide) (by decide) rfl rfl ins ev rfl
  obtain ⟨u3,s3,h3,p2,m3,v3,r3⟩ := putStep (pc:=24) h v h2 (at22 l)
    (retire_52fd (h2.act h v)) 5#5 (addr missing) [] (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl
  obtain ⟨w,s,p3,h4,m4,v4⟩ := test h v ent h3 ((r3 _ (by decide) (by decide)).trans v2) v3
  exact ⟨w,s,p0.join (p1.join (p2.join p3)),h4,m4.trans (m3.trans (m2.trans m1)),v4⟩

end Lantern.Proofs.RISCV64.DbFindRoot
