import LanternProofs.RISCV64.ValidatorReward.Inc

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
variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


theorem incLayout (h : Layout e a l) (late : l.k = false) (v : Valid e m a)
    (pre : Pre e a l u s) : BaseReward.Layout (incEnv e l u s) (args e a) l.toSite := by
  have dim := dims a
  have sub := incBelow v h late pre
  have im (p : Addr) (hp : image (incEnv e l u s) p) : Within l.inc.toNat 62 p :=
    ⟨hp.1,by have := hp.2;change p.toNat < l.inc.toNat + 60 at this;omega⟩
  refine ⟨h.preset,rfl,rfl,rfl,rfl,rfl,rfl,h.ram,rfl,h.incReach late,h.incRoot late,h.rootName,
    h.rootWin,h.rootAlign,?_,?_,h.writeRAM,h.name,h.win,h.aligned,?_,?_,h.epoch,h.slot,h.name1,
    h.name3,h.win1,h.al1,?_,?_,h.win3,h.al3,?_,?_,?_,h.state,h.scratch,h.sr,h.sw⟩
  · intro p hp
    obtain ⟨rd,st,_,wr,c,ep,sl⟩ := h.rootPerm p hp
    exact ⟨rd,fun sc => st (sub p sc).1,fun x => (h.incPerm late p (im p x)).2.2.2.2.2.2.2 hp,wr,c,ep,sl⟩
  · intro i hi
    exact (pre.outside _ (h.rootPerm _ (byteIn h.rootWin (by omega : i < 52))).2.1).trans (h.rootCode i hi)
  · intro i hi
    have lt : i < l.size := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2)
    exact (pre.outside _ (h.perm _ (byteIn h.win lt)).2.1).trans (h.active i hi)
  · intro p hp
    obtain ⟨rd,st,_,wr⟩ := h.perm p hp
    exact ⟨rd,fun sc => st (sub p sc).1,fun x => (h.incPerm late p (im p x)).2.2.2.2.1 hp,wr⟩
  · intro p hp
    obtain ⟨rd,st,sep,wr,_⟩ := h.perm1 p hp
    exact ⟨rd,fun sc => st (sub p sc).1,sep,wr,fun x => (h.incPerm late p (im p x)).2.2.2.2.2.1 hp⟩
  · intro i hi
    have lt : i < 24 := Nat.lt_of_lt_of_le hi (by decide)
    exact (pre.outside _ (h.perm1 _ (byteIn h.win1 lt)).2.1).trans (h.code1 i hi)
  · intro p hp
    obtain ⟨rd,st,c,ep,wr,_⟩ := h.perm3 p hp
    exact ⟨rd,fun sc => st (sub p sc).1,c,ep,wr,fun x => (h.incPerm late p (im p x)).2.2.2.2.2.2.1 hp⟩
  · intro i hi
    have lt : i < 12 := Nat.lt_of_lt_of_le hi (by unfold BaseReward.slotCode;cases l.toSite.preset <;> decide)
    exact (pre.outside _ (h.perm3 _ (byteIn h.win3 lt)).2.1).trans (h.code3 i hi)
  · intro p arg st
    rcases arg with state|scratch|out
    · exact h.separate p (.inl (.inl state)) (sub p st).1
    · exact h.separate p (.inl (.inr (.inl scratch))) (sub p st).1
    · exact incAbove h late v pre 24 (by omega) p out st

theorem incEntry (h : Layout e a l) (late : l.k = false) (v : Valid e m a) (ent : Entry m a)
    (pre : Pre e a l u s) : GetBaseRewardPerIncrement.Entry s.mem (args e a) := by
  refine ⟨?_,(inputEq v ent pre).enter ent.balance (slot h v ent)⟩
  change a.fork ≠ .phase0
  rw [h.fork] at late
  simpa [early] using late

end Lantern.Proofs.RISCV64.ValidatorReward
