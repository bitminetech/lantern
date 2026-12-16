import LanternProofs.RISCV64.ValidatorReward.Direct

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

set_option linter.constructorNameAsVariable false in
theorem invoke (sub : ∀ p, stack e p → stack viewer p) (h : Layout e a l) (v : Valid e m a)
    (ent : Entry m a) (pre : Pre e a l u s) : ∃ w t xs, Invoked e viewer m a l w t xs := by
  by_cases old : l.k = true
  · exact direct sub h v ent pre old
  have late : l.k = false := by simpa using old
  have dim := dims a
  have inp := inputEq v ent pre
  have eq : ∀ p, GetTotalActiveBalance.readable m a.toArgs p → m p = s.mem p := fun p hp =>
    ((pre.outside p (fun st => (v.stackApart p st).2.1 (.inl hp))).trans (v.memory p)).symm
  have shift := shifted h v ent eq
  have same := feedInputs h v ent eq
  have below := incBelow v h late pre
  obtain ⟨w,t,xs,walk,ret,b,post,pc,rd,wr,cl,stack,len⟩ :=
    BaseReward.evalIn (fun p st => sub p (below p st).1) (incLayout h late v pre)
      (incValid h late v ent pre) (incEntry h late v ent pre)
  have one := incrementResult (pos := tmp e a) (f := t.mem) (st := (t.reg 10#5).toNat) inp post.result
  obtain ⟨done',ready⟩ := resume h v pre walk b ret.1 ret.2
    (fun p nw lo => post.outside p nw (fun hp => lo (below p hp).1 (below p hp).2)) one.1
    (fun hg => by rw [response,← h.fork,late,ite_eq_right (by decide : ¬false = true)];exact one.2 (one.1.trans hg))
  refine ⟨w,t,xs,fun ⦃_ _ _⦄ tail => pre.lift walk tail,done',ready,?_,?_,?_,?_,?_,?_⟩
  · rw [helperPC,ite_eq_right old,pc]
    symm
    have spEq : BaseReward.sp (canonicalInc e a l) = BaseReward.sp (incEnv e l u s) :=
      (canonicalSP e a l).trans pre.stack.symm
    rw [sameFeed late pre] at same
    exact incControl (c := canonicalInc e a l) (d := incEnv e l u s) rfl spEq shift same l.toSite
  · unfold BaseReward.stepBound _root_.Lantern.RISCV64.lantern_get_total_active_balance.stepBound at len ⊢
    rw [inp.count];exact len
  · exact liftDepth pre (j := 176) (by unfold own depth;rw [← h.fork,late];decide) (mem_stackUse_le_of_foldl stack)
  · rw [rd];unfold BaseReward.accesses readsAt
    rw [activeReadsEq same,sameFeed late pre]
  · rw [wr];unfold BaseReward.stores
    split
    · change span8 viewer (addr (tmp e a)) = []
      rw [addrNat];exact masked sub v 24 (by omega)
    · rfl
  · have sameOk : BaseReward.good m (args e a) = BaseReward.good s.mem (args e a) := by
      unfold BaseReward.good;rw [shift.status_eq]
    rw [helperNames,ite_eq_right old]
    simp only [BaseReward.names,← sameOk,redirectedGood] at cl ⊢
    exact cl

end Lantern.Proofs.RISCV64.ValidatorReward
