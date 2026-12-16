import LanternProofs.RISCV64.ValidatorReward.Feed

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

theorem resume (h : Layout e a l) (v : Valid e m a) (pre : Pre e a l u s)
    {xs : List Event} (walk : SailDWalk e.canRead 0 u s w t xs)
    (board : ScalarBoard w) (pc : t.pc = s.reg 1#5)
    (regs : ∀ r ∈ lp64dPreservedRegs, t.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r))
    (unch : ∀ p, ¬Within (tmp e a) 8 p → (stack e p → p.toNat < (frame e a).toNat → False) → t.mem p = s.mem p)
    (st : (t.reg 10#5).toNat = GetBaseReward.code m a)
    (ok : good m a → HoldsU64 t.mem (tmp e a) (response m a)) :
    Resume e m a t ∧ Ready e a l w t 22 := by
  have dim := dims a
  have out : Outside e t := by
    intro p np
    exact (unch p (fun hp => np (cellIn v 24 (by omega) p hp)) (fun sc _ => np sc)).trans (pre.outside p np)
  have keep := restore (s := s) (t := t) v (fun p nw lt => unch p nw (fun _ lo => by omega))
  refine ⟨⟨out,(keep 16 (by simp)).trans pre.out,(keep 0 (by simp)).trans pre.arg0,
    (keep 8 (by simp)).trans pre.arg1,(keep (save a) (by simp)).trans pre.caller,st,ok⟩,
    board,agreed walk,pc.trans pre.ra,?_,?_ ,textOf h v out⟩
  · exact (regs 2 (by decide)).trans pre.stack
  · exact fun r hr ne => (regs r hr).trans (pre.saved r hr ne)

set_option linter.constructorNameAsVariable false in
theorem direct (sub : ∀ p, stack e p → stack viewer p) (h : Layout e a l) (v : Valid e m a)
    (ent : Entry m a) (pre : Pre e a l u s) (hk : l.k = true) :
    ∃ w t xs, Invoked e viewer m a l w t xs := by
  have dim := dims a
  have inp := inputEq v ent pre
  have same := shifted (n := s.mem) h v ent fun p hp =>
    ((pre.outside p (fun st => (v.stackApart p st).2.1 (.inl hp))).trans (v.memory p)).symm
  have incl : ∀ p, stack (child e l u s) p → stack e p := fun p hp => (substack v pre.stack l u p hp).1
  obtain ⟨w,t,xs,walk,board,pcs,ok,ret,rd,wr,calls,_⟩ :=
    _root_.Lantern.RISCV64.lantern_get_total_active_balance.evalIn (child e l u s) viewer (fun p st => sub p (incl p st)) s.mem (args e a) (inp.enter ent.balance (slot h v ent))
      (enter hk h v ent pre) l.epoch l.slot (link h v pre)

  have res := ok.result
  with_reducible
    simp only [GetTotalActiveBalance.spec,_root_.Lantern.RISCV64.lantern_get_total_active_balance.projectFor,args] at res
  have one := inp.returned (tmp := tmp e a) (code := (t.reg 10).toNat) (f := t.mem) res
  obtain ⟨post,ready⟩ := resume h v pre walk board ret.1 ret.2
    (fun p nw lo => ok.unchanged p nw (fun z => z) (fun hp =>
      lo (incl p hp) (substack v pre.stack l u p hp).2)) one.1
    (fun hg => by rw [response,← h.fork,hk,ite_eq_left rfl,total];exact one.2 (one.1.trans hg))
  refine ⟨w,t,xs,fun ⦃_ _ _⦄ tail => pre.lift walk tail,post,ready,?_,?_,?_,?_,?_,?_⟩
  · rw [helperPC,hk,ite_eq_left rfl]
    exact pcs.trans (_root_.Lantern.RISCV64.lantern_get_total_active_balance.pcs_congr same _ _ _).symm
  · unfold BaseReward.stepBound _root_.Lantern.RISCV64.lantern_get_total_active_balance.stepBound
    rw [inp.count]
    exact Nat.le_trans ok.steps (Nat.le_add_left _ _)
  · exact liftDepth pre (j := 128) (by omega) (mem_stackUse_le_of_foldl ok.stack)
  · rw [feed,hk,ite_eq_left rfl];unfold readsAt
    rw [activeReadsEq same];exact rd
  · rw [wr]
    split
    · rfl
    · change span8 viewer (addr (tmp e a)) = []
      rw [addrNat]
      exact masked sub v 24 (by omega)
  · rw [helperNames,hk,ite_eq_left rfl];exact calls

end Lantern.Proofs.RISCV64.ValidatorReward
