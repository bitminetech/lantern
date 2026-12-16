import LanternProofs.RISCV64.ProposerReward.Enter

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
def good (m : Lantern.Reference.Memory) (a : Args) := Lantern.Reference.BalanceCall.status m a.toArgs = Status.OK
instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (good m a) := by unfold good; infer_instance

structure Ready (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) (off : Nat) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = e.base + BitVec.ofNat 64 off
  stack : s.reg 2#5 = frame e a
  saved : Saved e s
  code : Loaded e l s

structure Resume (e : Env) (m : Lantern.Reference.Memory) (a : Args) (t : CPU) : Prop where
  outside : Outside e t
  out : read64Mem t.mem (cell e a 0) = addr a.out
  caller : read64Mem t.mem (cell e a (save a)) = e.cpu.reg 1#5
  status : (t.reg 10#5).toNat = Lantern.Reference.BalanceCall.status m a.toArgs
  result : good m a → HoldsU64 t.mem (tmp e a) (GetBaseReward.reward m a)

theorem masked (incl : ∀ p, stack e p → stack viewer p) (v : Valid e m a) (j : Nat) (hj : j + 8 ≤ own a) : span8 viewer (cell e a j) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  simp [visible,incl _ (cellIn v j hj _ (byteIn (cellWin v j hj) (List.mem_range.mp hi)))]


def bounded (e : Env) (a : Args) (xs : List Event) := ∀ x ∈ xs, (sp e - x.sp).toNat ≤ depth a

theorem liftDepth (pre : Pre e a l u s) {xs : List Event} {j : Nat} (lt : j + own a ≤ depth a)
    (le : ∀ x ∈ xs, (s.reg 2#5 - x.sp).toNat ≤ j) : bounded e a xs := by
  intro x hx
  have dim := dims a
  have bound := le x hx
  rw [pre.stack] at bound
  have eq : sp e - x.sp = (frame e a - x.sp) + addr (own a) := by unfold frame; bv_omega
  rw [eq,BitVec.toNat_add,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : own a < 2^64)]
  omega

theorem restore (v : Valid e m a)
    (unch : ∀ p, ¬Within (tmp e a) 8 p → p.toNat ≥ (frame e a).toNat → t.mem p = s.mem p)
    (j : Nat) (hj : j = 0 ∨ j = save a) :
    read64Mem t.mem (cell e a j) = read64Mem s.mem (cell e a j) := by
  have dim := dims a
  unfold save at hj
  apply read64Mem_congr
  intro i hi
  have wh := byteIn (cellWin v j (by omega)) hi
  rw [cellNat v j (by omega)] at wh
  unfold Within at wh
  refine unch _ ?_ (by rw [frameNat v];omega)
  change ¬Within (cell e a 8).toNat 8 _
  rw [cellNat v 8 (by omega)]
  unfold Within;omega

theorem walkAgrees {xs : List Event} (walk : ValidatorReward.Walk e.canRead u s w t xs) :
    StateAgrees e.canRead w t := by
  induction walk with
  | last _ _ _ ag => exact ag
  | next _ _ _ _ _ _ ih => exact ih
  | call _ _ _ _ _ _ ih => exact ih

theorem resume (h : Layout e a l) (v : Valid e m a) (pre : Pre e a l u s)
    {xs : List Event} (walk : ValidatorReward.Walk e.canRead u s w t xs)
    (board : ScalarBoard w) (pc : t.pc = s.reg 1#5)
    (regs : ∀ r ∈ lp64dPreservedRegs, t.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r))
    (unch : ∀ p, ¬Within (tmp e a) 8 p → (stack e p → p.toNat < (frame e a).toNat → False) → t.mem p = s.mem p)
    (st : (t.reg 10#5).toNat = GetBaseReward.code m a)
    (ok : good m a → HoldsU64 t.mem (tmp e a) (GetBaseReward.reward m a)) :
    Resume e m a t ∧ Ready e a l w t 16 := by
  have dim := dims a
  have out : Outside e t := by
    intro p np
    exact (unch p (fun hp => np (cellIn v 8 (by omega) p hp)) (fun sc _ => np sc)).trans (pre.outside p np)
  have keep := restore (s := s) (t := t) v (fun p nw lt => unch p nw (fun _ lo => by omega))
  refine ⟨⟨out,(keep 0 (by simp)).trans pre.out,(keep (save a) (by simp)).trans pre.caller,st,ok⟩,
    board,walkAgrees (e:=e) walk,pc.trans pre.ra,?_,?_ ,textOf h v out⟩
  · exact (regs 2 (by decide)).trans pre.stack
  · exact fun r hr ne => (regs r hr).trans (pre.saved r hr ne)

end Lantern.Proofs.RISCV64.ProposerReward
