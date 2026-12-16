import LanternProofs.RISCV64.ValidatorReward.Resume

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

theorem shifted (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (eq : ∀ p, GetTotalActiveBalance.readable m a.toArgs p → m p = n p) :
    Inputs m n (args e a) :=
  inputs (relocated h v ent) fun p hp => eq p hp

theorem sameFeed (late : l.k = false) (pre : Pre e a l u s) :
    feed e a l = BaseReward.args (incEnv e l u s) (args e a) := by
  have spEq : BaseReward.sp (incEnv e l u s) = frame e a := pre.stack
  simp only [feed,late,Bool.false_eq_true,↓reduceIte,BaseReward.args,BaseReward.tmp,BaseReward.frame,canonicalSP,spEq]

theorem feedEntry (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    GetTotalActiveBalance.entry m (feed e a l) := by
  cases hk : l.k
  · obtain ⟨u,s,pre⟩ := beginCall h v
    rw [sameFeed hk pre]
    have back : Inputs s.mem m (args e a) :=
      inputs (incEntry h hk v ent pre).balance fun p hp =>
        (pre.outside p (fun st => (v.stackApart p st).2.1 (.inl (((inputEq v ent pre).readable_iff _ p).mp hp)))).trans (v.memory p)
    exact back.enter (incEntry h hk v ent pre).balance
      (BaseReward.slot (incLayout h hk v pre) (incValid h hk v ent pre) (incEntry h hk v ent pre))
  · rw [feed,hk];exact relocated h v ent

theorem feedReadable {p : Addr} (rd : GetTotalActiveBalance.readable m (feed e a l) p) :
    GetTotalActiveBalance.readable m a.toArgs p := by
  unfold feed at rd;split at rd <;> exact rd

theorem feedInputs (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (eq : ∀ p, GetTotalActiveBalance.readable m a.toArgs p → m p = n p) :
    Inputs m n (feed e a l) :=
  inputs (feedEntry h v ent) fun p hp => eq p (feedReadable hp)

theorem incControl {c d : Contract.Env} (base : c.base = d.base) (spEq : BaseReward.sp c = BaseReward.sp d)
    {b : GetTotalActiveBalance.Args} (inp : Inputs m n b)
    (same : Inputs m n (BaseReward.args d b)) (site : BaseReward.Site) :
    BaseReward.control c m b site = BaseReward.control d n b site := by
  have ar : BaseReward.args c b = BaseReward.args d b := by
    simp only [BaseReward.args,BaseReward.tmp,BaseReward.frame,spEq]
  have pc : BaseReward.activePCs site m (BaseReward.args c b) =
      BaseReward.activePCs site n (BaseReward.args d b) := by
    unfold BaseReward.activePCs
    rw [ar,_root_.Lantern.RISCV64.lantern_get_total_active_balance.pcs_congr same]
  have ok : BaseReward.good m b = BaseReward.good n b := by unfold BaseReward.good;rw [inp.status_eq]
  rw [BaseReward.control,BaseReward.control,pc]
  simp only [BaseReward.firstTrace,base,BaseReward.tailPCs,BaseReward.rootTrace,BaseReward.mathTrace,
    BaseReward.storeEv,BaseReward.epiEv,BaseReward.cell,BaseReward.frame,spEq,ok,BaseReward.total,
    GetTotalActiveBalance.expectedTotalActiveBalance,inp.total]

theorem redirectedGood (e : Env) (m : Memory) (a : Args) :
    BaseReward.good m (args e a) = BaseReward.good m a.toArgs := by
  unfold BaseReward.good BalanceCall.status args
  rw [BalanceCall.redirected_sum];rfl

end Lantern.Proofs.RISCV64.ValidatorReward
