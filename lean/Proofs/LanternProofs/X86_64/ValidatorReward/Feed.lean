import LanternProofs.X86_64.ValidatorReward.Resume

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem feedEntry (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    GetTotalActiveBalance.entry m (feed e a l) := by
  have en := relocated h v ent
  unfold feed
  split
  · exact en
  next late =>
    obtain ⟨s,pre⟩ := beginCall (viewer:=e) h v (fun _ st => st)
    obtain ⟨ce,ca,lk⟩ := enterInc h v ent pre (by simpa using late)
    rw [← matchInc pre]
    exact (BalanceCall.inputs (m₂:=m) en (fun _ _ => rfl)).enter en (BaseReward.tmpSlot lk ca ce)

theorem feedInputs (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (same : ∀ p, GetTotalActiveBalance.readable m a.toArgs p → m p = n p) :
    BalanceCall.Inputs m n (feed e a l) := by
  apply BalanceCall.inputs (feedEntry h v ent)
  intro p hp
  unfold feed at hp
  split at hp <;> exact same p hp

theorem feedReadable (e : Contract.Env) (l : Site) (m : Memory) (a : Args) (p : Val)
    (hp : GetTotalActiveBalance.readable m (feed e a l) p) : readable m a p := by
  left
  unfold feed at hp;split at hp <;> exact hp

theorem noVisible (h : Layout e a l) (v : Valid e m a) (incl : ∀ p, stack e p → stack viewer p) :
    visible viewer (addr (tmp e l)) = [] := by
  have dim := dims l
  simp only [tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact masked h v incl (own l-24) (by omega)

theorem incControl {c d : Contract.Env} (base : c.base = d.base)
    {b : GetTotalActiveBalance.Args}
    (ar : BaseReward.args c b = BaseReward.args d b)
    (inp : BalanceCall.Inputs m n b)
    (same : BalanceCall.Inputs m n (BaseReward.args d b)) (site : BaseReward.Site) :
    BaseReward.control c m b site = BaseReward.control d n b site := by
  have pc : BaseReward.calleePCs c site m b = BaseReward.calleePCs d site n b := by
    unfold BaseReward.calleePCs
    rw [ar,lantern_get_total_active_balance.pcs_congr same]
  have good : BaseReward.good m b = BaseReward.good n b := by unfold BaseReward.good;rw [inp.status_eq]
  simp only [BaseReward.control,pc,BaseReward.firstTrace,BaseReward.disp,base,
    BaseReward.tailPCs,BaseReward.branchTrace,BaseReward.rootTrace,BaseReward.rootDisp,
    BaseReward.calcTrace,BaseReward.storeTrace,BaseReward.lastTrace,good,
    BaseReward.total,GetTotalActiveBalance.expectedTotalActiveBalance,inp.total]

theorem redirectedGood (e : Contract.Env) (l : Site) (m : Memory) (a : Args) :
    BaseReward.good m (args e l a) = BaseReward.good m a.toArgs := by
  unfold BaseReward.good BalanceCall.status args
  rw [BalanceCall.redirected_sum];rfl

end Lantern.Proofs.X86_64.ValidatorReward
