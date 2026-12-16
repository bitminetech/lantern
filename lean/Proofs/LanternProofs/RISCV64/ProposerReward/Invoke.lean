import LanternProofs.RISCV64.ProposerReward.Resume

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

open GetBaseReward (locationEq total)

def model (e : Env) (a : Args) (l : Site) :=
  child e l e.sail (cpuPut e.cpu 2#5 (frame e a))

theorem modelSP (e : Env) (a : Args) (l : Site) :
    ValidatorReward.sp (model e a l) = frame e a :=
  cpuPut_reg_eq e.cpu (by decide) _

def feed (e : Env) (a : Args) (l : Site) :=
  ValidatorReward.args (model e a l) (args e a)

theorem sameFeed (pre : Pre e a l u s) :
    ValidatorReward.args (child e l u s) (args e a) = feed e a l := by
  have spEq : ValidatorReward.sp (child e l u s) = frame e a := pre.stack
  simp only [feed,ValidatorReward.args,ValidatorReward.tmp,ValidatorReward.frame,modelSP,spEq]

theorem feedEntry (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    GetTotalActiveBalance.entry m (feed e a l) := by
  obtain ⟨u,s,p⟩ := beginCall h v
  have en := (inputEq v ent p).enter ent (slot h v ent)
  have space := ValidatorReward.slot (h.chain u s p.stack p.outside) (enter h v ent p) en
  rw [← sameFeed p]
  exact (BalanceCall.inputs (m₂:=m) ent.base.balance (fun _ _ => rfl)).enter ent.base.balance
    ⟨space.align,space.fits,space.state,space.scratch⟩

def inner (e : Env) (l : Site) (m : Memory) (a : Args) :=
  ValidatorReward.control (model e a l) m (args e a) l.base

def reads (e : Env) (m : Memory) (a : Args) (l : Site) :=
  readsAt e m (feed e a l) ++ if good m a then _root_.Lantern.Proofs.RISCV64.ValidatorReward.extra e m a else []

structure Invoked (e : Env) (m : Memory) (a : Args) (l : Site)
    (w : SailMachine) (t : CPU) (xs : List Event) : Prop where
  lift : ∀ ⦃z f ys⦄, Walk e.canRead w t z f ys →
    Walk e.canRead e.sail e.cpu z f (firstTrace e a l ++ (xs ++ ys))
  post : Resume e m a t
  ready : Ready e a l w t 16
  pcs : xs.map Event.pc = inner e l m a
  len : xs.length ≤ ValidatorReward.stepBound m a
  depth : bounded e a xs
  reads : dataBytes e false xs = reads e m a l
  writes : dataBytes e true xs = []
  calls : Contract.calls e xs = ValidatorReward.names l.base m a

theorem invoke (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (pre : Pre e a l u s) : ∃ w t xs, Invoked e m a l w t xs := by
  have inp := inputEq v ent pre
  have incl : ∀ p, stack (child e l u s) p → stack e p := fun p hp => (substack v pre.stack l u p hp).1
  have en := inp.enter ent (slot h v ent)
  have lay := h.chain u s pre.stack pre.outside
  obtain ⟨w,t,xs,walk,ret,board,res,pcs,rd,wr,cls,stackUse,len⟩ :=
    ValidatorReward.evalIn incl lay (enter h v ent pre) en
  have one := returned ent inp (slot h v ent) res.result
  obtain ⟨post,ready⟩ := resume h v pre walk board ret.1 ret.2
    (fun p nw lo => res.outside p nw (fun hp => lo (incl p hp) (substack v pre.stack l u p hp).2)) one.1
    (fun hg => one.2 (one.1.trans hg))
  have ack : ∀ p, readable m a p → m p = s.mem p := fun p hp =>
    ((pre.outside p (fun st => (v.stackApart p st).2.1 hp)).trans (v.memory p)).symm
  have both := BalanceCall.inputs (m₂:=s.mem) (feedEntry h v ent) (fun p hp => ack p (.inl hp))
  have st : ValidatorReward.good s.mem (args e a) = ValidatorReward.good m a :=
    congrArg (· = Status.OK) (inp.statusEq (tmp e a)).symm
  have loc : GetBaseReward.location s.mem (args e a) = GetBaseReward.location m a := (locationEq ent.base ack).symm
  have tot : total s.mem (args e a) = total m a := by
    unfold total GetTotalActiveBalance.expectedTotalActiveBalance
    rw [show (args e a).toArgs = BalanceCall.redirect a.toArgs (tmp e a) from rfl,
      BalanceCall.redirected_sum,inp.active.total]
  have spEq : ValidatorReward.sp (child e l u s) = frame e a := pre.stack
  have base : (child e l u s).base = (model e a l).base := rfl
  refine ⟨w,t,xs,fun ⦃_ _ _⦄ tail => pre.lift walk tail,post,ready,?_,?_,?_,?_,?_,?_⟩
  · rw [pcs,inner,ValidatorReward.control,ValidatorReward.control,ValidatorReward.helperPC,
      ValidatorReward.helperPC,ite_eq_left h.fork,ite_eq_left h.fork,sameFeed pre]
    unfold BaseReward.activePCs
    rw [← _root_.Lantern.RISCV64.lantern_get_total_active_balance.pcs_congr both]
    have stat : ValidatorReward.good s.mem (args e a) = ValidatorReward.good m (args e a) := by
      rw [st];exact congrArg (· = Status.OK) ((same (n:=m) ent (fun _ _ => rfl)).statusEq _)
    have totalEq : total s.mem (args e a) = total m (args e a) := by
      rw [tot];unfold total GetTotalActiveBalance.expectedTotalActiveBalance
      rw [show (args e a).toArgs = BalanceCall.redirect a.toArgs (tmp e a) from rfl,BalanceCall.redirected_sum]
    have locEq : GetBaseReward.location s.mem (args e a) = GetBaseReward.location m (args e a) := loc
    simp only [ValidatorReward.firstTrace,ValidatorReward.tailPCs,stat,ValidatorReward.rootTrace,
      ValidatorReward.lookupTrace,ValidatorReward.mathTrace,ValidatorReward.storeEv,ValidatorReward.epiEv,
      ValidatorReward.cell,ValidatorReward.frame,spEq,base,modelSP,locEq,totalEq,List.map_append,List.map_cons,List.map_nil,feed] <;> rfl
  · unfold ValidatorReward.stepBound BaseReward.stepBound _root_.Lantern.RISCV64.lantern_get_total_active_balance.stepBound
    rw [inp.active.count]
    exact len
  · have bd : ValidatorReward.depth (args e a) = 192 := by
      rw [ValidatorReward.depth,← lay.fork,ite_eq_left h.fork]
    rw [bd] at stackUse
    exact liftDepth pre (j:=192) (by unfold own depth;decide) (mem_stackUse_le_of_foldl stackUse)
  · rw [rd,ValidatorReward.accesses,ValidatorReward.feed,ite_eq_left h.fork,sameFeed pre,reads]
    unfold readsAt
    rw [← activeReadsEq both]
    have goodEq : good m a = ValidatorReward.good m a := rfl
    simp only [goodEq,st,_root_.Lantern.Proofs.RISCV64.ValidatorReward.extra,loc]
    rfl
  · rw [wr,ValidatorReward.stores]
    split
    · change span8 e (addr (tmp e a)) = []
      rw [addrNat];exact masked (fun _ st => st) v 8 (by unfold own;decide)
    · rfl
  · change Contract.calls (child e l u s) xs = _
    rw [cls]
    simp only [ValidatorReward.names,_root_.Lantern.Proofs.RISCV64.ValidatorReward.helperNames,ite_eq_left h.fork,st]

end Lantern.Proofs.RISCV64.ProposerReward
