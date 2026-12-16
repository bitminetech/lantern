import LanternProofs.X86_64.ProposerReward.Leave

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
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

open Lantern.Reference (Memory)

open GetBaseReward (locationEq location)
open ValidatorReward (tailReads helperCalls rootCalls)


def feed (e : Contract.Env) (a : Args) := BalanceCall.redirect a.toArgs (slot e 64)

theorem feedEq (h : Layout e a l) (pre : Pre e viewer a l s) :
    ValidatorReward.args (child e l s) l.base (args e a) = feed e a := by
  have eq : ValidatorReward.tmp (child e l s) l.base = slot e 64 := by
    unfold ValidatorReward.tmp ValidatorReward.own slot
    rw [h.fork]
    change (s.regs.get .rsp - 32#64).toNat = _
    rw [pre.sp,callAddr]
    congr 1
    unfold addr;bv_omega
  rw [ValidatorReward.args,eq]
  rfl

theorem feedEntry (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    GetTotalActiveBalance.entry m (feed e a) := by
  obtain ⟨s,p⟩ := beginCall (viewer:=e) h v fun _ st => st
  have cv := enter (c:=child e l s) h v ent p rfl rfl rfl trivial (transport h v p) rfl h.perm
  have ch := chain h v p
  have en := (inputEq v ent p).enter ent (tmpSlot h v ent)
  have space := ValidatorReward.tmpSlot ch cv en
  rw [← feedEq h p]
  exact (BalanceCall.inputs (m₂:=m) ent.base.balance (fun _ _ => rfl)).enter ent.base.balance ⟨space.align,space.fits,space.state,space.scratch⟩

def inner (e : Contract.Env) (m : Memory) (a : Args) (l : Site) :=
  let c := child e l e.cpu
  (ValidatorReward.firstTrace c l.base).map Prod.fst ++
    (lantern_get_total_active_balance.controlPCs l.callee l.epoch l.slot m (feed e a) ++
      ValidatorReward.tailPCs c l.base m a)

def reads (e : Contract.Env) (m : Memory) (a : Args) :=
  BaseReward.calleeReads e m (feed e a) ++ tailReads e m a

def names (m : Memory) (a : Args) (l : Site) :=
  [ValidatorReward.firstName l.base] ++ (helperCalls l.base m a ++ rootCalls l.base m a)

structure Invocation (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (s t : Cpu) (tr : Trace) : Prop where
  part : Chunk e e s t tr (reads e m a) [] (names m a l)
  closed : closes 0 tr = true
  pcs : tr.map Prod.fst = inner e m a l
  len : tr.length ≤ ValidatorReward.stepBound m a
  post : Resume e m a l t

set_option linter.constructorNameAsVariable false
theorem invoke (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (pre : Pre e e a l s) :
    ∃ t tr, Invocation e m a l s t tr := by
  let c := child e l s
  have inp := inputEq v ent pre
  have cv := enter (c:=c) h v ent pre rfl rfl rfl trivial (transport h v pre) rfl h.perm
  have ch := chain h v pre
  have en := inp.enter ent (tmpSlot h v ent)
  obtain ⟨t,tr,o,ret,live,stable,res⟩ :=
    ValidatorReward.evalIn ch cv en e (fun p hp => (subStack (c:=c) h v pre rfl p hp).1)
  have post := resume (c:=c) h v pre rfl live ret stable (returned ent inp (tmpSlot h v ent) res)
  have ack : ∀ p, readable m a p → m p = s.mem.read p := fun p hp =>
    ((pre.outside p (fun st => (v.stackApart p st).2.1 hp)).trans (v.memory p)).symm
  have both := BalanceCall.inputs (m₂:=s.mem.read) (feedEntry h v ent) (fun p hp => ack p (.inl hp))
  have st : ValidatorReward.good s.mem.read (args e a) = ValidatorReward.good m a :=
    congrArg (· = Status.OK) (inp.statusEq (tmp e)).symm
  have loc : location s.mem.read (args e a) = location m a := (locationEq ent.base ack).symm
  have tot : GetBaseReward.total s.mem.read (args e a) = GetBaseReward.total m a := by
    unfold GetBaseReward.total GetTotalActiveBalance.expectedTotalActiveBalance
    rw [show (args e a).toArgs = BalanceCall.redirect a.toArgs (tmp e) from rfl,
      BalanceCall.redirected_sum,inp.active.total]
  have pcs := o.pcs
  have rd := o.part.readsEq
  have wr := o.part.writesEq
  have cls := o.part.callsEq
  rw [show c.cpu = s from rfl] at pcs rd wr cls
  change calls e (obs s tr) = _ at cls
  refine ⟨t,tr,⟨run_mono (subFetch h s) o.part.run,?_,?_,?_,lift (c:=c) h pre rfl o.part.bound⟩,o.closed,?_,?_,post⟩
  · rw [rd,ValidatorReward.feed,ite_eq_left h.fork,feedEq h pre,← BaseReward.readsEq (e:=e) both]
    simp only [reads,tailReads,st,ValidatorReward.lookupReads,loc]
    rfl
  · rw [wr,ValidatorReward.stores]
    split
    · change visible e (addr (slot e 16)) = []
      simp only [slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      exact masked h v (fun _ x => x) 16 (by decide)
    · rfl
  · rw [cls,names,helperCalls,helperCalls,ite_eq_left h.fork,ite_eq_left h.fork,rootCalls,rootCalls]
    simp only [st]
  · rw [pcs,ValidatorReward.control,ValidatorReward.helperPC,ite_eq_left h.fork,feedEq h pre,
      ← lantern_get_total_active_balance.pcs_congr both]
    simp only [inner,ValidatorReward.tailPCs,st,tot]
    rfl
  · have len := o.len
    unfold ValidatorReward.stepBound BaseReward.stepBound lantern_get_total_active_balance.stepBound at len ⊢
    rw [inp.active.count]
    exact len

end Lantern.Proofs.X86_64.ProposerReward
