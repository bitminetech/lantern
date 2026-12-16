import LanternProofs.X86_64.ProposerReward.Equal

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

open ValidatorReward (lookupReads tailReads rootCalls helperCalls extra)
open GetBaseReward (locationEq location_read location_fit offset_read)
theorem agreement {xs ys : Trace} (h : Layout e a l) (h' : Layout d a l)
    (v : Valid e m a) (v' : Valid d n a)
    (he : Entry m a) (he' : Entry n a) (pub : SamePublic e d)
    (agree : ∀ p, readable m a p → m p = n p)
    (run : Run e.fetch e.cpu xs f) (cl : closes 0 xs = true)
    (run' : Run d.fetch d.cpu ys g) (cl' : closes 0 ys = true) :
    xs.map Prod.fst = ys.map Prod.fst ∧
    dataBytes e false (obs e.cpu xs) = dataBytes d false (obs d.cpu ys) ∧
    dataBytes e true (obs e.cpu xs) = dataBytes d true (obs d.cpu ys) ∧
    calls e (obs e.cpu xs) = calls d (obs d.cpu ys) := by
  obtain ⟨_,_,x,_,_⟩ := evaluate h v he
  obtain ⟨_,_,y,_,_⟩ := evaluate h' v' he'
  obtain ⟨rfl,rfl⟩ := closes_unique run cl x.part.run x.closed
  obtain ⟨rfl,rfl⟩ := closes_unique run' cl' y.part.run y.closed
  have inp := same he agree
  have both := BalanceCall.inputs (m₂:=n) (feedEntry h v he) (fun p hp => agree p (.inl hp))
  have status : good m a = good n a := by unfold good; rw [inp.active.status_eq]
  have status' : ValidatorReward.good m a = ValidatorReward.good n a := status
  obtain ⟨base,text,_,size,_,sp,_,_⟩ := pub
  have mask : visible e = visible d := by
    funext p
    simp only [visible,stack,stackLow,Contract.code,sp,size,base,text]
    rfl

  have fe : feed e a = feed d a := by simp only [feed,slot,rsp,sp]
  have rd : BaseReward.calleeReads e m (feed e a) = BaseReward.calleeReads d n (feed d a) := by
    rw [BaseReward.readsEq both,fe]
    simp only [BaseReward.calleeReads,stack,stackLow,Contract.code,sp,size,base,text]
    rfl
  have innerPC : inner e m a l = inner d n a l := by
    unfold inner
    dsimp only
    rw [lantern_get_total_active_balance.pcs_congr both,fe]
    have pc : ValidatorReward.tailPCs (child e l e.cpu) l.base m a =
        ValidatorReward.tailPCs (child d l d.cpu) l.base n a := by
      simp only [ValidatorReward.tailPCs,GetBaseReward.total,GetTotalActiveBalance.expectedTotalActiveBalance,
        inp.active.total,status']
      rfl
    rw [pc];rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [x.pcs,y.pcs,control,control,innerPC]
    simp only [tailTrace,firstTrace,branchTrace,calcTrace,word,storeTrace,lastTrace,disp,status,base]
  · rw [x.part.readsEq,y.part.readsEq,reads,reads,rd]
    simp only [tailReads,status',lookupReads,mask,locationEq he.base agree]
  · rw [x.part.writesEq,y.part.writesEq]
    simp only [stores,status,mask]
  · rw [x.part.callsEq,y.part.callsEq]
    simp only [names,rootCalls,helperCalls,ite_eq_left h.fork,status']

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨xs,run,cx,rfl⟩ := ex
  obtain ⟨ys,run',cy,rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z))
    run cx run' cy
  exact ⟨rd,wr,cls,rfl,by simpa only [project,List.length_map] using congrArg List.length pc⟩


def controlExecution (e : Contract.Env) (f : Cpu) (pcs : List Val) : Prop :=
  ∃ tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨_,run,cx,rfl⟩ := ex
  obtain ⟨_,run',cy,rfl⟩ := ey
  exact (agreement h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z)) run cx run' cy).1

end Lantern.Proofs.X86_64.ProposerReward
