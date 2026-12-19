import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Equal

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.GetValidatorsSweepWithdrawals
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


variable {n : Reference.Memory} {d : Env}

theorem sameLog (pub : SamePublic e d) (a : Args) (last : EndAt) (path : Tape) :
    trace e a last path = trace d a last path := by
  have eq : blockLog e a = blockLog d a := by
    funext x
    cases x with
    | test p | step p | key p _ | amount p _ =>
      cases p <;> simp only [blockLog,scratchLog,limitLog,initLog,prepLog,boundLog,countLog,fullLog,validLog,openLog,ptLog,pkLog,paLog,pnLog,switchLog,wtLog,wkLog,waLog,wnLog,balanceLog,prefixtestLog,otherLog,dueLog,positiveLog,directLog,capLog,growLog,effectivetestLog,excessLog,reduceLog,checkLog,payLog,address0Log,address1Log,address2Log,bumpLog,cycleLog,wrapLog,incrementLog,doneLog,shortLog,invalidLog,badLog,overflowLog,ev,atPC,pub.1,pub.2.2.2.2.2.1]
    | _ => simp only [blockLog,scratchLog,limitLog,initLog,prepLog,boundLog,countLog,fullLog,validLog,openLog,ptLog,pkLog,paLog,pnLog,switchLog,wtLog,wkLog,waLog,wnLog,balanceLog,prefixtestLog,otherLog,dueLog,positiveLog,directLog,capLog,growLog,effectivetestLog,excessLog,reduceLog,checkLog,payLog,address0Log,address1Log,address2Log,bumpLog,cycleLog,wrapLog,incrementLog,doneLog,shortLog,invalidLog,badLog,overflowLog,ev,atPC,pub.1,pub.2.2.2.2.2.1]
  simp only [trace,eventsLog,eq,ev,atPC,pub.1,pub.2.2.2.2.2.1]

attribute [local irreducible] trace


theorem emptyCalls (ha : admitted e m a) (he : Entry m a) {last : EndAt} {path : Tape}
    (sched : Schedule m a last path) : calls e (trace e a last path) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun c hc => List.not_mem_nil ((safe ha he sched).names c hc)
theorem agreement {xs ys : List Event} {f g : State}
    (ha : admitted e m a) (hb : admitted d n a) (he : Entry m a) (he' : Entry n a)
    (pub : SamePublic e d)
    (agree : ∀ p, Readable a p → m p = n p)
    (wa : Walk e e.state f xs) (wb : Walk d d.state g ys) :
    xs.map Event.pc = ys.map Event.pc ∧ dataBytes e false xs = dataBytes d false ys ∧
    dataBytes e true xs = dataBytes d true ys ∧ calls e xs = calls d ys := by
  obtain ⟨last,path,sched⟩ := scheduleExists m a
  have other := sched.transfer (matching he agree)
  obtain ⟨_,w,_⟩ := run ha he sched
  obtain ⟨_,w',_⟩ := run hb he' other
  have eq := (DWalk.unique wa w).2
  have eq' := (DWalk.unique wb w').2
  rw [eq,eq']
  have logs := sameLog pub a last path
  refine ⟨congrArg _ logs,?_,?_,(emptyCalls ha he sched).trans (emptyCalls hb he' other).symm⟩
  all_goals
    rw [logs]
    obtain ⟨base,text,_,size,_,sp,_⟩ := pub
    simp only [dataBytes,stack,image,sp,size,base,text]

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨xs,run,rfl⟩ := ex
  obtain ⟨ys,run',rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement ha hb he he' pub (fun p hp => bytes p hp (fun z => z))
    run run'
  exact ⟨rd,wr,cls,rfl,by simpa only [Contract.project,List.length_map] using congrArg List.length pc⟩

def controlExecution (e : Contract.Env) (f : Arm64.State) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ pcs = tr.map Event.pc

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys he he' ha hb pub bytes ex ey
  obtain ⟨_,run,rfl⟩ := ex
  obtain ⟨_,run',rfl⟩ := ey
  exact (agreement ha hb he he' pub (fun p hp => bytes p hp (fun z => z)) run run').1




end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
