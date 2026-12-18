import LanternProofs.ARM64.ConsolidationUpdate.Equal
import LanternProofs.ARM64.ConsolidationUpdate.Same

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


variable {n : Reference.Memory} {d : Env} {l : Site} {u v : State} {tr ys : List Event}

theorem sameTail (he : Entry .consolidation m a) (pub : SamePublic e d)
    (agree : ∀ p, readable a p → m p = n p) :
    before e a = before d a ∧ tailLog e m a = tailLog d n a := by
  obtain ⟨base,_,_,_,_,sp,_⟩ := pub
  have eq := sameConsolidation he agree
  have st : code m a = code n a := eq.limits.base.status_eq
  have inp : x m a = x n a := eq.inputEq
  have lo : low e = low d := by unfold low;rw [sp]
  constructor
  · simp only [before,prep,front,startEvent,ev,slots,atPC,target,base,lo,sp]
  · simp only [tailLog,gateLog,st,updateLog,inp,calcLog,returnLog,back,endEvent,okLog,badLog,
      queueLog,readLog,ev,slots,atPC,base,sp,tmp,lo]

theorem sameCalls (ha : admitted e m a) (hb : admitted d n a) :
    calls e (before e a) = calls d (before d a) ∧ calls e (tailLog e m a) = [] := by
  constructor
  · simp [calls,before,prep,front,startEvent,ev,ha.1.name,hb.1.name]
  · have mathEq : calls e (calcLog e (x m a)) = [] := by
      unfold calcLog;split_ifs <;> simp [calls,ev]
    have update : calls e (updateLog e m a) = [] := by
      rw [updateLog,callsApp,callsApp,mathEq]
      split <;> simp [queueLog,readLog,okLog,badLog,calls,ev]
    unfold tailLog gateLog
    split_ifs <;> simp only [callsApp,update] <;>
      simp [calls,returnLog,back,ev,endEvent,badLog]

theorem agreement {xs ys : List Event} {f g : State}
    (ha : admitted e m a) (hb : admitted d n a) (he : Entry .consolidation m a) (he' : Entry .consolidation n a)
    (hl : Layout e a l) (hl' : Layout d a l) (pub : SamePublic e d)
    (agree : ∀ p, readable a p → m p = n p)
    (wa : Walk e e.state f xs) (wb : Walk d d.state g ys) :
    xs.map Event.pc = ys.map Event.pc ∧ dataBytes e false xs = dataBytes d false ys ∧
    dataBytes e true xs = dataBytes d true ys ∧ calls e xs = calls d ys := by
  obtain ⟨s,t,tr,_,h,w,z⟩ := run ha he hl
  obtain ⟨u,v,ts,_,h',w',z'⟩ := run hb he' hl'
  have ⟨_,eq₁⟩ := DWalk.unique wa z.walk
  have ⟨_,eq₂⟩ := DWalk.unique wb z'.walk
  have ⟨pc,rd,wr,cs⟩ := childSame ha hb he hl pub agree h h' w w'
  have ⟨pre,tail⟩ := sameTail he pub agree
  have ⟨cl,ct⟩ := sameCalls ha hb
  have ct' := (sameCalls hb ha).2
  have mask (b : Bool) (log : List Event) : dataBytes e b log = dataBytes d b log := by
    obtain ⟨base,text,_,size,_,sp,_⟩ := pub
    simp only [dataBytes,stack,image,sp,size,base,text]
  rw [eq₁,eq₂,trace,trace]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [List.map_append,pc,pre,tail]
  · simp only [ForkDataRoot.bytesAppend,rd,pre,tail,mask false (before d a),mask false (tailLog d n a)]
  · simp only [ForkDataRoot.bytesAppend,wr,pre,tail,mask true (before d a),mask true (tailLog d n a)]
  · simp only [callsApp,cs,cl,ct,ct']

theorem publicTrace : (spec .consolidation).PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨xs,run,rfl⟩ := ex
  obtain ⟨ys,run',rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement ha.1 hb.1 he he' h h' pub.1 (fun p hp => bytes p hp (fun z => z))
    run run'
  exact ⟨rd,wr,cls,rfl,by simpa only [Contract.project,List.length_map] using congrArg List.length pc⟩

def controlExecution (e : Contract.Env) (f : Arm64.State) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ pcs = tr.map Event.pc

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      (spec .consolidation).entry m a → (spec .consolidation).entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, (spec .consolidation).readable m a p → ¬(spec .consolidation).secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨_,run,rfl⟩ := ex
  obtain ⟨_,run',rfl⟩ := ey
  exact (agreement ha.1 hb.1 he he' h h' pub.1 (fun p hp => bytes p hp (fun z => z)) run run').1


end Lantern.Proofs.ARM64.ConsolidationUpdate
