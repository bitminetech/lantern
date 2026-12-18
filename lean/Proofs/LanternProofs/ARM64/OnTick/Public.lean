import LanternProofs.OnTickCalc
import LanternProofs.OnTick
import LanternProofs.ARM64.OnTick.Equal

namespace Lantern.Proofs.ARM64.OnTick

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.OnTick Lantern.Proofs.OnTick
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


open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {n : Reference.Memory} {d : Env}

theorem sameLog (he : Entry m a) (pub : SamePublic e d)
    (agree : ∀ p, readable a p → m p = n p) :
    trace e m a = trace d n a := by
  have hJ (w : Words) : reset (timed w) 13 ≤ reset (timed w) 3 ↔ w 13 ≤ w 3 := by rfl
  have hF (w : Words) :
      raised (reset (timed w)) 3 18 ≤ raised (reset (timed w)) 3 8 ↔ w 18 ≤ w 8 := by
    unfold raised
    split <;> rfl
  simp only [trace,returnAt,routeLog,pullJLog,pullFLog,hJ,hF,crossed,prev,curr,
    sameInitial (i:=1) he agree (by decide),
    sameInitial (i:=2) he agree (by decide),
    sameInitial (i:=3) he agree (by decide),
    sameInitial (i:=8) he agree (by decide),
    sameInitial (i:=13) he agree (by decide),
    sameInitial (i:=18) he agree (by decide),
    sameInitial (i:=52) he agree (by decide),
    sameInitial (i:=53) he agree (by decide),
    startLog,beforeLog,badLog,goodLog,divideLog,clearLog,justLog,justcopyLog,finalLog,finalcopyLog,
    ev,atPC,pub.1,pub.2.2.2.2.2.1]

attribute [local irreducible] trace


theorem emptyCalls (ha : admitted e m a) (he : Entry m a) : calls e (trace e m a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun c hc => List.not_mem_nil ((safe ha he).names c hc)
theorem agreement {xs ys : List Event} {f g : State}
    (ha : admitted e m a) (hb : admitted d n a) (he : Entry m a) (he' : Entry n a)
    (pub : SamePublic e d)
    (agree : ∀ p, readable a p → m p = n p)
    (wa : Walk e e.state f xs) (wb : Walk d d.state g ys) :
    xs.map Event.pc = ys.map Event.pc ∧ dataBytes e false xs = dataBytes d false ys ∧
    dataBytes e true xs = dataBytes d true ys ∧ calls e xs = calls d ys := by
  obtain ⟨_,w,_⟩ := run ha he
  obtain ⟨_,w',_⟩ := run hb he'
  have eq := (DWalk.unique wa w).2
  have eq' := (DWalk.unique wb w').2
  rw [eq,eq']
  have logs := sameLog he pub agree
  refine ⟨congrArg _ logs,?_,?_,(emptyCalls ha he).trans (emptyCalls hb he').symm⟩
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

end Lantern.Proofs.ARM64.OnTick
