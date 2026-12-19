import LanternProofs.ARM64.AddValidatorToRegistry.Equal
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ARM64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.ARM64.AddValidatorToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

variable {n : Reference.Memory} {d : Env}

theorem sameRoute (pub : SamePublic e d) (_he : Entry m a)
    (_agree : ∀ q, Readable a q → m q = n q) :
    routeLimitLog e m a = routeLimitLog d n a := by
  have last : endLog e m a = endLog d n a := by
    simp only [endLog,enter,lantern_get_validator_from_deposit.footprint,lantern_get_validator_from_deposit.copyLog,lantern_get_validator_from_deposit.tailLog,lantern_get_validator_from_deposit.readLog,lantern_get_validator_from_deposit.tagLog,lantern_get_validator_from_deposit.writeLog,lantern_get_validator_from_deposit.quiet,pcAt,atPC,pub.1,pub.2.2.2.2.2.1]
  simp only [routeLimitLog,routeValidatorsLog,routeBalancesLog,routeChooseLog,routePreviousLog,routeCurrentLog,routeScoresLog,routePrevWriteLog,routeCurrWriteLog,routeScoreWriteLog,routeBalanceWriteLog,routeRecordLog,routeSmallLog,
    pathLimitLog,pathValidatorsLog,pathBalancesLog,pathChooseLog,pathPreviousLog,pathCurrentLog,pathScoresLog,pathPrevWriteLog,pathCurrWriteLog,pathScoreWriteLog,pathBalanceWriteLog,pathRecordLog,pathSmallLog,
    last,ev,atPC,pub.1,pub.2.2.2.2.2.1]

attribute [local irreducible] routeLimitLog


theorem emptyCalls (ha : admitted e m a) (he : Entry m a) :
    calls e (routeLimitLog e m a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun c hc => List.not_mem_nil ((boundLimit ha he).1.names c hc)

theorem agreement {xs ys : List Event} {f g : State}
    (ha : admitted e m a) (hb : admitted d n a) (he : Entry m a) (he' : Entry n a)
    (pub : SamePublic e d)
    (agree : ∀ p, Readable a p → m p = n p)
    (wa : Walk e e.state f xs) (wb : Walk d d.state g ys) :
    xs.map Event.pc = ys.map Event.pc ∧ dataBytes e false xs = dataBytes d false ys ∧
    dataBytes e true xs = dataBytes d true ys ∧ calls e xs = calls d ys := by
  obtain ⟨_,w,_⟩ := execution ha he
  obtain ⟨_,w',_⟩ := execution hb he'
  have eq := (DWalk.unique wa w).2
  have eq' := (DWalk.unique wb w').2
  rw [eq,eq']
  have logs := sameRoute pub he agree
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




end Lantern.Proofs.ARM64.AddValidatorToRegistry
