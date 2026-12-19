import LanternProofs.X86_64.AddValidatorToRegistry.Equal
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.X86_64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.X86_64.AddValidatorToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

variable {n : Reference.Memory} {d : Env}
variable {xs ys : Log} {f g : Cpu}

theorem sameRoute (pub : SamePublic e d) (_he : Entry m a)
    (_agree : ∀ q, Readable a q → m q = n q) :
    routeLimitLog e m a = routeLimitLog d n a := by
  have last : endLog e m a = endLog d n a := by
    simp only [endLog,enter,lantern_get_validator_from_deposit.trace,pub.1,pub.2.2.2.2.2.1] <;> rfl
  simp only [routeLimitLog,routeValidatorsLog,routeBalancesLog,routeChooseLog,routePreviousLog,routeCurrentLog,routeScoresLog,routePrevWriteLog,routeCurrWriteLog,routeScoreWriteLog,routeBalanceWriteLog,routeRecordLog,routeSmallLog,
    pathLimitLog,pathValidatorsLog,pathBalancesLog,pathChooseLog,pathPreviousLog,pathCurrentLog,pathScoresLog,pathPrevWriteLog,pathCurrWriteLog,pathScoreWriteLog,pathBalanceWriteLog,pathRecordLog,pathSmallLog,
    last,retLog,entry,origin,pub.1,pub.2.2.2.2.2.1]

theorem sameData (pub : SamePublic e d) (_he : Entry m a)
    (_agree : ∀ q, Readable a q → m q = n q) :
    routeLimitData e m a = routeLimitData d n a := by
  have last : endAccess e m a = endAccess d n a := by
    simp only [endAccess,enter,lantern_get_validator_from_deposit.accesses,pub.1,pub.2.2.2.2.2.1] <;> rfl
  simp only [routeLimitData,routeValidatorsData,routeBalancesData,routeChooseData,routePreviousData,routeCurrentData,routeScoresData,routePrevWriteData,routeCurrWriteData,routeScoreWriteData,routeBalanceWriteData,routeRecordData,routeSmallData,
    pathLimitData,pathValidatorsData,pathBalancesData,pathChooseData,pathPreviousData,pathCurrentData,pathScoresData,pathPrevWriteData,pathCurrWriteData,pathScoreWriteData,pathBalanceWriteData,pathRecordData,pathSmallData,
    last,retAcc,pub.1,pub.2.2.2.2.2.1]

attribute [local irreducible] routeLimitLog

theorem agreement
    (ha : admitted e m a) (hb : admitted d n a) (he : Entry m a) (he' : Entry n a)
    (pub : SamePublic e d) (agree : ∀ p, Readable a p → m p = n p)
    (run : Run e.fetch e.cpu xs f) (cl : closes 0 xs = true)
    (run' : Run d.fetch d.cpu ys g) (cl' : closes 0 ys = true) :
    xs.map Prod.fst = ys.map Prod.fst ∧
    dataBytes e false (obs e.cpu xs) = dataBytes d false (obs d.cpu ys) ∧
    dataBytes e true (obs e.cpu xs) = dataBytes d true (obs d.cpu ys) ∧
    calls e (obs e.cpu xs) = calls d (obs d.cpu ys) := by
  obtain ⟨_,w,c,_,_,ds,cs,_⟩ := execution ha he
  obtain ⟨_,w',c',_,_,dt,ct,_⟩ := execution hb he'
  have eq := (closes_unique run cl w c).1
  have eq' := (closes_unique run' cl' w' c').1
  rw [eq,eq']
  have data := ds.trans ((sameData pub he agree).trans dt.symm)
  refine ⟨congrArg _ (sameRoute pub he agree),?_,?_,cs.trans ct.symm⟩
  all_goals
    obtain ⟨base,text,_,size,_,sp,_,_⟩ := pub
    simp only [dataBytes,data,stack,stackLow,code,sp,size,base,text] <;> rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨xs,run,cx,rfl⟩ := ex
  obtain ⟨ys,run',cy,rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement ha hb he he' pub (fun p hp => bytes p hp (fun z => z))
    run cx run' cy
  exact ⟨rd,wr,cls,rfl,by simpa only [Contract.project,List.length_map] using congrArg List.length pc⟩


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
  obtain ⟨_,run,cx,rfl⟩ := ex
  obtain ⟨_,run',cy,rfl⟩ := ey
  exact (agreement ha hb he he' pub (fun p hp => bytes p hp (fun z => z)) run cx run' cy).1




end Lantern.Proofs.X86_64.AddValidatorToRegistry
