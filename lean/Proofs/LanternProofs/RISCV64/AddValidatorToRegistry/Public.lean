import LanternProofs.RISCV64.AddValidatorToRegistry.Equal
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.RISCV64.AddValidatorToRegistry.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.AddValidatorToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry hiding shift
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Profile}

variable {n : Reference.Memory} {d : Env}
variable {xs ys : List Event}

theorem sameRoute (pub : SamePublic e d) (he : Entry m a)
    (agree : ∀ q, Readable a q → m q = n q) :
    routeLimitLog e m a = routeLimitLog d n a := by

  have ht : GetValidatorFromDeposit.tag m a.deposit = GetValidatorFromDeposit.tag n a.deposit := by
    apply agree
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact Lantern.Proofs.AddBuilderToRegistry.atByte he.credFit (i:=0) (by decide)
  have ha : GetValidatorFromDeposit.amount m a.deposit = GetValidatorFromDeposit.amount n a.deposit :=
    GetMaxPayloadGasLimit.readLE_congr fun _ z => agree _ (.inr (.inr (.inr (Lantern.Proofs.AddBuilderToRegistry.atByte he.amountFit z))))
  have last : endLog e m a = endLog d n a := by
    simp only [endLog,enter,lantern_get_validator_from_deposit.footprint,lantern_get_validator_from_deposit.minLog,lantern_get_validator_from_deposit.applyLog,lantern_get_validator_from_deposit.copyLog,lantern_get_validator_from_deposit.tailLog,lantern_get_validator_from_deposit.readLog,lantern_get_validator_from_deposit.writeLog,lantern_get_validator_from_deposit.quiet,lantern_get_validator_from_deposit.pcAt,GetValidatorFromDeposit.units,GetValidatorFromDeposit.limit,ht,ha,pub.1,pub.2.2.2.2.2.2.1];rfl
  simp only [routeLimitLog,routeValidatorsLog,routeBalancesLog,routeChooseLog,routePreviousLog,routeCurrentLog,routeScoresLog,routePrevWriteLog,routeCurrWriteLog,routeScoreWriteLog,routeBalanceWriteLog,routeRecordLog,routeSmallLog,
    pathLimitLog,pathValidatorsLog,pathBalancesLog,pathChooseLog,pathPreviousLog,pathCurrentLog,pathScoresLog,pathPrevWriteLog,pathCurrWriteLog,pathScoreWriteLog,pathBalanceWriteLog,pathRecordLog,pathSmallLog,
    last,quiet,rwEvent,row,atSP,start,pub.1,pub.2.2.2.2.2.2.1]

attribute [local irreducible] routeLimitLog


theorem emptyCalls (ha : admitted e m a) (he : Entry m a) :
    calls e (routeLimitLog e m a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun c hc => List.not_mem_nil ((boundLimit ha he).1.names c hc)

theorem agreement {f g : Final}
    (ha : admitted e m a) (hb : admitted d n a)
    (he : Entry m a) (he' : Entry n a) (pub : SamePublic e d)
    (agree : ∀ p, Readable a p → m p = n p)
    (exec : e.execRun e.sail e.cpu f.sail f.cpu xs)
    (exec' : d.execRun d.sail d.cpu g.sail g.cpu ys) :
    xs.map Event.pc = ys.map Event.pc ∧ dataBytes e false xs = dataBytes d false ys ∧
    dataBytes e true xs = dataBytes d true ys ∧ calls e xs = calls d ys := by
  obtain ⟨_,w,_⟩ := execution ha he
  obtain ⟨_,w',_⟩ := execution hb he'
  rw [ha.1.exec] at exec
  rw [hb.1.exec] at exec'
  have eq := (exec.unique w).2.2
  have eq' := (exec'.unique w').2.2
  rw [eq,eq']
  have logs := sameRoute pub he agree
  refine ⟨congrArg _ logs,?_,?_,(emptyCalls ha he).trans (emptyCalls hb he').symm⟩
  all_goals
    rw [logs]
    obtain ⟨base,text,_,size,_,_,sp,_⟩ := pub
    simp only [dataBytes,stack,image,sp,size,base,text]

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨xs,run,rfl⟩ := ex
  obtain ⟨ys,run',rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement (f := f) (g := g) ha hb he he' pub (fun p hp => bytes p hp (fun z => z))
    run run'
  exact ⟨rd,wr,cls,rfl,by simpa only [Contract.project,List.length_map] using congrArg List.length pc⟩

def controlExecution (e : Contract.Env) (f : Contract.Final) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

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
  exact (agreement (f := f) (g := g) ha hb he he' pub (fun p hp => bytes p hp (fun z => z)) run run').1




end Lantern.Proofs.RISCV64.AddValidatorToRegistry
