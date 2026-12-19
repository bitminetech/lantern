import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Equal

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


variable {n : Reference.Memory} {d : Env}
variable {xs ys : Log} {f g : Cpu}

theorem sameLog (pub : SamePublic e d) (a : Args) (last : EndAt) (path : Tape) :
    trace e a last path = trace d a last path := by
  have eq : blockLog e a = blockLog d a := by
    funext x
    cases x <;> simp only [blockLog,roomLog,scratchLog,initLog,testLog,activationLog,exitLog,sumLog,nextLog,floorLog,raiseLog,scaleLog,divideLog,windowLog,weightLog,take0Log,put0Log,take1Log,put1Log,take2Log,put2Log,take3Log,put3Log,take4Log,put4Log,advanceLog,bumpLog,countLog,prepareLog,readLog,writeLog,clearLog,rotateLog,doneLog,invalidLog,shortLog,commitLog,retLog,entry,origin,pub.1,pub.2.2.2.2.2.1]
  simp only [trace,eventsLog,eq,retLog,entry,origin,pub.1,pub.2.2.2.2.2.1]

theorem sameData (pub : SamePublic e d) (a : Args) (path : Tape) :
    eventsData e a path ++ retAcc e = eventsData d a path ++ retAcc d := by
  have eq : blockData e a = blockData d a := by
    funext x
    cases x <;> simp only [blockData,roomData,scratchData,initData,testData,activationData,exitData,sumData,nextData,floorData,raiseData,scaleData,divideData,windowData,weightData,take0Data,put0Data,take1Data,put1Data,take2Data,put2Data,take3Data,put3Data,take4Data,put4Data,advanceData,bumpData,countData,prepareData,readData,writeData,clearData,rotateData,doneData,invalidData,shortData,commitData,retAcc,pub.2.2.2.2.2.1]
  simp only [eventsData,eq,retAcc,pub.2.2.2.2.2.1]

attribute [local irreducible] trace

theorem agreement
    (ha : admitted e m a) (hb : admitted d n a) (he : Entry m a) (he' : Entry n a)
    (pub : SamePublic e d) (_agree : ∀ p, Readable a p → m p = n p)
    (run : Run e.fetch e.cpu xs f) (cl : closes 0 xs = true)
    (run' : Run d.fetch d.cpu ys g) (cl' : closes 0 ys = true) :
    xs.map Prod.fst = ys.map Prod.fst ∧
    dataBytes e false (obs e.cpu xs) = dataBytes d false (obs d.cpu ys) ∧
    dataBytes e true (obs e.cpu xs) = dataBytes d true (obs d.cpu ys) ∧
    calls e (obs e.cpu xs) = calls d (obs d.cpu ys) := by
  obtain ⟨last,path,sched⟩ := scheduleExists a
  obtain ⟨_,w,c,_,_,_,_,ds,cs⟩ := ProcessBuilderPendingPayments.run ha he sched
  obtain ⟨_,w',c',_,_,_,_,dt,ct⟩ := ProcessBuilderPendingPayments.run hb he' sched
  have eq := (closes_unique run cl w c).1
  have eq' := (closes_unique run' cl' w' c').1
  rw [eq,eq']
  have data := ds.trans ((sameData pub a path).trans dt.symm)
  refine ⟨congrArg _ (sameLog pub a last path),?_,?_,cs.trans ct.symm⟩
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




end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
