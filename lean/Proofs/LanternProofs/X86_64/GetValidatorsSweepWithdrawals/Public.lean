import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Equal

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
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
    cases x with
    | test p | step p | key p _ | amount p _ =>
      cases p <;> simp only [blockLog,scratchLog,limitLog,initLog,prepLog,boundLog,countLog,fullLog,validLog,openLog,ptLog,pkLog,paLog,pnLog,switchLog,wtLog,wkLog,waLog,wnLog,balanceLog,prefixtestLog,otherLog,dueLog,positiveLog,directLog,capLog,growLog,effectivetestLog,excessLog,reduceLog,checkLog,payLog,address0Log,address1Log,address2Log,bumpLog,cycleLog,wrapLog,incrementLog,doneLog,shortLog,invalidLog,badLog,overflowLog,retLog,entry,origin,pub.1,pub.2.2.2.2.2.1]
    | _ => simp only [blockLog,scratchLog,limitLog,initLog,prepLog,boundLog,countLog,fullLog,validLog,openLog,ptLog,pkLog,paLog,pnLog,switchLog,wtLog,wkLog,waLog,wnLog,balanceLog,prefixtestLog,otherLog,dueLog,positiveLog,directLog,capLog,growLog,effectivetestLog,excessLog,reduceLog,checkLog,payLog,address0Log,address1Log,address2Log,bumpLog,cycleLog,wrapLog,incrementLog,doneLog,shortLog,invalidLog,badLog,overflowLog,retLog,entry,origin,pub.1,pub.2.2.2.2.2.1]
  simp only [trace,eventsLog,eq,retLog,entry,origin,pub.1,pub.2.2.2.2.2.1]

theorem sameData (pub : SamePublic e d) (a : Args) (path : Tape) :
    eventsData e a path ++ retAcc e = eventsData d a path ++ retAcc d := by
  have eq : blockData e a = blockData d a := by
    funext x
    cases x with
    | test p | step p | key p _ | amount p _ =>
      cases p <;> simp only [blockData,scratchData,limitData,initData,prepData,boundData,countData,fullData,validData,openData,ptData,pkData,paData,pnData,switchData,wtData,wkData,waData,wnData,balanceData,prefixtestData,otherData,dueData,positiveData,directData,capData,growData,effectivetestData,excessData,reduceData,checkData,payData,address0Data,address1Data,address2Data,bumpData,cycleData,wrapData,incrementData,doneData,shortData,invalidData,badData,overflowData,retAcc,pub.2.2.2.2.2.1]
    | _ => simp only [blockData,scratchData,limitData,initData,prepData,boundData,countData,fullData,validData,openData,ptData,pkData,paData,pnData,switchData,wtData,wkData,waData,wnData,balanceData,prefixtestData,otherData,dueData,positiveData,directData,capData,growData,effectivetestData,excessData,reduceData,checkData,payData,address0Data,address1Data,address2Data,bumpData,cycleData,wrapData,incrementData,doneData,shortData,invalidData,badData,overflowData,retAcc,pub.2.2.2.2.2.1]
  simp only [eventsData,eq,retAcc,pub.2.2.2.2.2.1]

attribute [local irreducible] trace

theorem agreement
    (ha : admitted e m a) (hb : admitted d n a) (he : Entry m a) (he' : Entry n a)
    (pub : SamePublic e d) (agree : ∀ p, Readable a p → m p = n p)
    (run : Run e.fetch e.cpu xs f) (cl : closes 0 xs = true)
    (run' : Run d.fetch d.cpu ys g) (cl' : closes 0 ys = true) :
    xs.map Prod.fst = ys.map Prod.fst ∧
    dataBytes e false (obs e.cpu xs) = dataBytes d false (obs d.cpu ys) ∧
    dataBytes e true (obs e.cpu xs) = dataBytes d true (obs d.cpu ys) ∧
    calls e (obs e.cpu xs) = calls d (obs d.cpu ys) := by
  obtain ⟨last,path,sched⟩ := scheduleExists m a
  have other := sched.transfer (matching he agree)
  obtain ⟨_,w,c,_,_,_,_,ds,cs⟩ := GetValidatorsSweepWithdrawals.run ha he sched
  obtain ⟨_,w',c',_,_,_,_,dt,ct⟩ := GetValidatorsSweepWithdrawals.run hb he' other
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




end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
