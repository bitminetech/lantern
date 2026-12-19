import LanternProofs.AddBuilderPublic
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Equal

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


variable {n : Reference.Memory} {d : Env}
variable {xs ys : Log} {f g : Cpu}

theorem sameLog (he : Entry m a) (hf : Entry n a) (pub : SamePublic e d)
    (agree : ∀ p, Readable a p → m p = n p) :
    trace e m a = trace d n a := by
  have same := matching he agree
  have sel := same.same he hf
  have ok : enough m a ↔ enough n a := by unfold enough next;rw [sel]
  have write : writeLog e m a = writeLog d n a := by
    simp only [writeLog,log0,log1,log2,log3,log4,log5,log6,log7,log8,log9,target,sel,retLog,entry,origin,pub.1,pub.2.2.2.2.2.1]
  have aux (idx k : Nat) (bd : idx+k = a.count) :
      scanLog e m a idx k = scanLog d n a idx k := by
    induction k generalizing idx with
    | zero =>
      rw [scanLog,scanLog,write]
      simp only [ok,testLog,roomLog,extendLog,failLog,retLog,entry,origin,pub.1,pub.2.2.2.2.2.1]
    | succ k ih =>
      have hi : idx < a.count := by omega
      rw [scanLog,scanLog,write,same.clock,same.epochs idx hi,same.balances idx hi,ih (idx+1) (by omega)]
      simp only [testLog,dueLog,balanceLog,nextLog,retLog,entry,origin,pub.1,pub.2.2.2.2.2.1]
  have lastScan := aux _ _ (Nat.zero_add _)
  simp only [trace,routeLog,initLog,returnAt,ok,lastScan,retLog,entry,origin,pub.1,pub.2.2.2.2.2.1]

theorem sameData (he : Entry m a) (hf : Entry n a) (pub : SamePublic e d)
    (agree : ∀ p, Readable a p → m p = n p) :
    routeData e m a ++ retAcc e = routeData d n a ++ retAcc d := by
  have same := matching he agree
  have sel := same.same he hf
  have ok : enough m a ↔ enough n a := by unfold enough next;rw [sel]
  have write : writeData e m a = writeData d n a := by
    simp only [writeData,data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,target,sel,pub.2.2.2.2.2.1]
  have aux (idx k : Nat) (bd : idx+k = a.count) :
      scanData e m a idx k = scanData d n a idx k := by
    induction k generalizing idx with
    | zero =>
      rw [scanData,scanData,write]
      simp only [ok,testData,roomData,extendData,failData,pub.2.2.2.2.2.1]
    | succ k ih =>
      have hi : idx < a.count := by omega
      rw [scanData,scanData,write,same.clock,same.epochs idx hi,same.balances idx hi,ih (idx+1) (by omega)]
      simp only [testData,dueData,balanceData,nextData,pub.2.2.2.2.2.1]
  have lastScan := aux _ _ (Nat.zero_add _)
  simp only [routeData,initData,retAcc,lastScan,pub.2.2.2.2.2.1]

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
  obtain ⟨_,w,c,_,_,_,_,ds,cs⟩ := AddBuilderToRegistry.run ha he
  obtain ⟨_,w',c',_,_,_,_,dt,ct⟩ := AddBuilderToRegistry.run hb he'
  have eq := (closes_unique run cl w c).1
  have eq' := (closes_unique run' cl' w' c').1
  rw [eq,eq']
  have data := ds.trans ((sameData he he' pub agree).trans dt.symm)
  refine ⟨congrArg _ (sameLog he he' pub agree),?_,?_,cs.trans ct.symm⟩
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



end Lantern.Proofs.X86_64.AddBuilderToRegistry
