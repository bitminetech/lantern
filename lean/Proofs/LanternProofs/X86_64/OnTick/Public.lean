import LanternProofs.OnTickCalc
import LanternProofs.X86_64.OnTick.Equal

namespace Lantern.Proofs.X86_64.OnTick

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.OnTick
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.OnTick
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {n : Reference.Memory} {d : Env}
variable {xs ys : Log} {f g : Cpu}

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
    back,entry,origin,pub.1,pub.2.2.2.2.2.1]

theorem sameData (he : Entry m a) (pub : SamePublic e d)
    (agree : ∀ p, readable a p → m p = n p) :
    routeData e a (initial m a) ++ retAcc e = routeData d a (initial n a) ++ retAcc d := by
  have hJ (w : Words) : reset (timed w) 13 ≤ reset (timed w) 3 ↔ w 13 ≤ w 3 := by rfl
  have hF (w : Words) :
      raised (reset (timed w)) 3 18 ≤ raised (reset (timed w)) 3 8 ↔ w 18 ≤ w 8 := by
    unfold raised
    split <;> rfl
  simp only [retAcc,routeData,pullJData,pullFData,hJ,hF,crossed,prev,curr,
    sameInitial (i:=1) he agree (by decide),
    sameInitial (i:=2) he agree (by decide),
    sameInitial (i:=3) he agree (by decide),
    sameInitial (i:=8) he agree (by decide),
    sameInitial (i:=13) he agree (by decide),
    sameInitial (i:=18) he agree (by decide),
    sameInitial (i:=52) he agree (by decide),
    sameInitial (i:=53) he agree (by decide),
    startData,beforeData,badData,goodData,divideData,clearData,justData,justcopyData,finalData,finalcopyData,
    back,entry,origin,pub.1,pub.2.2.2.2.2.1]

attribute [local irreducible] trace

theorem agreement
    (ha : admitted e m a) (hb : admitted d n a) (he : Entry m a) (he' : Entry n a)
    (pub : SamePublic e d) (agree : ∀ p, readable a p → m p = n p)
    (run : Run e.fetch e.cpu xs f) (cl : closes 0 xs = true)
    (run' : Run d.fetch d.cpu ys g) (cl' : closes 0 ys = true) :
    xs.map Prod.fst = ys.map Prod.fst ∧
    dataBytes e false (obs e.cpu xs) = dataBytes d false (obs d.cpu ys) ∧
    dataBytes e true (obs e.cpu xs) = dataBytes d true (obs d.cpu ys) ∧
    calls e (obs e.cpu xs) = calls d (obs d.cpu ys) := by
  obtain ⟨_,w,c,_,_,_,_,ds,cs⟩ := OnTick.run ha he
  obtain ⟨_,w',c',_,_,_,_,dt,ct⟩ := OnTick.run hb he'
  have eq := (closes_unique run cl w c).1
  have eq' := (closes_unique run' cl' w' c').1
  rw [eq,eq']
  have data := ds.trans ((sameData he pub agree).trans dt.symm)
  refine ⟨congrArg _ (sameLog he pub agree),?_,?_,cs.trans ct.symm⟩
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

end Lantern.Proofs.X86_64.OnTick
