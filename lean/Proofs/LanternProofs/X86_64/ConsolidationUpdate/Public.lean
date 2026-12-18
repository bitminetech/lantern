import LanternProofs.X86_64.ConsolidationUpdate.ChildSame

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


variable {d : Env} {n : Memory} {l : Site} {xs ys : Log} {u v f g : Cpu}

theorem localSame {x y : Events} (pub : SamePublic e d) (eq : accessList x = accessList y)
    (w : Bool) : dataBytes e w x = dataBytes d w y := by
  obtain ⟨base,text,_,size,_,sp,_,_⟩ := pub
  simp only [dataBytes,eq,stack,stackLow,code,sp,size,base,text]
  rfl

theorem pathSame (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (hl' : Layout d a l) (pub : SamePublic e d) (agree : ∀ p, readable a p → m p = n p)
    (h : Path e m a l s t f xs) (h' : Path d n a l u v g ys) :
    (trace e m a xs).map Prod.fst = (trace d n a ys).map Prod.fst ∧
    dataBytes e false (obs e.cpu (trace e m a xs)) = dataBytes d false (obs d.cpu (trace d n a ys)) ∧
    dataBytes e true (obs e.cpu (trace e m a xs)) = dataBytes d true (obs d.cpu (trace d n a ys)) ∧
    calls e (obs e.cpu (trace e m a xs)) = calls d (obs d.cpu (trace d n a ys)) := by
  have eq := sameConsolidation he agree
  have st : codeAt m a = codeAt n a := eq.limits.base.status_eq
  have inp : x m a = x n a := eq.inputEq
  obtain ⟨pc,rd,wr,cls⟩ := childSame ha he hl hl' pub agree h.pre h'.pre h.child h'.child
  have base := pub.1
  have sp := pub.2.2.2.2.2.1
  have lo : low e = low d := by unfold low;rw [sp]
  have pre := localSame (y:=obs d.cpu (before d a)) pub (h.pre.accesses.trans (by rw [h'.pre.accesses,prepData,lo];rfl))
  have post := localSame (y:=obs v (tailLog d n a)) pub (h.post.accesses.trans (by
    rw [h'.post.accesses]
    simp only [tailData,gateData,updateData,okData,readData,retAcc,lo,sp,st,inp]))
  rw [h.seen hl,h'.seen hl']
  refine ⟨?_,?_,?_,?_⟩
  · have b : before e a = before d a := by simp only [before,prep,entry,origin,base]
    have t : tailLog e m a = tailLog d n a := by
      simp only [tailLog,gateLog,updateLog,readLog,calcLog,selectLog,subLog,zeroLog,moreLog,
        prodLog,addLog,okLog,badLog,returnLog,recover,entry,origin,base,st,inp]
    rw [trace,trace,b,t,List.map_append,List.map_append,List.map_append,List.map_append,pc]
  · simp only [dataBytes_append,pre false,post false,rd]
  · simp only [dataBytes_append,pre true,post true,wr]
  · simp only [calls_append,h.pre.calls,h'.pre.calls,h.post.calls,h'.post.calls,cls]

theorem agreement (h : Layout e a l) (h' : Layout d a l)
    (ha : admitted e m a) (hb : admitted d n a) (he : Entry .consolidation m a) (he' : Entry .consolidation n a)
    (pub : SamePublic e d) (agree : ∀ p, readable a p → m p = n p)
    (run : Run e.fetch e.cpu xs f) (cl : closes 0 xs = true)
    (run' : Run d.fetch d.cpu ys g) (cl' : closes 0 ys = true) :
    xs.map Prod.fst = ys.map Prod.fst ∧
    dataBytes e false (obs e.cpu xs) = dataBytes d false (obs d.cpu ys) ∧
    dataBytes e true (obs e.cpu xs) = dataBytes d true (obs d.cpu ys) ∧
    calls e (obs e.cpu xs) = calls d (obs d.cpu ys) := by
  obtain ⟨_,_,_,_,w⟩ := execute ha he h
  obtain ⟨_,_,_,_,z⟩ := execute hb he' h'
  obtain ⟨rfl,rfl⟩ := closes_unique run cl (w.run h) (w.closed h)
  obtain ⟨rfl,rfl⟩ := closes_unique run' cl' (z.run h') (z.closed h')
  exact pathSame ha he h h' pub agree w z

theorem publicTrace : (spec .consolidation).PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.1 hb.1
  obtain ⟨xs,run,cx,rfl⟩ := ex
  obtain ⟨ys,run',cy,rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement h h' ha hb he he' pub.1 (fun p hp => bytes p hp (fun z => z))
    run cx run' cy
  exact ⟨rd,wr,cls,rfl,by simpa only [Contract.project,List.length_map] using congrArg List.length pc⟩


def controlExecution (e : Contract.Env) (f : Cpu) (pcs : List Val) : Prop :=
  ∃ tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      (spec .consolidation).entry m a → (spec .consolidation).entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, (spec .consolidation).readable m a p → ¬(spec .consolidation).secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.1 hb.1
  obtain ⟨_,run,cx,rfl⟩ := ex
  obtain ⟨_,run',cy,rfl⟩ := ey
  exact (agreement h h' ha hb he he' pub.1 (fun p hp => bytes p hp (fun z => z)) run cx run' cy).1


end Lantern.Proofs.X86_64.ConsolidationUpdate
