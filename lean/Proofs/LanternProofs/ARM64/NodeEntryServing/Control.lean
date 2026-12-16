import LanternProofs.ARM64.NodeEntryServing.Equal

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


variable {d : Env} {n : Lantern.Reference.Memory} {f g : State}

theorem agreement {xs ys : List Event} (h : Layout e a l) (h' : Layout d a l)
    (v : Admit e m a) (v' : Admit d n a)
    (he : Entry m a) (he' : Entry n a) (pub : SamePublic e d)
    (agree : ∀ p, Readable a p → m p = n p)
    (run : DWalk e.prog e.mkEvent 0 e.state f xs)
    (run' : DWalk d.prog d.mkEvent 0 d.state g ys) :
    xs.map Event.pc = ys.map Event.pc ∧ dataBytes e false xs = dataBytes d false ys ∧
    dataBytes e true xs = dataBytes d true ys ∧ calls e xs = calls d ys := by
  obtain ⟨_,_,w,_,eqx,_⟩ := evaluate h v he
  obtain ⟨_,_,w',_,eqy,_⟩ := evaluate h' v' he'
  obtain ⟨rfl,rfl⟩ := DWalk.unique w run
  obtain ⟨rfl,rfl⟩ := DWalk.unique w' run'


  have val := queryAgree he (.inl rfl) agree


  obtain ⟨base,text,_,size,_,stk,_⟩ := pub
  have frameEq : frameBase e a = frameBase d a := by unfold frameBase;rw [stk]
  have inner {k : Nat} (key : k = 72 ∨ k = 216) : body e a l m k = body d a l n k :=
    Lantern.ARM64.NodeServing.sameLogAt (he.callee key) rfl (congrArg addr frameEq) (fun p hp _ => agree p (readable key hp))
  have full : trace e m a l = trace d n a l := by
    simp only [trace,preTrace,saveTrace,reserveEvent,row,retryTrace,testTrace,cell,epilogue,atStep,inner (.inl rfl),inner (.inr rfl),val,base,frameEq,wrapperPC,stk]
  rw [eqx,eqy,callTrace h he,callTrace h' he',full,val]
  have bytes (b : Bool) : dataBytes e b (trace d n a l) = dataBytes d b (trace d n a l) := by
    simp only [dataBytes,stack,image,base,text,size,stk] <;> rfl
  exact ⟨rfl,bytes false,bytes true,rfl⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨xs,run,rfl⟩ := ex
  obtain ⟨ys,run',rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z))
    run run'
  exact ⟨rd,wr,cls,rfl,by simpa only [project,List.length_map] using congrArg List.length pc⟩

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
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨_,run,rfl⟩ := ex
  obtain ⟨_,run',rfl⟩ := ey
  exact (agreement h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z)) run run').1

end Lantern.Proofs.ARM64.NodeEntryServing
