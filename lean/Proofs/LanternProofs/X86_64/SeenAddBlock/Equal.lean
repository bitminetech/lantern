import LanternProofs.X86_64.SeenAddBlock.Trace

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


open Lantern.Reference (Memory)


structure Observed (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (s f : Cpu) (tr : Trace) : Prop where
  ready : Ready e m a l s
  part : Chunk e e e.cpu f tr (reads e m a l s) (stores e m a l s) [firstName]
  closed : closes 0 tr = true
  exactTrace : tr = trace e m a l s

theorem evaluate (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ s f tr, Observed e m a l s f tr ∧ Returned e f ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (report e f tr) := by
  obtain ⟨s,pre⟩ := beginCall (viewer:=e) h v ent (fun _ st => st)
  obtain ⟨t,r,cl,part⟩ := resume h v ent pre
  obtain ⟨f,tail,ret,res⟩ := afterCall h v ent r
  have o : Observed e m a l s f (trace e m a l s) :=
    ⟨pre.ready,pre.chunk.join (part.join tail),fullClose e l m a cl,rfl⟩
  have len := stepsTrace e m a l s
  generalize trace e m a l s = tr at o len
  refine ⟨s,f,tr,o,ret,?_⟩
  refine ⟨res.1,?_,?_,fun q nw _ ns => res.2 q ns nw,?_,fun _ => rfl,?_,?_,len,rfl⟩
  · intro q hq
    change q ∈ bytesOf e true (obs e.cpu tr) at hq
    rw [o.part.writesEq] at hq
    exact .inl (checkWrites h v ent o.ready q hq)
  · intro q hq
    change q ∈ bytesOf e false (obs e.cpu tr) at hq
    rw [o.part.readsEq] at hq
    exact .inl (checkReads h v ent o.ready q hq)
  · intro fail q state
    apply res.2 q (fun hs => (v.stackApart _ hs).2.1 (.inl state))
    intro ww
    have ok := res.1
    simp only [result,ref,ite_eq_left ww.1] at ok
    exact fail ok.1
  · intro c hc
    change c ∈ calls e (obs e.cpu tr) at hc
    rw [o.part.callsEq] at hc
    exact hc
  · have hb := stackUse_le_of_all e (obs e.cpu tr) e.bound o.part.bound
    rw [h.bound] at hb
    exact hb

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨v,l,h⟩ : Valid e m a ∧ ∃ l, Layout e a l := adm
  obtain ⟨_,f,tr,o,ret,ok⟩ := evaluate h v ent
  refine ⟨⟨f,report e f tr,tr,o.part.run,o.closed,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,closed,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique other closed o.part.run o.closed
  exact ⟨ok,ret⟩

end Lantern.Proofs.X86_64.SeenAddBlock
