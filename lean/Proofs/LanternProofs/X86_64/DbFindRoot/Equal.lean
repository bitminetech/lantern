import LanternProofs.X86_64.DbFindRoot.Bounds

namespace Lantern.Proofs.X86_64.DbFindRoot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.DbFindRoot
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

def stepBound (m : Memory) (a : Args) : Nat := 15 + Lantern.X86_64.DbFind.stepBound m a

def machine : Machine Args where
  Env := Contract.Env
  Final := Cpu
  admissible e m a := Valid e m a ∧ ∃ l, Layout e a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout e a l) → (∃ l, Layout d a l) →
      ∃ l, Layout e a l ∧ Layout d a l



def trace (e : Contract.Env) (m : Memory) (a : Args) (l : Site) :=
  firstTrace e l ++ (body e l m a ++ tailTrace e l m a)

theorem stepsTrace (e : Contract.Env) (m : Memory) (a : Args) (l : Site) :
    (trace e m a l).length ≤ stepBound m a := by
  have len : (body e l m a).length ≤ Lantern.X86_64.DbFind.stepBound m a := by
    have h := Lantern.X86_64.DbFind.pathSize (model e l) m a a.count (DbFind.start m a)
    simp only [body,Lantern.X86_64.DbFind.trace,Lantern.X86_64.DbFind.stepBound,List.length_cons]
    omega
  unfold trace stepBound tailTrace
  split <;> simp only [List.length_append,firstTrace,loadTrace,branchTrace,calcTrace,storeTrace,lastTrace,
    List.length_cons,List.length_nil] <;> omega

structure Observed (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (f : Cpu) (tr : Trace) : Prop where
  part : Chunk e e e.cpu f tr (reads e m a l) (stores e m a l) [firstName]
  closed : closes 0 tr = true
  exactTrace : tr = trace e m a l

theorem evaluate (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ f tr, Observed e m a l f tr ∧ Returned e f ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) := by
  obtain ⟨s,pre⟩ := beginCall (viewer:=e) h v (fun _ st => st)
  obtain ⟨t,ready,r,cl,part⟩ := resume h v ent pre
  obtain ⟨f,tail,ret,stable,value⟩ := complete h v ent ready r
  have o : Observed e m a l f (trace e m a l) :=
    ⟨pre.chunk.join (part.join tail),fullClose e l m a cl,rfl⟩
  have len := stepsTrace e m a l
  generalize trace e m a l = tr at o len
  refine ⟨f,tr,o,ret,?_⟩
  refine {
    result := ?_
    writes := ?_
    reads := ?_
    unchanged := fun p nw _ ns => stable p nw ns
    rollback := fun _ _ hp => hp.elim
    noFailedEffects := fun _ => rfl
    calls := ?_
    stack := ?_
    steps := len
    effects := rfl }
  · with_reducible
      simp only [spec,project]
      exact value
  · intro p hp
    change p ∈ dataBytes e true (obs e.cpu tr) at hp
    rw [o.part.writesEq] at hp
    exact .inl (checkWrites h v ent p hp)
  · intro p hp
    change p ∈ dataBytes e false (obs e.cpu tr) at hp
    rw [o.part.readsEq] at hp
    exact .inl (checkReads h v ent p hp)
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
  obtain ⟨f,tr,o,ret,ok⟩ := evaluate h v ent
  refine ⟨⟨f,project e f tr,tr,o.part.run,o.closed,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,closed,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique other closed o.part.run o.closed
  exact ⟨ok,ret⟩

end Lantern.Proofs.X86_64.DbFindRoot
