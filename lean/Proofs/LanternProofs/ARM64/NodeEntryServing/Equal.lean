import LanternProofs.ARM64.NodeEntryServing.Trace

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


theorem evaluate (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) :
    ∃ f xs, DWalk e.prog e.mkEvent 0 e.state f xs ∧ Returned e f ∧
      xs = trace e m a l ∧ spec.Guarantees .arm64 stepBound (stack e) m a (project e f xs) := by
  obtain ⟨f,walkAll,ret,val,frame⟩ := complete h v ent
  refine ⟨f,trace e m a l,walkAll,ret,rfl,?_⟩
  have rd := access (l:=l) v ent false
  have wr := access (l:=l) v ent true
  have cls := callTrace h ent
  have stk := stackTrace l v ent
  have len := stepsTrace e l ent
  generalize trace e m a l = xs at rd wr cls stk len ⊢
  refine ⟨val,?_,?_,fun q nw _ ns => frame q nw ns,

    fun _ _ h => h.elim,fun _ => rfl,?_,stk,len,rfl⟩
  · exact fun q hq => Or.inl (wr q hq)
  · intro q hq
    rcases rd q hq with r|w
    · exact .inl r
    · exact .inr (.inl w)
  · intro c hc
    change c ∈ calls e xs at hc
    rw [cls] at hc
    change c ∈ ["lantern_node_serving"]
    split at hc <;> simp_all only [List.mem_append,List.mem_singleton,List.not_mem_nil,or_false,or_self]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨v,l,h⟩ : Admit e m a ∧ ∃ l, Layout e a l := adm
  obtain ⟨f,xs,walk,ret,_,ok⟩ := evaluate h v ent
  refine ⟨⟨f,project e f xs,xs,walk,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique other walk
  exact ⟨ok,ret⟩

end Lantern.Proofs.ARM64.NodeEntryServing
