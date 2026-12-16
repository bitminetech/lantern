import LanternProofs.ARM64.SeenAddBlock.Trace

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}




theorem evaluate (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) :
    ∃ s f xs, Ready e m a l s ∧
      DWalk e.prog e.mkEvent 0 e.state f xs ∧ Returned e f ∧
      xs = trace e m a l s ∧ spec.Guarantees .arm64 stepBound (stack e) m a (project e f xs) := by
  obtain ⟨s,p⟩ := beginCall h v ent
  obtain ⟨t,r,lift⟩ := resume h v ent p
  obtain ⟨f,walk,ret,res⟩ := afterCall v ent r
  have walkAll := lift _ _ walk
  refine ⟨s,f,trace e m a l s,p.ready,walkAll,ret,rfl,?_⟩
  have rd := access v ent p.ready false
  have wr := access v ent p.ready true
  have cls := callTrace h ent p.ready
  have stk := stackTrace v ent p.ready
  have len := stepsTrace ent p.ready
  generalize trace e m a l s = xs at rd wr cls stk len ⊢
  refine ⟨res.1,?_,?_,fun q nw _ ns => res.2 q ns nw,?_,fun _ => rfl,?_,stk,len,rfl⟩
  · exact fun q hq => Or.inl (wr q hq)
  · exact fun q hq => Or.inl (rd q hq)
  · intro fail q state
    have ns : ¬stack e q := fun hs => (v.entry.stackApart _ hs).2.1 (.inl state)
    apply res.2 q ns
    intro ww
    have ok := res.1
    change result m a (f.readReg64 (argReg 0)).toNat (f.mem.read8) at ok
    simp only [result,ref,ite_eq_left ww.1] at ok
    exact fail ok.1
  · intro c hc
    change c ∈ calls e xs at hc
    rw [cls] at hc;exact hc

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨v,l,h⟩ : Admit e m a ∧ ∃ l, Layout e a l := adm
  obtain ⟨_,f,xs,_,walk,ret,_,ok⟩ := evaluate h v ent
  refine ⟨⟨f,project e f xs,xs,walk,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique other walk
  exact ⟨ok,ret⟩

end Lantern.Proofs.ARM64.SeenAddBlock
