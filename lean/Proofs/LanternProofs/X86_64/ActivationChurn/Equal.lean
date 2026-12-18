import LanternProofs.X86_64.ActivationChurn.Return
import LanternProofs.X86_64.ActivationChurn.Invoke

namespace Lantern.Proofs.X86_64.ActivationChurn

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ActivationChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

def machine (k : Kind) : Machine Args where
  Env := Contract.Env
  Final := Cpu
  admissible e m a := Valid k e m a ∧ ∃ l, Layout k e a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout k e a l) → (∃ l, Layout k d a l) →
      ∃ l, Layout k e a l ∧ Layout k d a l


def reads (e : Contract.Env) (k : Kind) (m : Memory) (a : Args) :=
  nestedReads e k m a ++ added e k m a

def control (e : Contract.Env) (k : Kind) (m : Memory) (a : Args) (l : Site) :=
  (firstTrace e l).map Prod.fst ++ (calleePCs e l k m a ++ (tailTrace e k m a).map Prod.fst)

theorem withinVisible {b : Nat} (ft : Fits b 8) {p : Val}
    (hp : p ∈ visible e (addr b)) : Within b 8 p := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
  exact within_of_add ft (List.mem_range.mp hi)

theorem checkReads (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (p : Val) (hp : p ∈ reads e k m a) : readable k m a p := by
  rcases List.mem_append.mp hp with rd|rd
  · rcases List.mem_append.mp rd with hit|extra
    · exact .inl (.inl (Lantern.Proofs.X86_64.BalanceChurn.readsValid e m (activeArgs e a) (activeEntry h v ent) p hit))
    · unfold Lantern.Proofs.X86_64.BalanceChurn.added at extra
      split at extra
      · rcases List.mem_append.mp extra with left|right
        · exact .inl (.inr (.inl (Lantern.Proofs.X86_64.BalanceChurn.withinVisible (Lantern.Proofs.X86_64.BalanceChurn.configFit ent _ (.inl rfl)) left)))
        · exact .inl (.inr (.inr (Lantern.Proofs.X86_64.BalanceChurn.withinVisible (Lantern.Proofs.X86_64.BalanceChurn.configFit ent _ (.inr rfl)) right)))
      · cases extra
  · unfold added at rd
    split at rd
    · exact .inr (withinVisible (configFit ent _ rfl) rd)
    · cases rd

theorem checkWrites (ent : Entry k m a) (p : Val)
    (hp : p ∈ stores e m a) : Within a.out 8 p := by
  unfold stores at hp
  split at hp
  · exact withinVisible ent.balance.2.2.2.2.2.2.2.1 hp
  · cases hp

def combined (e : Contract.Env) (k : Kind) (m : Memory) (a : Args) (l : Site) (xs : Trace) :=
  firstTrace e l ++ (xs ++ tailTrace e k m a)

theorem lengthBound (e : Contract.Env) (k : Kind) (m : Memory) (a : Args) (l : Site)
    (xs : Trace) (le : xs.length ≤ Lantern.Proofs.X86_64.BalanceChurn.stepBound m a) :
    (combined e k m a l xs).length ≤ stepBound m a := by
  have first : (firstTrace e l).length = 5 := rfl
  have last : (tailTrace e k m a).length ≤ 12 := by
    unfold tailTrace
    split
    · exact Nat.le_refl 12
    · exact (by decide : 4 ≤ 12)
  unfold combined stepBound
  rw [List.length_append,List.length_append,first]
  omega

structure Observed (e : Contract.Env) (k : Kind) (m : Memory) (a : Args) (l : Site)
    (f : Cpu) (tr : Trace) : Prop where
  part : Chunk e e e.cpu f tr (reads e k m a) (stores e m a)
    [(Lantern.Reference.BalanceChurn.spec k).name,"lantern_get_total_active_balance","lantern_get_current_epoch"]
  closed : closes 0 tr = true
  pcs : tr.map Prod.fst = control e k m a l
  len : tr.length ≤ stepBound m a

set_option linter.constructorNameAsVariable false in
theorem evaluate (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) :
    ∃ f tr, Observed e k m a l f tr ∧ Returned e f ∧
      (spec k).Guarantees .x86_64 stepBound (stack e) m a (project e f tr) := by
  obtain ⟨s,pre⟩ := beginCall h v (viewer:=e) (fun _ hp => hp)
  obtain ⟨t,xs,inv⟩ := invoke h v (fun _ hp => hp) ent pre
  obtain ⟨f,done'⟩ := complete h v (viewer:=e) (fun _ hp => hp) ent inv.post
  let tr := combined e k m a l xs
  have o : Observed e k m a l f tr := by
    refine ⟨?_,fullClose e l k m a inv.closed,?_,
      lengthBound e k m a l xs inv.len⟩
    · simpa only [reads,nestedReads,tr,combined,List.nil_append,List.cons_append,List.append_nil]
        using pre.chunk.join (inv.part.join done'.part)
    unfold tr combined control
    rw [List.map_append,List.map_append,inv.pcs]
  refine ⟨f,tr,o,done'.ret,?_⟩
  refine {
    result := ?_
    writes := ?_
    reads := ?_
    unchanged := fun p nw _ ns => done'.stable p nw ns
    rollback := fun _ _ hp => hp.elim
    noFailedEffects := fun _ => rfl
    calls := ?_
    stack := ?_
    steps := o.len
    effects := rfl }
  · with_reducible
      simp only [spec,project]
      exact done'.result
  · intro p hp
    change p ∈ dataBytes e true (obs e.cpu tr) at hp
    rw [o.part.writesEq] at hp
    exact .inl (checkWrites ent p hp)
  · intro p hp
    change p ∈ dataBytes e false (obs e.cpu tr) at hp
    rw [o.part.readsEq] at hp
    exact .inl (checkReads h v ent p hp)
  · intro c hc
    change c ∈ calls e (obs e.cpu tr) at hc
    rw [o.part.callsEq] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl <;> simp [spec,Lantern.Reference.BalanceChurn.spec,Lantern.Reference.GetTotalActiveBalance.spec]
  · have hb := stackUse_le_of_all e (obs e.cpu tr) 216 o.part.bound
    with_reducible
      simp only [project,spec,Lantern.Reference.GetTotalActiveBalance.stackBytes]
      unfold obs at hb
      exact hb

theorem equal (k : Kind) : (spec k).Equal .x86_64 stepBound (machine k) := by
  intro e m a ent adm
  obtain ⟨v,l,h⟩ : Valid k e m a ∧ ∃ l, Layout k e a l := adm
  obtain ⟨f,tr,o,ret,ok⟩ := evaluate h v ent
  refine ⟨⟨f,project e f tr,tr,o.part.run,o.closed,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,closed,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique other closed o.part.run o.closed
  exact ⟨ok,ret⟩

end Lantern.Proofs.X86_64.ActivationChurn
