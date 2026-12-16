import LanternProofs.X86_64.BaseReward.Return
import LanternProofs.X86_64.BaseReward.Invoke

namespace Lantern.Proofs.X86_64.BaseReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseRewardPerIncrement
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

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


def reads (e : Contract.Env) (m : Memory) (a : Args) :=
  calleeReads e m (args e a)

def tailPCs (e : Contract.Env) (l : Site) (m : Memory) (a : Args) :=
  (branchTrace e).map Prod.fst ++ (if good m a then
    (rootTrace e l).map Prod.fst ++ (lantern_integer_squareroot.pcs l.root (total m a) ++
    (calcTrace e ++ storeTrace e).map Prod.fst) else []) ++ (lastTrace e).map Prod.fst

def control (e : Contract.Env) (m : Memory) (a : Args) (l : Site) :=
  (firstTrace e l).map Prod.fst ++ (calleePCs e l m a ++ tailPCs e l m a)

theorem withinVisible {b : Nat} (ft : Fits b 8) {p : Val}
    (hp : p ∈ visible e (addr b)) : Within b 8 p := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
  exact within_of_add ft (List.mem_range.mp hi)

theorem checkReads (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (p : Val) (hp : p ∈ reads e m a) : readable m a p := by
  have inp := Lantern.Reference.BalanceCall.inputs (m₂ := m) ent.balance (fun _ _ => rfl)
  exact (inp.readable_iff (tmp e) p).mp (readsValid e m (args e a) (relocated h v ent) p hp)

theorem checkWrites (ent : Entry m a) (p : Val)
    (hp : p ∈ stores e m a) : Within a.out 8 p := by
  unfold stores at hp
  split at hp
  · exact withinVisible ent.balance.2.2.2.2.2.2.2.1 hp
  · cases hp

def combined (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (xs ys : Trace) :=
  firstTrace e l ++ (xs ++ tailTrace e l m a ys)

theorem lengthBound (e : Contract.Env) (m : Memory) (a : Args) (l : Site)
    (xs ys : Trace) (le : xs.length ≤ lantern_get_total_active_balance.stepBound m a) (bound : ys.length ≤ 652) :
    (combined e m a l xs ys).length ≤ stepBound m a := by
  unfold combined stepBound tailTrace
  split <;> simp only [firstTrace,branchTrace,rootTrace,calcTrace,storeTrace,lastTrace,
    List.length_append,List.length_cons,List.length_nil] <;> omega

structure Observed (e viewer : Contract.Env) (m : Memory) (a : Args) (l : Site)
    (f : Cpu) (tr : Trace) : Prop where
  part : Chunk e viewer e.cpu f tr (calleeReads viewer m (args e a)) (stores viewer m a)
    (["lantern_get_total_active_balance","lantern_get_current_epoch"] ++ rootCalls m a)
  closed : closes 0 tr = true
  pcs : tr.map Prod.fst = control e m a l
  len : tr.length ≤ stepBound m a

set_option linter.constructorNameAsVariable false in
theorem evalIn (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (viewer : Contract.Env) (incl : ∀ p, stack e p → stack viewer p) :
    ∃ f tr, Observed e viewer m a l f tr ∧ Returned e f ∧ f.ms = none ∧ Stable e m a f ∧
      result m a (f.regs.get .rax).toNat f.mem.read := by
  obtain ⟨s,pre⟩ := beginCall h v incl
  obtain ⟨t,xs,inv⟩ := invoke h v incl ent pre
  obtain ⟨f,ys,done'⟩ := complete h v incl ent inv.post
  let tr := combined e m a l xs ys
  have o : Observed e viewer m a l f tr := by
    refine ⟨?_,fullClose e l m a inv.closed done'.closed,?_,lengthBound e m a l xs ys inv.len done'.bounded⟩
    · simpa only [tr,combined,List.nil_append,List.cons_append,List.append_nil]
        using pre.chunk.join (inv.part.join done'.part)
    unfold tr combined control
    rw [List.map_append,List.map_append,inv.pcs]
    unfold tailTrace tailPCs
    split
    next ok => simp only [List.map_append,done'.path ok]
    next => simp only [List.map_append,List.map_nil]
  with_reducible exact ⟨f,tr,o,done'.ret,done'.live,done'.stable,done'.result⟩

set_option linter.constructorNameAsVariable false in
theorem evaluate (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ f tr, Observed e e m a l f tr ∧ Returned e f ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) := by
  obtain ⟨f,tr,o,ret,_,stable,value⟩ := evalIn h v ent e (fun _ st => st)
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
    steps := o.len
    effects := rfl }
  · with_reducible
      simp only [spec,project]
      exact value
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
    unfold rootCalls at hc
    split at hc <;> simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hc
    · rcases hc with rfl|rfl|rfl <;> simp [spec,Lantern.Reference.GetTotalActiveBalance.spec]
    · rcases hc with rfl|rfl <;> simp [spec,Lantern.Reference.GetTotalActiveBalance.spec]
  · have hb := stackUse_le_of_all e (obs e.cpu tr) 168 o.part.bound
    with_reducible
      simp only [project,spec,Lantern.Reference.GetTotalActiveBalance.stackBytes]
      unfold obs at hb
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

end Lantern.Proofs.X86_64.BaseReward
