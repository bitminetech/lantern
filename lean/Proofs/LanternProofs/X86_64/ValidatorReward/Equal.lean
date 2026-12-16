import LanternProofs.X86_64.ValidatorReward.Return

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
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


open GetTotalActiveBalance (validatorsOffset)
open BaseReward (withinVisible)

def stepBound (m : Memory) (a : Args) : Nat := 683 + BaseReward.stepBound m a.toArgs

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



def reads (e : Contract.Env) (m : Memory) (a : Args) (l : Site) :=
  BaseReward.calleeReads e m (feed e a l) ++ tailReads e m a

def tailPCs (e : Contract.Env) (l : Site) (m : Memory) (a : Args) :=
  (branchTrace e l).map Prod.fst ++ (if good m a then
    (if l.k then (rootTrace e l).map Prod.fst ++ lantern_integer_squareroot.pcs l.root (total m a) else []) ++
    (lookupTrace e l ++ (calcTrace e l ++ storeTrace e l)).map Prod.fst else []) ++ (lastTrace e l).map Prod.fst

def control (e : Contract.Env) (m : Memory) (a : Args) (l : Site) :=
  (firstTrace e l).map Prod.fst ++ (helperPC e l m a ++ tailPCs e l m a)


theorem checkReads (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (p : Val) (hp : p ∈ reads e m a l) : readable m a p := by
  rcases List.mem_append.mp hp with helper|tail
  · exact feedReadable e l m a p (BaseReward.readsValid e m _ (feedEntry h v ent) p helper)
  unfold tailReads at tail
  split at tail
  · rcases List.mem_append.mp tail with start|eff
    · rcases List.mem_append.mp start with ix|off
      · exact .inr (withinVisible ent.fits ix)
      · have ft : Fits (a.state+validatorsOffset a.preset) 8 := by
          have le : validatorsOffset a.preset+8 ≤ GetTotalActiveBalance.beaconStateMinBytes a.preset :=
            by cases a.preset <;> decide
          have sz := ent.balance.2.1
          unfold Fits at *;omega
        exact offset_read p (withinVisible ft off)
    · exact location_read ent p (withinVisible (location_fit ent) eff)
  · cases tail

theorem checkWrites (ent : Entry m a) (p : Val)
    (hp : p ∈ stores e m a) : Within a.out 8 p := by
  unfold stores at hp
  split at hp
  · exact withinVisible ent.balance.2.2.2.2.2.2.2.1 hp
  · cases hp

def combined (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (xs ys : Trace) :=
  firstTrace e l ++ (xs ++ tailTrace e l m a ys)

theorem lengthBound (e : Contract.Env) (m : Memory) (a : Args) (l : Site)
    (xs ys : Trace) (le : xs.length ≤ BaseReward.stepBound m a.toArgs) (bound : ys.length ≤ 652) :
    (combined e m a l xs ys).length ≤ stepBound m a := by
  unfold combined stepBound tailTrace
  cases hk : l.k <;> split <;> simp only [rootPart,lookupTrace,hk,Bool.false_eq_true,↓reduceIte,firstTrace,branchTrace,rootTrace,calcTrace,storeTrace,lastTrace,
    List.length_append,List.length_cons,List.length_nil] <;> omega

structure Observed (e viewer : Contract.Env) (m : Memory) (a : Args) (l : Site)
    (f : Cpu) (tr : Trace) : Prop where
  part : Chunk e viewer e.cpu f tr (BaseReward.calleeReads viewer m (feed e a l) ++ tailReads viewer m a) (stores viewer m a)
    ([firstName l] ++ (helperCalls l m a ++ rootCalls l m a))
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
    · simpa only [tr,reads,combined,List.nil_append,List.cons_append,List.append_nil]
        using pre.chunk.join (inv.part.join done'.part)
    unfold tr combined control
    rw [List.map_append,List.map_append,inv.pcs]
    unfold tailTrace tailPCs
    split
    next ok =>
      unfold rootPart
      split
      next old => simp only [List.map_append,done'.path ok old]
      next => simp only [List.map_append,List.map_nil]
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
    simp only [firstName,helperCalls,rootCalls,extra,BaseReward.rootCalls] at hc
    change c ∈ spec.callees
    cases hk : l.k <;> simp [hk,spec,GetBaseRewardPerIncrement.spec,GetTotalActiveBalance.spec] at hc ⊢ <;> grind
  · have hb := stackUse_le_of_all e (obs e.cpu tr) e.bound o.part.bound
    with_reducible
      simp only [project,spec,GetTotalActiveBalance.stackBytes]
      unfold obs at hb
      rw [h.bound,low,h.fork,early] at hb
      by_cases old : a.fork = .phase0 <;> simp only [old,decide_true,decide_false,
        Bool.false_eq_true,↓reduceIte] at hb ⊢ <;> exact hb

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨v,l,h⟩ : Valid e m a ∧ ∃ l, Layout e a l := adm
  obtain ⟨f,tr,o,ret,ok⟩ := evaluate h v ent
  refine ⟨⟨f,project e f tr,tr,o.part.run,o.closed,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,closed,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique other closed o.part.run o.closed
  exact ⟨ok,ret⟩

end Lantern.Proofs.X86_64.ValidatorReward
