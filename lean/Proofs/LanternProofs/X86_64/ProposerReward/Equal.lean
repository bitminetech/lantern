import LanternProofs.X86_64.ProposerReward.Return

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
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

open ValidatorReward (lookupReads tailReads rootCalls helperCalls extra)
open GetBaseReward (locationEq location_read location_fit offset_read)
open GetTotalActiveBalance (validatorsOffset)
open BaseReward (withinVisible)

def stepBound (m : Memory) (a : Args) : Nat := 15 + ValidatorReward.stepBound m a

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


def control (e : Contract.Env) (m : Memory) (a : Args) (l : Site) :=
  (firstTrace e l).map Prod.fst ++ (inner e m a l ++ (tailTrace e l m a).map Prod.fst)

theorem checkReads (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (p : Val) (hp : p ∈ reads e m a) : readable m a p := by
  rcases List.mem_append.mp hp with helper|tail
  · exact .inl (BaseReward.readsValid e m _ (feedEntry h v ent) p helper)
  unfold tailReads at tail
  split at tail
  · rcases List.mem_append.mp tail with start|eff
    · rcases List.mem_append.mp start with ix|off
      · exact .inr (withinVisible ent.base.fits ix)
      · have ft : Fits (a.state+validatorsOffset a.preset) 8 := by
          have le : validatorsOffset a.preset+8 ≤ GetTotalActiveBalance.beaconStateMinBytes a.preset :=
            by cases a.preset <;> decide
          have sz := ent.base.balance.2.1
          unfold Fits at *;omega
        exact offset_read p (withinVisible ft off)
    · exact location_read ent.base p (withinVisible (location_fit ent.base) eff)
  · cases tail

theorem checkWrites (ent : Entry m a) (p : Val)
    (hp : p ∈ stores e m a) : Within a.out 8 p := by
  unfold stores at hp
  split at hp
  · exact withinVisible ent.base.balance.2.2.2.2.2.2.2.1 hp
  · cases hp

structure Observed (e : Contract.Env) (m : Memory) (a : Args) (l : Site)
    (f : Cpu) (tr : Trace) : Prop where
  part : Chunk e e e.cpu f tr (reads e m a) (stores e m a) ([firstName] ++ names m a l)
  closed : closes 0 tr = true
  pcs : tr.map Prod.fst = control e m a l
  len : tr.length ≤ stepBound m a

set_option linter.constructorNameAsVariable false
theorem evaluate (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ f tr, Observed e m a l f tr ∧ Returned e f ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) := by
  obtain ⟨s,pre⟩ := beginCall (viewer:=e) h v (fun _ st => st)
  obtain ⟨t,xs,inv⟩ := invoke h v ent pre
  obtain ⟨f,done'⟩ := complete h v ent inv.post
  let tr := firstTrace e l ++ (xs ++ tailTrace e l m a)
  have o : Observed e m a l f tr := by
    refine ⟨?_,fullClose e l m a inv.closed,?_,?_⟩
    · simpa only [tr,List.nil_append,List.cons_append,List.append_nil]
        using pre.chunk.join (inv.part.join done'.part)
    · rw [control,← inv.pcs]
      unfold tr
      rw [List.map_append,List.map_append]
    · have len := inv.len
      unfold tr stepBound tailTrace
      split <;> simp only [List.length_append,firstTrace,branchTrace,calcTrace,storeTrace,lastTrace,
        List.length_cons,List.length_nil] <;> omega
  have ret := done'.ret
  have stable := done'.stable
  have value := done'.result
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
    change c ∈ spec.callees
    simp only [names,firstName,ValidatorReward.firstName,helperCalls,rootCalls,extra,ite_eq_left h.fork] at hc
    unfold spec GetBaseRewardPerIncrement.spec GetTotalActiveBalance.spec
    split at hc <;> simp at hc ⊢ <;> grind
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

end Lantern.Proofs.X86_64.ProposerReward
