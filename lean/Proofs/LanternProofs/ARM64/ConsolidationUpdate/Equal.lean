import LanternProofs.ARM64.ConsolidationUpdate.Run
import LanternProofs.ARM64.ConsolidationUpdate.ChildSafe

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


variable {l : Site} {tr : List Event}

theorem tailSafe (ha : admitted e m a) (he : Entry .consolidation m a) :
    Safe e a (tailLog e m a) := by
  have backSafe : Safe e a (back e) := by
    apply localSafe ha
    · simp [back,ev,endEvent]
    · intro d hd
      simp [back,ev,endEvent,slots] at hd
      rcases hd with rfl|rfl
      · exact onStack ha false 0 (by decide)
      · exact onStack ha false 8 (by decide)
    · simp [back,ev,endEvent,calls]
  have gateSafe : Safe e a (gateLog e m a) := by
    unfold gateLog
    split
    · apply localSafe ha <;> simp [ev,calls]
    · apply localSafe ha
      · simp [ev]
      · intro d hd
        simp [ev,slots] at hd
        rcases hd with rfl|rfl
        · exact onStack ha false 32 (by decide)
        · exact onStack ha false 40 (by decide)
      · simp [ev,calls]
  have out := outputSafe ha he
  unfold tailLog
  apply gateSafe.join
  split
  · exact backSafe
  apply Safe.join _ ((quietSafe ha 46).join backSafe)
  split
  · unfold updateLog
    apply ((loadSafe ha he).join (calcSafe ha _)).join
    split
    · exact out.2
    · exact out.1
  · exact out.2

theorem steps (ha : admitted e m a) (he : Entry .consolidation m a)
    (h : Call e m a s) (w : Ran e a l s t tr) :
    (trace e m a tr).length ≤ stepBound m a := by
  have mathBound : (calcLog e (x m a)).length ≤ 18 := by
    unfold calcLog;split_ifs <;> simp
  have last : (match (x m a).evaluate with | .error _ => badLog e a | .ok _ => okLog e a).length ≤ 4 := by
    split <;> simp [okLog,badLog]
  have update : (updateLog e m a).length ≤ 32 := by
    rw [updateLog,List.length_append,List.length_append]
    have : (queueLog e a).length = 10 := rfl
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_of_eq this) mathBound) last
  have tail : (tailLog e m a).length ≤ 39 := by
    have gate : (gateLog e m a).length ≤ 4 := by unfold gateLog;split <;> simp
    have hback : (back e).length = 2 := rfl
    have ret : (returnLog e).length = 3 := rfl
    have bad : (badLog e a).length = 2 := rfl
    unfold tailLog
    split_ifs <;> simp only [List.length_append] <;> omega
  have pre : (before e a).length = 8 := rfl
  have child := childSteps ha he h w
  rw [trace,List.length_append,List.length_append,stepBound]
  omega

def machine : Machine Args where
  Env := Contract.Env
  Final := State
  admissible e m a := admitted e m a ∧ ∃ l, Layout e a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout e a l) → (∃ l, Layout d a l) →
      ∃ l, Layout e a l ∧ Layout d a l

set_option linter.constructorNameAsVariable false in
theorem rolled {b : Reference.Memory} {st : Nat} (res : result .consolidation m a st b)
    (bad : st ≠ 0) : ∀ q, Within a.state a.stateBytes q → b q = m q := by
  unfold result at res
  split at res
  · exact res.2.2.2
  · exact (bad res.1).elim

set_option maxHeartbeats 680000 in
set_option linter.constructorNameAsVariable false in
theorem equal : (spec .consolidation).Equal .arm64 stepBound machine := by
  intro e m a he adm
  change Entry .consolidation m a at he
  obtain ⟨ha,l,hl⟩ : admitted e m a ∧ ∃ l, Layout e a l := adm
  obtain ⟨s,t,tr,f,h,w,d⟩ := run ha he hl
  have safe := ((beforeSafe ha).join (childSafe ha he hl h w)).join (tailSafe ha he)
  refine ⟨⟨f,Contract.project e f (trace e m a tr),trace e m a tr,d.walk,rfl⟩,?_⟩
  intro g r ex
  change State at g
  obtain ⟨xs,walk,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique walk d.walk
  refine ⟨?_,d.ret⟩
  refine {
    result := ?_
    writes := fun p hp => .inl (safe.access true p hp)
    reads := ?_
    unchanged := fun p nw _ ns => d.frame p nw ns
    rollback := ?_
    noFailedEffects := fun _ => rfl
    calls := safe.names
    stack := ?_
    steps := steps ha he h w
    effects := rfl }
  · dsimp only [spec,Contract.project]
    rw [show (g.readReg64 (argReg 0)).toNat = (get g 0).toNat from rfl]
    with_reducible exact d.result
  · intro p hp
    exact Or.imp id Or.inl (safe.access false p hp)
  · dsimp only [spec,Contract.project]
    rw [show (g.readReg64 (argReg 0)).toNat = (get g 0).toNat from rfl]
    with_reducible exact rolled (m:=m) (a:=a) (st:=(get g 0).toNat) (b:=(show State from g).mem.read8) d.result
  · exact Nat.le_trans (stackUse_le_of_all e (trace e m a tr) 224 safe.low) (by change 224 ≤ 352;decide)

end Lantern.Proofs.ARM64.ConsolidationUpdate
