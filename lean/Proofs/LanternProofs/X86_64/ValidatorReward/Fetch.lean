import LanternProofs.X86_64.ValidatorReward.Frame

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


theorem childImage (e : Contract.Env) (l : Site) (s t : Cpu) (i : Instr)
    (hit : (child e l s).fetch t = some i) : images l.toSite t.rip := by
    change lantern_get_total_active_balance.combinedFetch _ _ _ _ _ _ _ = _ at hit
    unfold lantern_get_total_active_balance.combinedFetch at hit
    split at hit
    next j hj =>
      left
      unfold fetchAt at hj
      dsimp only at hj
      split at hj
      next ins heq =>
        have lt := lantern_get_total_active_balance.instrAt_lt heq
        rw [lantern_get_total_active_balance.linkedBytes_size] at lt
        exact lt
      next => contradiction
    next => exact Or.inr (lantern_get_total_active_balance.c1Fetch_off_lt hit)

theorem rootImage (e : Contract.Env) (l : Site) (s t : Cpu) (i : Instr)
    (hit : (rootEnv e l s).fetch t = some i) : (t.rip - l.root).toNat < 71 := by
    apply Classical.byContradiction
    intro high
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp high)
    change fetchAt rootBytes lantern_integer_squareroot.instrAt l.root t = _ at hit
    unfold fetchAt at hit
    dsimp only at hit
    rw [hu] at hit
    simp [lantern_integer_squareroot.instrAt] at hit

def rest (e : Contract.Env) (l : Site) (t : Cpu) :=
  match (rootEnv e l e.cpu).fetch t with
  | some i => some i
  | none => (child e l e.cpu).fetch t

theorem restImage (e : Contract.Env) (l : Site) (t : Cpu) (i : Instr)
    (hit : rest e l t = some i) : (t.rip - l.root).toNat < 71 ∨ images l.toSite t.rip := by
  unfold rest at hit
  split at hit
  next j hj => exact .inl (rootImage e l _ _ _ hj)
  next => exact .inr (childImage e l e.cpu _ _ hit)

theorem miss (h : Layout e a l) (t : Cpu) (absent : ¬Contract.code e t.rip) :
    e.fetch t = if l.k then rest e l t else (incEnv e l e.cpu).fetch t := by
  rw [h.code]
  unfold fetch
  have no : fetchAt (linkedBytes l.k l.preset (disp e l) (rootDisp e l)) (instrAt l.k l.preset (disp e l) (rootDisp e l)) e.base t = none := by
    unfold fetchAt
    dsimp only
    split
    next ins got =>
      have lt := instrAt_lt got
      exact (absent (by unfold Contract.code; rw [h.text]; exact lt)).elim
    next => rfl

  rw [no];rfl

theorem subFetch (h : Layout e a l) (old : l.k = true) (s t : Cpu) (i : Instr)
    (hit : (child e l s).fetch t = some i) : e.fetch t = some i := by
  have inside := childImage e l s t i hit
  rw [miss h t (fun cp => h.disjoint _ cp inside),ite_eq_left old]
  unfold rest
  split
  next j hj => exact ((h.rootApart _ (rootImage e l _ _ _ hj)).2 inside).elim
  next => exact hit

theorem rootFetch (h : Layout e a l) (old : l.k = true) (s t : Cpu) (i : Instr)
    (hit : (rootEnv e l s).fetch t = some i) : e.fetch t = some i := by
  rw [miss h t (h.rootApart _ (rootImage e l s t i hit)).1,ite_eq_left old]
  change (rootEnv e l e.cpu).fetch t = _ at hit
  unfold rest
  rw [hit]

theorem incFetch (h : Layout e a l) (late : l.k = false) (s t : Cpu) (i : Instr)
    (hit : (incEnv e l s).fetch t = some i) : e.fetch t = some i := by
  have absent : ¬Contract.code e t.rip := by
    change (match fetchAt (incBytes l)
      (BaseReward.instrAt (l.callee - (l.inc + 18#64)) (l.root - (l.inc + 38#64))) l.inc t with
      | some j => some j
      | none => rest e l t) = some i at hit
    split at hit
    next j hj =>
      apply (h.incApart late _ ?_).1
      unfold fetchAt at hj
      dsimp only at hj
      split at hj
      next k hk => exact BaseReward.instrAt_lt hk
      next => contradiction
    next =>
      rcases restImage _ _ _ _ hit with root|inner
      · exact (h.rootApart _ root).1
      · exact fun cp => h.disjoint _ cp inner
  rw [miss h t absent,late];exact hit

end Lantern.Proofs.X86_64.ValidatorReward
