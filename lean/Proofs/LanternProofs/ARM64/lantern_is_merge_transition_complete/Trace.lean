import LanternProofs.ARM64.lantern_is_merge_transition_complete.Execution

/-! Exact public observations of the linked ARM64 machine. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem traceCongr {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hb : e₁.base = e₂.base) (hsp : e₁.state.sp = e₂.state.sp)
    (hm : SamePublicBytes m₁ m₂ a) : fullTrace e₁ m₁ a = fullTrace e₂ m₂ a := by
  have hs : frameBase e₁ = frameBase e₂ := congrArg (fun x : BitVec 64 => x.toNat - 128) hsp
  have hrow (o : Nat) (ac : List DataAccess) (c : Option (BitVec 64)) :
      row e₁ o ac c = row e₂ o ac c := by simp [row, wrapperPC, hs, hb]
  have hheader := headerBase_public he hm
  have hscan (sc : Scan) : scanTrace e₁ m₁ a sc = scanTrace e₂ m₂ a sc := by
    have hargs : callArgs e₁ m₁ a sc = callArgs e₂ m₂ a sc := by
      simp [callArgs, Scan.base, lenSlot, flagSlot, hheader, hs]
    have hleaf := lantern_all_zero.eventsCongr
      (e₁ := leafEnv e₁ (e₁.state.writeReg64 .sp (addr (frameBase e₁))))
      (e₂ := leafEnv e₂ (e₂.state.writeReg64 .sp (addr (frameBase e₂))))
      hb (show addr (frameBase e₁) = addr (frameBase e₂) by rw [hs])
      (callArgs e₂ m₂ a sc) sc.length
    simp only [scanTrace]
    rw [hargs, hleaf]
    simp only [setupTrace, hrow, lenSlot, flagSlot, hs, hb]
  have hsave (n : Nat) : saveTrace e₁ n = saveTrace e₂ n := by
    induction n with
    | zero => simp [saveTrace, reserveEvent, wrapperPC, hb, hsp, hs, hrow]
    | succ n ih => simp [saveTrace, saveRow, ih, hs, hrow]
  have hoff (p : Preset) : offsetTrace e₁ p = offsetTrace e₂ p := by cases p <;> simp [offsetTrace, hrow]
  have hrest (n : Nat) : restoreTrace e₁ a.preset n = restoreTrace e₂ a.preset n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [restoreTrace, restoreRow, ih, hs, hrow]
  unfold fullTrace entryTrace spillTrace finishTrace returnTrace headerTrace coreTrace lastScansTrace extraTrace gateTrace
  have h₁ := Scan.zeroPublic .packed he hm
  have h₂ := Scan.zeroPublic .words he hm
  have h₃ := Scan.zeroPublic .feeAndHash he hm
  have pair (P Q : Prop) (h : P ↔ Q) : (P ∧ Q) ∨ (¬P ∧ ¬Q) := by
    classical
    by_cases hp : P
    · exact .inl ⟨hp, h.mp hp⟩
    · exact .inr ⟨hp, fun hq => hp (h.mpr hq)⟩
  rcases pair _ _ h₁ with ⟨b₁, b₁'⟩ | ⟨b₁, b₁'⟩ <;>
    rcases pair _ _ h₂ with ⟨b₂, b₂'⟩ | ⟨b₂, b₂'⟩ <;>
    rcases pair _ _ h₃ with ⟨b₃, b₃'⟩ | ⟨b₃, b₃'⟩ <;>
    simp only [hscan, hoff, hsave, hrest, outSlot, hs, hrow, hheader, extraCount_public he hm,
      wrapperPC, hb, hsp, b₁, b₁', b₂, b₂', b₃, b₃', ite_true, ite_false]

theorem orderedEvents {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    {f₁ f₂ : State} {ev₁ ev₂ : List Event} (he₁ : Entry m₁ a) (he₂ : Entry m₂ a)
    (ha₁ : Admit e₁ m₁ a) (ha₂ : Admit e₂ m₂ a) (hp : SamePublic e₁ e₂)
    (hm : SamePublicBytes m₁ m₂ a)
    (h₁ : DWalk e₁.prog e₁.mkEvent 0 e₁.state f₁ ev₁)
    (h₂ : DWalk e₂.prog e₂.mkEvent 0 e₂.state f₂ ev₂) : ev₁ = ev₂ := by
  obtain ⟨_, _, ex₁⟩ := execution he₁ ha₁
  obtain ⟨_, _, ex₂⟩ := execution he₂ ha₂
  obtain ⟨hb, _, _, _, _, hsp, _⟩ := hp
  rw [(DWalk.unique h₁ ex₁.walked).2, (DWalk.unique h₂ ex₂.walked).2, ex₁.trace, ex₂.trace]
  exact traceCongr he₁ hb hsp hm

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete
