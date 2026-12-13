import LanternProofs.ARM64.lantern_is_merge_transition_complete.Scope

/-! Section 8 obligations for the actual relocated Bellatrix ARM64 body. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := Admit
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ f.status = .Running ∧
    lantern_all_zero.floatingState f = lantern_all_zero.floatingState e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 2754

theorem rawAccess {e m a f ev} (he : Entry m a) (ha : Admit e m a)
    (hw : DWalk e.prog e.mkEvent 0 e.state f ev) :
    ∀ ac ∈ ev.flatMap Event.accesses, AccessOk e m a ac := by
  obtain ⟨_, _, h⟩ := execution he ha
  rw [(DWalk.unique hw h.walked).2, h.trace]
  exact (traceOk he ha).2

theorem equal : IsMergeTransitionComplete.spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨f, ev, h⟩ := execution he ha
  refine ⟨⟨f, project e f ev, ev, h.walked, rfl⟩, ?_⟩
  intro g run hg
  change Exec e g run at hg
  obtain ⟨tr, hw, rfl⟩ := hg
  obtain ⟨hg', htr⟩ := DWalk.unique hw h.walked
  subst g
  subst tr
  have hk : TraceOk e m a ev := by rw [h.trace]; exact traceOk he ha
  have hdata (write : Bool) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e write ev) :
      if write then writable m a p else readable m a p ∧ isPublic m a p := by
    unfold dataBytes at hp
    obtain ⟨hin, hskip⟩ := List.mem_filter.mp hp
    obtain ⟨d, hds, hdp⟩ := List.mem_flatMap.mp hin
    obtain ⟨hd, hdw⟩ := List.mem_filter.mp hds
    have hn : ¬stack e p := by
      intro h
      simp [h] at hskip
    have dw : d.write = write := beq_iff_eq.mp hdw
    simpa only [dw] using (hk.2 d hd p hdp).resolve_left hn
  have hflag : flag m a < 2^64 := by unfold flag; split <;> decide
  have hresult : IsMergeTransitionComplete.spec.result m a (project e f ev).status f.mem.read8 := by
    refine ⟨by change (f.readReg64 (.gpr 0#5)).toNat = _; rw [h.status]; rfl, hflag, ?_⟩
    have hh := congrArg BitVec.toNat h.output
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hflag] at hh
    exact hh
  refine ⟨⟨hresult, ?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, h.steps, rfl⟩,
    h.returned, h.walked.alive, h.floating⟩
  · exact fun p hp => .inl (hdata true p hp)
  · exact fun p hp => .inl (hdata false p hp).1
  · exact fun p hw _ hk => h.memory p hk hw
  · intro hn
    exact (hn hresult.1).elim
  · intro c hc
    change c ∈ calls e ev at hc
    obtain ⟨x, hx, hname⟩ := List.mem_filterMap.mp hc
    rcases (hk.1 x hx).2 with hnone | hsome
    · simp [hnone] at hname
    · simpa [hsome, ha.matching.callLabel, IsMergeTransitionComplete.spec] using hname.symm
  · change stackUse e ev ≤ 128
    apply stackUse_le_of_all
    intro x hx
    rcases (hk.1 x hx).1 with h₀ | h₁
    · rw [h₀, BitVec.sub_self]
      decide
    · rw [h₁, ← initialFrameAddress ha]
      have he : e.state.sp - (e.state.sp + (-128#64)) = 128#64 := by bv_omega
      rw [he]
      decide

private theorem filterMapEq {α β : Type} (f g : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh : ∀ y ∈ xs, f y = g y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.filterMap_cons, h x (List.mem_cons_self ..), ih hh]

theorem publicTrace : IsMergeTransitionComplete.spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm ex₁ ex₂
  change Env at e₁ e₂
  change Exec e₁ f₁ r₁ at ex₁
  change Exec e₂ f₂ r₂ at ex₂
  obtain ⟨ev₁, h₁, rfl⟩ := ex₁
  obtain ⟨ev₂, h₂, rfl⟩ := ex₂
  have hev := orderedEvents he₁ he₂ ha₁ ha₂ hpub hm h₁ h₂
  obtain ⟨hb, ht, _, hsize, _, hsp, _⟩ := hpub
  have hdata (w : Bool) : dataBytes e₁ w ev₁ = dataBytes e₂ w ev₂ := by
    rw [hev]
    have hs : (fun q => !decide (stack e₁ q) && !decide (image e₁ q)) =
        (fun q => !decide (stack e₂ q) && !decide (image e₂ q)) := by
      funext q
      simp [stack, image, hb, ht, hsize, hsp]
    unfold dataBytes
    rw [hs]
  have hc : calls e₁ ev₁ = calls e₂ ev₂ := by
    have hs := (traceOk he₁ ha₁).1
    obtain ⟨_, _, h⟩ := execution he₁ ha₁
    rw [← h.trace, ← (DWalk.unique h₁ h.walked).2] at hs
    rw [← hev]
    have hsame (ev : Event) (hmem : ev ∈ ev₁) :
        ev.target.map e₁.calleeName = ev.target.map e₂.calleeName := by
      rcases (hs ev hmem).2 with hn | ho
      · simp [hn]
      · have hoc : e₂.calleeName e₁.base = "lantern_all_zero" := hb.symm ▸ ha₂.matching.callLabel
        rw [ho, Option.map_some, Option.map_some, ha₁.matching.callLabel, hoc]
    exact filterMapEq _ _ _ hsame
  exact ⟨hdata false, hdata true, hc, rfl, by simp only [project, hev]⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ ev, DWalk e.prog e.mkEvent 0 e.state f ev ∧ pcs = ev.map Event.pc

def ControlTrace : Prop :=
  ∀ e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂,
    Entry m₁ a → Entry m₂ a → Admit e₁ m₁ a → Admit e₂ m₂ a → SamePublic e₁ e₂ →
    SamePublicBytes m₁ m₂ a → controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm h₁ h₂
  obtain ⟨ev₁, h₁, rfl⟩ := h₁
  obtain ⟨ev₂, h₂, rfl⟩ := h₂
  rw [orderedEvents he₁ he₂ ha₁ ha₂ hp hm h₁ h₂]

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete
