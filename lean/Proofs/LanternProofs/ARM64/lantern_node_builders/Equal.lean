import LanternProofs.ARM64.lantern_node_builders.Replay

namespace Lantern.Proofs.ARM64.lantern_node_builders

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeBuilders
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

private theorem ranges {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    (i : Nat) (d : DataAccess) (hd : d ∈ accesses a i) (x : Lantern.Reference.Address)
    (hx : x ∈ d.addresses) : if d.write then writable m a x else readable m a x := by
  by_cases h : hasBuilders a.fork = true
  · simp only [accesses, h, ite_true] at hd
    split at hd
    · have e := List.mem_singleton.mp hd
      subst d
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact readsAllow he h (off := 0) (by decide) (List.mem_range.mp hj)
    · split at hd
      · have e := List.mem_singleton.mp hd
        subst d
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact readsAllow he h (off := 8) (by decide) (List.mem_range.mp hj)
      · split at hd
        · simp only [writePair, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
            exact writesAllow he (off := 0) (by decide) (List.mem_range.mp hj)
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
            exact writesAllow he (off := 8) (by decide) (List.mem_range.mp hj)
        · split at hd
          · have e := List.mem_singleton.mp hd
            subst d
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
            exact writesAllow he (off := 16) (by decide) (List.mem_range.mp hj)
          · exact (List.not_mem_nil hd).elim
  · simp [accesses, h] at hd

private theorem allowed {e : Env} {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    (w : Bool) (x : Lantern.Reference.Address) (hx : x ∈ dataBytes e w (events e a)) :
    if w then writable m a x else readable m a x := by
  obtain ⟨raw, _⟩ := List.mem_filter.mp hx
  obtain ⟨d, hd, hdx⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, same⟩ := List.mem_filter.mp hd
  obtain ⟨ev, hev, hde⟩ := List.mem_flatMap.mp hd
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hev
  have kind : d.write = w := beq_iff_eq.mp same
  simpa only [kind] using ranges he i d hde x hdx

private theorem noCalls (e : Env) (a : Args) : calls e (events e a) = [] := by
  simp only [calls, events, List.filterMap_map]
  simp [atIndex]

private theorem noStack (e : Env) (a : Args) : stackUse e (events e a) = 0 := by
  unfold stackUse events
  rw [List.map_map]
  have mapped (xs : List Nat) :
      xs.map ((fun ev : Event => (e.state.sp - ev.low).toNat) ∘ fun i => atIndex e i (accesses a i)) =
        xs.map (fun _ => 0) := by
    apply List.map_congr_left
    intro i _
    change (e.state.sp - e.state.sp).toNat = 0
    rw [BitVec.sub_self]
    rfl
  rw [mapped]
  induction (List.range (words a.preset a.fork).size) with
  | nil => rfl
  | cons _ tail ih => exact ih

private theorem steps (e : Env) (a : Args) (m : Lantern.Reference.Memory) :
    (events e a).length = stepBound m a := by simp [events, stepBound]

private theorem deterministic {e : Env} {a : Args} {m : Lantern.Reference.Memory} (c : Complete e m a)
    {f : State} {run : Lantern.Contract.Run} (ex : Exec e f run) :
    f = c.final ∧ run = project e c.final (events e a) := by
  obtain ⟨trail, walk, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique walk c.walked
  exact ⟨rfl, rfl⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execution e m a he ha
  refine ⟨⟨c.final, project e c.final (events e a), ⟨events e a, c.walked, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨rfl, rfl⟩ := deterministic c hex
  refine ⟨⟨c.output, ?_, ?_, fun x hx _ _ => c.unchanged x hx, ?_, fun _ => rfl,
    ?_, ?_, ?_, rfl⟩, c.abi⟩
  · exact fun x hx => Or.inl (allowed he true x hx)
  · exact fun x hx => Or.inl (allowed he false x hx)
  · intro _ x hx
    apply c.unchanged
    have h := he.apart
    unfold Apart at h
    change Within a.state a.stateBytes x at hx
    unfold Within at hx
    unfold writable Within
    omega
  · intro called hc
    change called ∈ calls e (events e a) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (events e a) ≤ 0
    exact Nat.le_of_eq (noStack e a)
  · exact Nat.le_of_eq (steps e a m)

private theorem eventsEq {e₁ e₂ : Env} (a : Args) (pub : SamePublic e₁ e₂) :
    events e₁ a = events e₂ a := by
  obtain ⟨hb, _, _, _, _, hs, _⟩ := pub
  simp only [events, atIndex, hb, hs]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub _ ex₁ ex₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic c₁ ex₁
  obtain ⟨_, rfl⟩ := deterministic c₂ ex₂
  have eventsMatch := eventsEq a pub
  obtain ⟨hb, ht, _, hs, _, hsp, _⟩ := pub
  have data (w : Bool) : dataBytes e₁ w (events e₁ a) = dataBytes e₂ w (events e₂ a) := by
    rw [eventsMatch]
    simp only [dataBytes, image, stack, hb, ht, hs, hsp]
  exact ⟨data false, data true, (noCalls e₁ a).trans (noCalls e₂ a).symm, rfl,
    congrArg List.length eventsMatch⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trail, DWalk e.prog e.mkEvent 0 e.state f trail ∧ pcs = trail.map Event.pc

theorem controlTrace : NodeBuilders.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub _ ex₁ ex₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨e₁s, ex₁, rfl⟩ := ex₁
  obtain ⟨e₂s, ex₂, rfl⟩ := ex₂
  rw [(DWalk.unique ex₁ c₁.walked).2, (DWalk.unique ex₂ c₂.walked).2, eventsEq a pub]

end Lantern.Proofs.ARM64.lantern_node_builders
