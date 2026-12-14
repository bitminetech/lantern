import LanternProofs.ARM64.lantern_api_builder_status.Witness

noncomputable section

namespace Lantern.Proofs.ARM64.lantern_api_builder_status

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false

private theorem allowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e w (events e a)) :
    if w then writable m a p else readable m a p := by
  obtain ⟨raw, _⟩ := List.mem_filter.mp hp
  obtain ⟨d, hd, hdp⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, same⟩ := List.mem_filter.mp hd
  obtain ⟨event, hev, hde⟩ := List.mem_flatMap.mp hd
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hev
  have kind : d.write = w := beq_iff_eq.mp same
  unfold atOffset at hde
  change d ∈ (match 4 * i with
    | 0 => [DataAccess.mk false (addr (a.builder + withdrawableOffset)) 8]
    | 4 => [DataAccess.mk false (addr (a.builder + depositOffset)) 8]
    | 8 => [DataAccess.mk false (addr a.epoch) 8]
    | 32 => [DataAccess.mk true (addr a.out) 8]
    | _ => []) at hde
  split at hde
  · have val := List.mem_singleton.mp hde
    subst d
    rw [← kind]
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdp
    exact readBuilderWord he (off := withdrawableOffset) (by decide) (List.mem_range.mp hj)
  · have val := List.mem_singleton.mp hde
    subst d
    rw [← kind]
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdp
    exact readBuilderWord he (off := depositOffset) (by decide) (List.mem_range.mp hj)
  · have val := List.mem_singleton.mp hde
    subst d
    rw [← kind]
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdp
    exact readEpochWord he (List.mem_range.mp hj)
  · have val := List.mem_singleton.mp hde
    subst d
    rw [← kind]
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdp
    exact writeOutputWord he (List.mem_range.mp hj)
  · exact (List.not_mem_nil hde).elim

private theorem noCalls (e : Env) (a : Args) : calls e (events e a) = [] := by
  simp only [calls, events, List.filterMap_map]
  simp [atOffset]

private theorem noStack (e : Env) (a : Args) : stackUse e (events e a) = 0 := by
  unfold stackUse events
  rw [List.map_map]
  have mapped (xs : List Nat) :
      xs.map ((fun ev : Event => (e.state.sp - Event.low ev).toNat) ∘ (fun i => atOffset e a (4 * i))) =
        xs.map (fun _ => 0) := by
    apply List.map_congr_left
    intro i _
    change (e.state.sp - e.state.sp).toNat = 0
    rw [BitVec.sub_self]
    rfl
  rw [mapped]
  decide

private theorem deterministic {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_ha : admitted e m a)
    (c : Completed e m a) {f : State} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = c.final ∧ run = project e c.final (events e a) := by
  obtain ⟨tr, w, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := DWalk.unique w c.walked
  exact ⟨rfl, rfl⟩

private theorem projectedResult {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (c : Completed e m a) : result m a (c.final.readReg64 (r 0)).toNat c.final.mem.read8 := by
  rw [result, c.status, c.after]
  refine ⟨rfl, output_fits _ _, ?_⟩
  rw [readLE_write64 _ _ _ he.outFits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (output_fits _ _)]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execute e m a he ha
  refine ⟨⟨c.final, project e c.final (events e a), ⟨_, c.walked, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨rfl, rfl⟩ := deterministic ha c hx
  refine ⟨⟨projectedResult he c, fun p hp => Or.inl (allowed he true p hp),
    fun p hp => Or.inl (allowed he false p hp), ?_, fun _ _ h => h.elim, fun _ => rfl,
    ?_, ?_, by change 11 ≤ 11; exact Nat.le_refl _, rfl⟩, c.abi⟩
  · intro p outside _ _
    change c.final.mem.read8 p = m p
    rw [c.after, ← ha.2.memory p]
    exact read8_write64_outside _ _ he.outFits _ p outside
  · intro name h
    change name ∈ calls e (events e a) at h
    rw [noCalls] at h
    exact (List.not_mem_nil h).elim
  · change stackUse e (events e a) ≤ 0
    exact Nat.le_of_eq (noStack e a)

theorem eventsEq {e₁ e₂ : Env} (a : Args) (pub : SamePublic e₁ e₂) :
    events e₁ a = events e₂ a := by
  obtain ⟨hb, _, _, _, _, hsp, _⟩ := pub
  simp only [events, atOffset, hb, hsp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub _ hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic ha₁ c₁ hx₁
  obtain ⟨_, rfl⟩ := deterministic ha₂ c₂ hx₂
  have matchEvents := eventsEq a pub
  obtain ⟨hb, ht, _, hs, _, hsp, _⟩ := pub
  have data (w : Bool) : dataBytes e₁ w (events e₁ a) = dataBytes e₂ w (events e₂ a) := by
    rw [matchEvents]
    simp only [dataBytes, image, stack, hb, ht, hs, hsp]
  exact ⟨data false, data true, (noCalls e₁ a).trans (noCalls e₂ a).symm, rfl,
    congrArg List.length matchEvents⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ pcs = tr.map Event.pc

theorem controlTrace : ApiBuilderStatus.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub _ hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨tr₁, w₁, rfl⟩ := hx₁
  obtain ⟨tr₂, w₂, rfl⟩ := hx₂
  rw [(DWalk.unique w₁ c₁.walked).2, (DWalk.unique w₂ c₂.walked).2, eventsEq a pub]

end Lantern.Proofs.ARM64.lantern_api_builder_status

namespace Lantern.ARM64.lantern_api_builder_status

abbrev machine := Lantern.Proofs.ARM64.lantern_api_builder_status.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_api_builder_status.stepBound

theorem equal : Lantern.Reference.ApiBuilderStatus.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_api_builder_status.equal

theorem publicTrace : Lantern.Reference.ApiBuilderStatus.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_api_builder_status.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ApiBuilderStatus.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_api_builder_status.nonVacuity

theorem controlTrace : Lantern.Reference.ApiBuilderStatus.ControlTrace machine Lantern.Proofs.ARM64.lantern_api_builder_status.controlExecution :=
  Lantern.Proofs.ARM64.lantern_api_builder_status.controlTrace

end Lantern.ARM64.lantern_api_builder_status
