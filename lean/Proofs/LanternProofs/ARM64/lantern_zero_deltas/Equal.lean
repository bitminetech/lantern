import LanternProofs.ARM64.lantern_zero_deltas.TraceSafety
import LanternProofs.ARM64.lantern_zero_deltas.Evaluate
import LanternProofs.ARM64.lantern_zero_deltas.Witness

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

theorem safeDataBytes (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    {evs : List Event} (hs : TraceSafe e m a c evs) (w : Bool) (p : Lantern.Reference.Address)
    (hp : p ∈ dataBytes e w evs) : if w then writable m a p else readable m a p := by
  unfold dataBytes at hp
  simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true'] at hp
  obtain ⟨⟨da, ⟨⟨ev, hev, hd⟩, hw⟩, hp⟩, hn, _⟩ := hp
  have hw' : da.write = w := of_decide_eq_true (by simpa using hw)
  have hn' : ¬stack e p := by simpa using hn
  simpa only [← hw'] using ((hs ev hev).2.2 da hd p hp).resolve_left hn'

theorem safeCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (hm : Match e c) {evs : List Event} (hs : TraceSafe e m a c evs) (name : String)
    (hname : name ∈ calls e evs) : name = "lantern_zero" := by
  obtain ⟨ev, hev, htarget⟩ := List.mem_filterMap.mp hname
  rcases (hs ev hev).2.1 with h | h
  · simp [h] at htarget
  · simpa [h, hm.calleeName, eq_comm] using htarget

theorem foldMaxBound (xs : List Nat) (acc : Nat) (ha : acc ≤ 32)
    (hx : ∀ x ∈ xs, x ≤ 32) : xs.foldl max acc ≤ 32 := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
      exact ih (max acc x) (max_le ha (hx x (List.mem_cons_self)))
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem safeStack (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    {evs : List Event} (hs : TraceSafe e m a c evs) : stackUse e evs ≤ 32 := by
  apply foldMaxBound _ 0 (by decide)
  intro x hx
  obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp hx
  exact (hs ev hev).1

theorem safeStepBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (he : Entry m a) (ha : Admitted e m a) :
    (canonicalTrace e m a c).length ≤ stepBound m a := by
  by_cases hn : validatorLimit < count m a
  · rw [canonicalTrace, stepBound, expectedStatus, ite_eq_left hn, ite_eq_left hn]
    change 10 ≤ 14
    decide
  · by_cases hc : a.extent < required m a
    · rw [canonicalTrace, stepBound, expectedStatus, ite_eq_right hn, ite_eq_left hc, ite_eq_right hn,
        ite_eq_left hc]
      change 14 ≤ 14
      decide
    · have hcap : sufficient m a := Nat.le_of_not_lt hc
      have hcnt := Nat.le_of_not_lt hn
      have hs := (Lantern.ARM64.lantern_zero.expectedEvents_shape (leafEnv e m a c) (staged e m a)
        (leafArgs e a) (leafEntry e m a ha he hcap hcnt)).1
      change (leafEvents e m a c).length ≤ Lantern.ARM64.lantern_zero.stepBound (staged e m a) (leafArgs e a) at hs
      rw [Lantern.ARM64.lantern_zero.stepBound, stageCount e m a ha hcnt] at hs
      rw [canonicalTrace, stepBound, expectedStatus, ite_eq_right hn, ite_eq_right hc,
        ite_eq_right hn, ite_eq_right hc, ite_eq_left rfl]
      simp only [List.length_append, List.length_cons, canonicalCount, canonicalCapacity,
        canonicalCall, canonicalReturn, List.length_nil]
      omega

theorem guarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (he : Entry m a) (ha : Admitted e m a) (hm : Match e c) {f : State}
    (ho : Outcome e m a c f) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e f (canonicalTrace e m a c)) := by
  have safe := canonicalTraceSafe e m a c he ha
  exact
    { result := ho.result
      writes := fun p hp => Or.inl (safeDataBytes e m a c safe true p hp)
      reads := fun p hp => Or.inl (safeDataBytes e m a c safe false p hp)
      unchanged := fun p hp _ hst => ho.unchanged p hp hst
      rollback := fun _ _ h => False.elim h
      noFailedEffects := fun _ => rfl
      calls := fun name h => by
        have hn := safeCalls e m a c hm safe name h
        subst name
        exact List.mem_cons_self
      stack := safeStack e m a c safe
      steps := safeStepBound e m a c he ha
      effects := rfl }

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ⟨⟨c, hm⟩, ha⟩
  obtain ⟨f, hf⟩ := evaluate e m a he ha hm
  refine ⟨⟨f, _, _, hf.walks, rfl⟩, ?_⟩
  intro f' run' ⟨evs, hw, hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hf.walks hw
  rw [hproj]
  exact ⟨guarantees e m a c he ha hm hf, hf.returned⟩

theorem leafTracePublic (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (ha₁ : Admitted e₁ m₁ a) (ha₂ : Admitted e₂ m₂ a)
    (hs : e₁.state.sp = e₂.state.sp) (hn : count m₁ a ≤ validatorLimit) (hq : count m₁ a = count m₂ a) :
    leafEvents e₁ m₁ a c = leafEvents e₂ m₂ a c := by
  have hn' : count m₂ a ≤ validatorLimit := hq ▸ hn
  have hsp : (leafEnv e₁ m₁ a c).state.sp = (leafEnv e₂ m₂ a c).state.sp := by
    change frame e₁ = frame e₂
    rw [frame, frame, hs]
  have hlen : (leafArgs e₁ a).length = (leafArgs e₂ a).length := by
    change (frame e₁ + 16#64).toNat = (frame e₂ + 16#64).toNat
    rw [frame, frame, hs]
  unfold leafEvents Lantern.ARM64.lantern_zero.expectedEvents
  rw [stageCount e₁ m₁ a ha₁ hn, stageCount e₂ m₂ a ha₂ hn', hq, hsp, hlen]
  rfl

theorem tracePublic (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (ha₁ : Admitted e₁ m₁ a) (ha₂ : Admitted e₂ m₂ a)
    (hp : SamePublic e₁ e₂) (hq : count m₁ a = count m₂ a) :
    canonicalTrace e₁ m₁ a c = canonicalTrace e₂ m₂ a c := by
  have hs := hp.2.2.2.2.2.1
  have hb := hp.1
  have hr : required m₁ a = required m₂ a := by unfold required; rw [hq]
  by_cases hn : validatorLimit < count m₁ a
  · simp only [canonicalTrace, ← hq, ite_eq_left hn, canonicalCount, canonicalReturn, EventAt, pc, frame, hb, hs]
  · have hl := leafTracePublic e₁ e₂ m₁ m₂ a c ha₁ ha₂ hs (Nat.le_of_not_lt hn) hq
    simp only [canonicalTrace, ← hq, ← hr, ite_eq_right hn, canonicalCount, canonicalCapacity,
      canonicalCall, canonicalReturn, EventAt, savedLength, pc, frame, hb, hs, hl]

theorem publicDataBytes (e₁ e₂ : Env) (hp : SamePublic e₁ e₂) (w : Bool) (evs : List Event) :
    dataBytes e₁ w evs = dataBytes e₂ w evs := by
  obtain ⟨hb, ht, _, hs, _, hsp, _⟩ := hp
  unfold dataBytes
  apply List.filter_congr
  intro p _
  have hst : stack e₁ p = stack e₂ p := propext (by unfold stack; rw [hs, hsp])
  have him : image e₁ p = image e₂ p := propext (by unfold image; rw [hb, ht])
  have hsdec : decide (stack e₁ p) = decide (stack e₂ p) := by
    by_cases h : stack e₁ p <;> simp_all
  have hidec : decide (image e₁ p) = decide (image e₂ p) := by
    by_cases h : image e₁ p <;> simp_all
  rw [hsdec, hidec]

theorem publicCalls (e₁ e₂ : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (hm₁ : Match e₁ c) (hm₂ : Match e₂ c) {vs : List Event} (hs : TraceSafe e₁ m a c vs) :
    calls e₁ vs = calls e₂ vs := by
  unfold calls
  induction vs with
  | nil => rfl
  | cons ev vs ih =>
    have he := (hs ev List.mem_cons_self).2.1
    have htail := ih (fun ev hp => hs ev (List.mem_cons_of_mem _ hp))
    simp only [List.filterMap_cons, htail]
    rcases he with h | h
    · simp [h]
    · simp [h, hm₁.calleeName, hm₂.calleeName]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ⟨⟨c₁, hm₁⟩, ha₁⟩ ⟨⟨c₂, hm₂⟩, ha₂⟩ hp hd
    ⟨vs₁, hw₁, hr₁⟩ ⟨vs₂, hw₂, hr₂⟩
  have hc := hp.2 c₁ c₂ hm₁ hm₂
  subst c₂
  obtain ⟨_, h₁⟩ := evaluate e₁ m₁ a he₁ ha₁ hm₁
  obtain ⟨_, h₂⟩ := evaluate e₂ m₂ a he₂ ha₂ hm₂
  have ht := tracePublic e₁ e₂ m₁ m₂ a c₁ ha₁ ha₂ hp.1 (count_public m₁ m₂ a he₁ hd)
  obtain ⟨_, hv₁⟩ := DWalk.unique hw₁ h₁.walks
  obtain ⟨_, hv₂⟩ := DWalk.unique hw₂ h₂.walks
  have hv := (hv₁.trans ht).trans hv₂.symm
  have hsafe : TraceSafe e₁ m₁ a c₁ vs₁ := hv₁ ▸ canonicalTraceSafe e₁ m₁ a c₁ he₁ ha₁
  rw [hr₁, hr₂]
  exact ⟨(publicDataBytes e₁ e₂ hp.1 false vs₁).trans (congrArg (dataBytes e₂ false) hv),
    (publicDataBytes e₁ e₂ hp.1 true vs₁).trans (congrArg (dataBytes e₂ true) hv),
    (publicCalls e₁ e₂ m₁ a c₁ hm₁ hm₂ hsafe).trans (congrArg (calls e₂) hv), rfl,
    congrArg List.length hv⟩

abbrev ControlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List Event, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

theorem controlTrace :
    ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args) (f₁ f₂ : machine.Final)
      (pcs₁ pcs₂ : List Lantern.Reference.Address), spec.entry m₁ a → spec.entry m₂ a →
      machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
      (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
      ControlExecution e₁ f₁ pcs₁ → ControlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ⟨⟨c₁, hm₁⟩, ha₁⟩ ⟨⟨c₂, hm₂⟩, ha₂⟩ hp hd
    ⟨vs₁, hw₁, hv₁⟩ ⟨vs₂, hw₂, hv₂⟩
  have hc := hp.2 c₁ c₂ hm₁ hm₂
  subst c₂
  obtain ⟨_, h₁⟩ := evaluate e₁ m₁ a he₁ ha₁ hm₁
  obtain ⟨_, h₂⟩ := evaluate e₂ m₂ a he₂ ha₂ hm₂
  have ht := tracePublic e₁ e₂ m₁ m₂ a c₁ ha₁ ha₂ hp.1 (count_public m₁ m₂ a he₁ hd)
  rw [hv₁, hv₂, (DWalk.unique hw₁ h₁.walks).2, (DWalk.unique hw₂ h₂.walks).2, ht]

end Lantern.Proofs.ARM64.lantern_zero_deltas

namespace Lantern.ARM64.lantern_zero_deltas

open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.lantern_zero_deltas

abbrev machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.lantern_zero_deltas.machine

abbrev stepBound : Memory → Args → Nat :=
  Lantern.Proofs.ARM64.lantern_zero_deltas.stepBound

theorem equal : ZeroDeltas.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_zero_deltas.equal

theorem publicTrace : ZeroDeltas.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_zero_deltas.publicTrace

theorem controlTrace :
    ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
      (pcs₁ pcs₂ : List Address), ZeroDeltas.spec.entry m₁ a → ZeroDeltas.spec.entry m₂ a →
      machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
      (∀ p, ZeroDeltas.spec.readable m₁ a p → ¬ZeroDeltas.spec.secret m₁ a p → m₁ p = m₂ p) →
      ControlExecution e₁ f₁ pcs₁ → ControlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.ARM64.lantern_zero_deltas.controlTrace

theorem nonVacuity : ∃ e m a, ZeroDeltas.spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, he, ha, _⟩ := witnessPaths 0 (.inl rfl)
  exact ⟨e, m, a, he, ha⟩

theorem pathWitnesses :
    ∀ s, s = 0 ∨ s = 1 ∨ s = 70 →
      ∃ e m a, ZeroDeltas.spec.entry m a ∧ machine.admissible e m a ∧ expectedStatus m a = s :=
  witnessPaths

end Lantern.ARM64.lantern_zero_deltas
