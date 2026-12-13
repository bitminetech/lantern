import LanternProofs.RISCV64.lantern_zero_deltas.TraceSafety
import LanternProofs.RISCV64.lantern_zero_deltas.Evaluate
import LanternProofs.RISCV64.lantern_zero_deltas.Witness

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers

noncomputable section

set_option maxHeartbeats 1300000
set_option maxRecDepth 100000
attribute [local irreducible] count

theorem safeDataBytes (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : Addr)
    {evs : List Event} (hs : TraceSafe e m a c evs) (w : Bool) (p : Address)
    (hp : p ∈ dataBytes e w evs) : if w then writable m a p else readable m a p := by
  unfold dataBytes at hp
  simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true'] at hp
  obtain ⟨⟨da, ⟨⟨ev, hev, hd⟩, hw⟩, hp⟩, hn, _⟩ := hp
  have hw' : da.write = w := of_decide_eq_true (by simpa using hw)
  have hn' : ¬stack e p := by simpa using hn
  simpa only [← hw'] using ((hs ev hev).2.2 da hd p hp).resolve_left hn'

theorem safeCalls {e m a c hi lo} (h : Ctx e m a c hi lo)
    {evs : List Event} (hs : TraceSafe e m a c evs) (name : String)
    (hname : name ∈ calls e evs) : name = "lantern_zero" := by
  obtain ⟨ev, hev, htarget⟩ := List.mem_filterMap.mp hname
  rcases (hs ev hev).2.1 with hh | hh
  · simp [hh] at htarget
  · simpa [hh, h.linked.calleeName, eq_comm] using htarget

theorem foldMaxBound (xs : List Nat) (acc : Nat) (ha : acc ≤ 16) (hx : ∀ x ∈ xs, x ≤ 16) :
    xs.foldl max acc ≤ 16 := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
      exact ih (max acc x) (Nat.max_le.mpr ⟨ha, hx x (List.mem_cons_self)⟩)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem safeStack (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : Addr)
    {evs : List Event} (hs : TraceSafe e m a c evs) : stackUse e evs ≤ 16 := by
  apply foldMaxBound _ 0 (by decide)
  intro x hx
  obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp hx
  exact (hs ev hev).1

theorem safeStepBound {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (canonicalTrace e m a c).length ≤ stepBound m a := by
  by_cases hn : validatorLimit < count m a
  · rw [canonicalTrace, stepBound, expectedStatus, ite_eq_left hn, ite_eq_left hn]
    change 11 ≤ 16
    decide
  · by_cases hc : a.extent < required m a
    · rw [canonicalTrace, stepBound, expectedStatus, ite_eq_right hn, ite_eq_left hc, ite_eq_right hn, ite_eq_left hc]
      change 14 ≤ 16
      decide
    · have hs := (calleeShape h (Nat.le_of_not_lt hn) (Nat.le_of_not_lt hc)).1
      rw [canonicalTrace, stepBound, expectedStatus, ite_eq_right hn, ite_eq_right hc,
        ite_eq_right hn, ite_eq_right hc, ite_eq_left rfl]
      simp only [List.length_append, List.length_cons, countTrace, capacityTrace,
        callTrace, returnTrace, List.length_nil]
      omega

theorem guarantees {e m a c hi lo} (h : Ctx e m a c hi lo) {f : Final}
    (ho : Outcome e m a c f) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu (canonicalTrace e m a c)) := by
  have hs := canonicalTraceSafe h
  exact
    { result := ho.result
      writes := fun p hp => Or.inl (safeDataBytes e m a c hs true p hp)
      reads := fun p hp => Or.inl (safeDataBytes e m a c hs false p hp)
      unchanged := fun p hp _ hst => ho.unchanged p hp hst
      rollback := fun _ _ h => False.elim h
      noFailedEffects := fun _ => rfl
      calls := fun name hn => by
        have he := safeCalls h hs name hn
        subst name
        exact List.mem_cons_self
      stack := safeStack e m a c hs
      steps := safeStepBound h
      effects := rfl }

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ⟨⟨c,hi,lo,hm⟩, ha⟩
  have h : Ctx e m a c hi lo := ⟨he,ha,hm⟩
  obtain ⟨f, hf⟩ := evaluate h
  refine ⟨⟨f, project e f.cpu (canonicalTrace e m a c), canonicalTrace e m a c, ?_, rfl⟩, ?_⟩
  · rw [hm.actualExec]
    exact hf.walks
  · intro f' run' ⟨evs, hw, hproj⟩
    rw [hm.actualExec] at hw
    obtain ⟨hS, hC, hv⟩ := Walk.unique hw hf.walks
    rw [hproj, hv, hC]
    have hF : f' = f := by cases f'; cases f; cases hS; cases hC; rfl
    rw [hF]
    exact ⟨guarantees h hf, hf.returned⟩

theorem tracePublic (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args) (c : Addr)
    (hp : SamePublic e₁ e₂) (hq : count m₁ a = count m₂ a) :
    canonicalTrace e₁ m₁ a c = canonicalTrace e₂ m₂ a c := by
  have hs : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hp.2.2.2.2.2.2.1
  have hb := hp.1
  have hr : required m₁ a = required m₂ a := by unfold required; rw [hq]
  simp only [canonicalTrace, hq, hr, countTrace, capacityTrace, callTrace, calleeEvents,
    returnTrace, eventAt, saveRA, frame, pcAt, hb, hs]

theorem publicDataBytes (e₁ e₂ : Env) (hp : SamePublic e₁ e₂) (w : Bool) (evs : List Event) :
    dataBytes e₁ w evs = dataBytes e₂ w evs := by
  obtain ⟨hb, ht, _, hd, _, _, hsp, _⟩ := hp
  unfold dataBytes
  apply List.filter_congr
  intro p _
  have hst : stack e₁ p = stack e₂ p := propext (by unfold stack; rw [hd, hsp])
  have him : image e₁ p = image e₂ p := propext (by unfold image; rw [hb, ht])
  have hsdec : decide (stack e₁ p) = decide (stack e₂ p) := by
    by_cases h : stack e₁ p <;> simp_all
  have hidec : decide (image e₁ p) = decide (image e₂ p) := by
    by_cases h : image e₁ p <;> simp_all
  rw [hsdec, hidec]

theorem publicCalls {e₁ e₂ m a c hi₁ lo₁ hi₂ lo₂}
    (hm₁ : Match e₁ c hi₁ lo₁) (hm₂ : Match e₂ c hi₂ lo₂)
    {vs : List Event} (hs : TraceSafe e₁ m a c vs) :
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
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ⟨⟨c₁,hi₁,lo₁,hm₁⟩, ha₁⟩
    ⟨⟨c₂,hi₂,lo₂,hm₂⟩, ha₂⟩ hp hd ⟨vs₁, hw₁, hr₁⟩ ⟨vs₂, hw₂, hr₂⟩
  have hc := hp.2 c₁ hi₁ lo₁ c₂ hi₂ lo₂ hm₁ hm₂
  subst c₂
  rw [hm₁.actualExec] at hw₁
  rw [hm₂.actualExec] at hw₂
  have h₁ : Ctx e₁ m₁ a c₁ hi₁ lo₁ := ⟨he₁,ha₁,hm₁⟩
  have h₂ : Ctx e₂ m₂ a c₁ hi₂ lo₂ := ⟨he₂,ha₂,hm₂⟩
  obtain ⟨_, hf₁⟩ := evaluate h₁
  obtain ⟨_, hf₂⟩ := evaluate h₂
  have ht := tracePublic e₁ e₂ m₁ m₂ a c₁ hp.1 (count_public m₁ m₂ a he₁ hd)
  have hv₁ := (Walk.unique hw₁ hf₁.walks).2.2
  have hv₂ := (Walk.unique hw₂ hf₂.walks).2.2
  have hv := (hv₁.trans ht).trans hv₂.symm
  have hsafe : TraceSafe e₁ m₁ a c₁ vs₁ := hv₁ ▸ canonicalTraceSafe h₁
  rw [hr₁, hr₂]
  exact ⟨(publicDataBytes e₁ e₂ hp.1 false vs₁).trans (congrArg (dataBytes e₂ false) hv),
    (publicDataBytes e₁ e₂ hp.1 true vs₁).trans (congrArg (dataBytes e₂ true) hv),
    (publicCalls hm₁ hm₂ hsafe).trans (congrArg (calls e₂) hv), rfl, congrArg List.length hv⟩

private def controlExecution (e : Env) (f : Final) (pcs : List Address) : Prop :=
  ∃ evs : List Event, e.execRun e.sail e.cpu f.sail f.cpu evs ∧ pcs = evs.map Event.pc

abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : Final) (pcs₁ pcs₂ : List Address),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ⟨⟨c₁,hi₁,lo₁,hm₁⟩, ha₁⟩
    ⟨⟨c₂,hi₂,lo₂,hm₂⟩, ha₂⟩ hp hd ⟨vs₁, hw₁, hv₁⟩ ⟨vs₂, hw₂, hv₂⟩
  have hc := hp.2 c₁ hi₁ lo₁ c₂ hi₂ lo₂ hm₁ hm₂
  subst c₂
  rw [hm₁.actualExec] at hw₁
  rw [hm₂.actualExec] at hw₂
  obtain ⟨_, hf₁⟩ := evaluate (Ctx.mk he₁ ha₁ hm₁)
  obtain ⟨_, hf₂⟩ := evaluate (Ctx.mk he₂ ha₂ hm₂)
  have ht := tracePublic e₁ e₂ m₁ m₂ a c₁ hp.1 (count_public m₁ m₂ a he₁ hd)
  rw [hv₁, hv₂, (Walk.unique hw₁ hf₁.walks).2.2, (Walk.unique hw₂ hf₂.walks).2.2, ht]

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas

namespace Lantern.RISCV64.lantern_zero_deltas

open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.RISCV64.lantern_zero_deltas

abbrev machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.lantern_zero_deltas.machine

abbrev stepBound : Memory → Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_zero_deltas.stepBound

theorem equal : ZeroDeltas.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_zero_deltas.equal

theorem publicTrace : ZeroDeltas.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_zero_deltas.publicTrace

theorem controlTrace : ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_zero_deltas.controlTrace

theorem nonVacuity : ∃ e m a, ZeroDeltas.spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, he, ha, _⟩ := witnessPaths 0 (.inl rfl)
  exact ⟨e, m, a, he, ha⟩

theorem pathWitnesses :
    ∀ s, s = 0 ∨ s = 1 ∨ s = 70 →
      ∃ e m a, ZeroDeltas.spec.entry m a ∧ machine.admissible e m a ∧ expectedStatus m a = s :=
  witnessPaths

end Lantern.RISCV64.lantern_zero_deltas
