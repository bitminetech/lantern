import LanternProofs.X86_64.lantern_zero_deltas.Evaluate
import LanternProofs.X86_64.lantern_zero_deltas.Witness

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

attribute [local irreducible] count Zero.count

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ⟨⟨c, hm⟩, ha⟩
  obtain ⟨f, hp, hc, hg, hret, _⟩ := evaluate e m a he hm ha
  refine ⟨⟨f, _, _, hp.walked, hc, rfl⟩, ?_⟩
  intro f' r ⟨tr, htr, hcl, hr⟩
  obtain ⟨rfl, rfl⟩ := closes_unique htr hcl hp.walked hc
  rw [hr]
  exact ⟨hg, hret⟩

theorem zeroTrace_public (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args) {c : Val}
    (hm₁ : Match e₁ c) (hm₂ : Match e₂ c)
    (ha₁ : Admissible (argsList a) (readable m₁ a) (writable m₁ a) e₁ m₁)
    (ha₂ : Admissible (argsList a) (readable m₂ a) (writable m₂ a) e₂ m₂)
    (hn : count m₁ a ≤ validatorLimit) (heq : count m₁ a = count m₂ a) :
    zeroTrace e₁ m₁ a c = zeroTrace e₂ m₂ a c := by
  have hn' : count m₂ a ≤ validatorLimit := heq ▸ hn
  unfold zeroTrace Lantern.Proofs.X86_64.lantern_zero.fullTrace
  rw [frameWord e₁ m₁ a hm₁ ha₁ hn, frameWord e₂ m₂ a hm₂ ha₂ hn', heq]
  rfl

theorem traces_public (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args) {c : Val}
    (hm₁ : Match e₁ c) (hm₂ : Match e₂ c)
    (ha₁ : Admissible (argsList a) (readable m₁ a) (writable m₁ a) e₁ m₁)
    (ha₂ : Admissible (argsList a) (readable m₂ a) (writable m₂ a) e₂ m₂)
    (hpub : SamePublic e₁ e₂) (heq : count m₁ a = count m₂ a) :
    traceFor e₁ m₁ a c = traceFor e₂ m₂ a c ∧
      eventsFor e₁ m₁ a = eventsFor e₂ m₂ a := by
  have hsp : sp e₁ = sp e₂ := hpub.2.2.2.2.2.1
  have hb := hpub.1
  have hreq : required m₁ a = required m₂ a := by unfold required; rw [heq]
  constructor
  · by_cases hn : validatorLimit < count m₁ a
    · simp [traceFor, ← heq, hn, countPath, epiloguePath, hb]
    · have ht := zeroTrace_public e₁ e₂ m₁ m₂ a hm₁ hm₂ ha₁ ha₂ (Nat.le_of_not_gt hn) heq
      simp [traceFor, ← heq, ← hreq, hn, countPath, epiloguePath, preparationPath, callDisp, hb, ht]
  · simp only [eventsFor, heq, hreq, hsp, zeroEvents, zeroWrites, leafArgs, callEvents, frameSP, callSP]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ⟨⟨c₁, hm₁⟩, ha₁⟩ ⟨⟨c₂, hm₂⟩, ha₂⟩ hp hd
    ⟨tr₁, hr₁, hcl₁, hpr₁⟩ ⟨tr₂, hr₂, hcl₂, hpr₂⟩
  have hcallee := hp.2 c₁ c₂ hm₁ hm₂
  subst c₂
  have hn := count_public m₁ m₂ a he₁ hd
  obtain ⟨ht, hv⟩ := traces_public e₁ e₂ m₁ m₂ a hm₁ hm₂ ha₁ ha₂ hp.1 hn
  obtain ⟨ff₁, hx₁, hc₁, _, _, hcall₁⟩ := evaluate e₁ m₁ a he₁ hm₁ ha₁
  obtain ⟨ff₂, hx₂, hc₂, _, _, hcall₂⟩ := evaluate e₂ m₂ a he₂ hm₂ ha₂
  obtain ⟨rfl, rfl⟩ := closes_unique hr₁ hcl₁ hx₁.walked hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hr₂ hcl₂ hx₂.walked hc₂
  have had (b : Bool) : filterData e₁ b (eventsFor e₁ m₁ a) = filterData e₂ b (eventsFor e₂ m₂ a) := by
    have hsp : sp e₁ = sp e₂ := hp.1.2.2.2.2.2.1
    simp only [filterData, hv, stack, stackLow, code, hp.1.1, hp.1.2.1, hp.1.2.2.2.1, hsp, sp]
    rfl
  have hst : expectedStatus m₁ a = expectedStatus m₂ a := by
    simp only [expectedStatus, required, hn]
    rfl
  rw [hpr₁, hpr₂]
  refine ⟨(filterEvents hx₁ false).trans ((had false).trans (filterEvents hx₂ false).symm),
    (filterEvents hx₁ true).trans ((had true).trans (filterEvents hx₂ true).symm),
    ?_, rfl, congrArg List.length ht⟩
  calc
    _ = (if expectedStatus m₁ a = Status.OK then ["lantern_zero"] else []) := hcall₁
    _ = (if expectedStatus m₂ a = Status.OK then ["lantern_zero"] else []) := by rw [hst]
    _ = _ := hcall₂.symm

def ControlTrace : Prop :=
  ∀ e₁ e₂ m₁ m₂ a f₁ f₂ (t₁ t₂ : List (Val × Instr)),
    Entry m₁ a → Entry m₂ a → machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a →
    machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    Run e₁.fetch e₁.cpu t₁ f₁ → closes 0 t₁ = true →
    Run e₂.fetch e₂.cpu t₂ f₂ → closes 0 t₂ = true → t₁.map Prod.fst = t₂.map Prod.fst

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ t₁ t₂ he₁ he₂ ⟨⟨c₁, hm₁⟩, ha₁⟩ ⟨⟨c₂, hm₂⟩, ha₂⟩ hp hd hr₁ hc₁ hr₂ hc₂
  have hcallee := hp.2 c₁ c₂ hm₁ hm₂
  subst c₂
  have ht := (traces_public e₁ e₂ m₁ m₂ a hm₁ hm₂ ha₁ ha₂ hp.1
    (count_public m₁ m₂ a he₁ hd)).1
  obtain ⟨_, hx₁, hcl₁, _⟩ := evaluate e₁ m₁ a he₁ hm₁ ha₁
  obtain ⟨_, hx₂, hcl₂, _⟩ := evaluate e₂ m₂ a he₂ hm₂ ha₂
  rw [(closes_unique hr₁ hc₁ hx₁.walked hcl₁).1, (closes_unique hr₂ hc₂ hx₂.walked hcl₂).1, ht]

end Lantern.Proofs.X86_64.lantern_zero_deltas

namespace Lantern.X86_64.lantern_zero_deltas

open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.lantern_zero_deltas

abbrev machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.lantern_zero_deltas.machine

abbrev stepBound : Memory → Args → Nat :=
  Lantern.Proofs.X86_64.lantern_zero_deltas.stepBound

theorem equal : ZeroDeltas.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_zero_deltas.equal

theorem publicTrace : ZeroDeltas.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_zero_deltas.publicTrace

private def controlExecution (e : machine.Env) (f : machine.Final) (pcs : List Address) : Prop :=
  ∃ trace : List (BitVec 64 × X86.Instr),
    Lantern.Models.X86_64.Run e.fetch e.cpu trace f ∧
    Lantern.Proofs.X86_64.Contract.closes 0 trace = true ∧ pcs = trace.map Prod.fst

theorem controlTrace :
    ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
      (pcs₁ pcs₂ : List Address), ZeroDeltas.spec.entry m₁ a → ZeroDeltas.spec.entry m₂ a →
      machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
      (∀ p, ZeroDeltas.spec.readable m₁ a p → ¬ZeroDeltas.spec.secret m₁ a p → m₁ p = m₂ p) →
      controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hd
    ⟨tr₁, hw₁, hc₁, hp₁⟩ ⟨tr₂, hw₂, hc₂, hp₂⟩
  rw [hp₁, hp₂]
  exact Lantern.Proofs.X86_64.lantern_zero_deltas.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂
    tr₁ tr₂ he₁ he₂ ha₁ ha₂ hp hd hw₁ hc₁ hw₂ hc₂

theorem nonVacuity : ∃ e m a, ZeroDeltas.spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, he, ha, _⟩ := witnessPaths 0 (.inl rfl)
  exact ⟨e, m, a, he, ha⟩

theorem pathWitnesses :
    ∀ s, s = 0 ∨ s = 1 ∨ s = 70 →
      ∃ e m a, ZeroDeltas.spec.entry m a ∧ machine.admissible e m a ∧ expectedStatus m a = s :=
  witnessPaths

end Lantern.X86_64.lantern_zero_deltas
