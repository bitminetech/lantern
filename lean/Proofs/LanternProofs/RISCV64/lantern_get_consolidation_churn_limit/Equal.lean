import LanternProofs.RISCV64.EarlierConsolidation.Control
import LanternProofs.RISCV64.GloasConsolidation.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_get_consolidation_churn_limit

open Lantern.Contract Lantern.Proofs.RISCV64
open Lantern.Reference.GetConsolidationChurnLimit

def machine : Machine Args :=
  { EarlierConsolidation.machine with
    admissible := fun e m a =>
      if a.fork = .gloas then (GloasConsolidation.machine a.preset).admissible e m a
      else EarlierConsolidation.machine.admissible e m a
    samePublic := fun e d => EarlierConsolidation.machine.samePublic e d ∧
      ∀ k, (GloasConsolidation.machine k).samePublic e d }

def stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  if a.fork = .gloas then GloasConsolidation.stepBound m a else EarlierConsolidation.stepBound m a

variable {m : Lantern.Reference.Memory} {a : Args} {run : Run} {stack : Lantern.Reference.Address → Prop}

private theorem liftGloas (hf : a.fork = .gloas)
    (h : (Lantern.Reference.GloasConsolidation.spec a.preset).Guarantees .riscv64
      GloasConsolidation.stepBound stack m a run) :
    spec.Guarantees .riscv64 stepBound stack m a run := by
  refine {
    result := ?_
    writes := h.writes
    reads := ?_
    unchanged := h.unchanged
    rollback := h.rollback
    noFailedEffects := h.noFailedEffects
    calls := fun c hc => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h.calls c hc))
    stack := ?_
    steps := ?_
    effects := h.effects }
  · with_reducible
      rw [← show (Lantern.Reference.GloasConsolidation.spec a.preset).result = spec.result by
        simp only [spec,Lantern.Reference.GloasConsolidation.spec,Lantern.Reference.GloasConsolidation.result]]
      exact h.result
  · intro p hp
    simp only [spec,readable,ite_eq_left hf]
    exact h.reads p hp
  · simp only [spec,ite_eq_left hf]
    exact h.stack
  · rw [stepBound,ite_eq_left hf]
    exact h.steps

private theorem liftEarlier (hf : a.fork ≠ .gloas)
    (h : (Lantern.Reference.EarlierConsolidation.spec).Guarantees .riscv64
      EarlierConsolidation.stepBound stack m a run) :
    spec.Guarantees .riscv64 stepBound stack m a run := by
  refine {
    result := ?_
    writes := h.writes
    reads := ?_
    unchanged := h.unchanged
    rollback := h.rollback
    noFailedEffects := h.noFailedEffects
    calls := fun c hc => List.mem_cons_of_mem _ (h.calls c hc)
    stack := ?_
    steps := ?_
    effects := h.effects }
  · with_reducible
      rw [← show (Lantern.Reference.EarlierConsolidation.spec).result = spec.result by
        simp only [spec,Lantern.Reference.EarlierConsolidation.spec]]
      exact h.result
  · intro p hp
    simp only [spec,readable,ite_eq_right hf]
    exact h.reads p hp
  · simp only [spec,ite_eq_right hf]
    exact Nat.le_trans h.stack (Nat.add_le_add_right (by decide : 96 ≤ 160) _)
  · rw [stepBound,ite_eq_right hf]
    exact h.steps

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  by_cases hf : a.fork = .gloas
  · simp only [spec,Entry,machine,ite_eq_left hf] at ent adm
    obtain ⟨ex,all⟩ := GloasConsolidation.equal a.preset e m a ent adm
    refine ⟨ex,fun f r h => ?_⟩
    obtain ⟨ok,ret⟩ := all f r h
    exact ⟨liftGloas hf ok,ret⟩
  · simp only [spec,Entry,machine,ite_eq_right hf] at ent adm
    obtain ⟨ex,all⟩ := EarlierConsolidation.equal e m a ⟨ent,hf⟩ adm
    refine ⟨ex,fun f r h => ?_⟩
    obtain ⟨ok,ret⟩ := all f r h
    exact ⟨liftEarlier hf ok,ret⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e,m,a,ent,adm⟩ := GloasConsolidation.nonVacuity
  have hf : a.fork = .gloas := (show GloasEntry m a from ent).fork
  refine ⟨e,m,a,?_⟩
  simp only [spec,Entry,machine,ite_eq_left hf]
  exact ⟨ent,adm⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  by_cases hf : a.fork = .gloas
  · simp only [spec,Entry,machine,readable,ite_eq_left hf] at he he' ha hb bytes
    exact GloasConsolidation.publicTrace a.preset e d m n a f g r s he he' ha hb (pub.2 a.preset) bytes ex ey
  · simp only [spec,Entry,machine,readable,ite_eq_right hf] at he he' ha hb bytes
    exact EarlierConsolidation.publicTrace e d m n a f g r s ⟨he,hf⟩ ⟨he',hf⟩ ha hb pub.1 bytes ex ey

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      EarlierConsolidation.controlExecution e f xs → EarlierConsolidation.controlExecution d g ys → xs = ys := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  by_cases hf : a.fork = .gloas
  · simp only [spec,Entry,machine,readable,ite_eq_left hf] at he he' ha hb bytes
    exact GloasConsolidation.controlTrace a.preset e d m n a f g r s he he' ha hb (pub.2 a.preset) bytes ex ey
  · simp only [spec,Entry,machine,readable,ite_eq_right hf] at he he' ha hb bytes
    exact EarlierConsolidation.controlTrace e d m n a f g r s ⟨he,hf⟩ ⟨he',hf⟩ ha hb pub.1 bytes ex ey

end Lantern.RISCV64.lantern_get_consolidation_churn_limit
