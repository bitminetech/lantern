import LanternProofs.X86_64.lantern_node_fork.Placement
import LanternProofs.X86_64.lantern_app_fork.Equal

noncomputable section

namespace Lantern.Proofs.X86_64.lantern_node_fork

open Lantern.Reference Lantern.Reference.NodeFork

open X86 Lantern.Models.X86_64 Lantern.Proofs.X86_64.Contract

abbrev runTrace := Lantern.Proofs.X86_64.lantern_app_fork.runTrace
abbrev orderedAccesses := Lantern.Proofs.X86_64.lantern_app_fork.loopAccesses

/-- Exact retired instructions, ordered accesses, result, and stack before return. -/
abbrev execute (e : Env) (m : Memory) (a : Args)
    (he : spec.entry m a) (ha : machine.admissible e m a) :=
  Lantern.Proofs.X86_64.lantern_app_fork.execExact e m a he ha.1

end Lantern.Proofs.X86_64.lantern_node_fork

namespace Lantern.X86_64.lantern_node_fork

open Lantern.Reference.NodeFork

abbrev machine := Lantern.Proofs.X86_64.lantern_node_fork.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_node_fork.stepBound
abbrev controlExecution := Lantern.Proofs.X86_64.lantern_app_fork.controlExecution

theorem equal : spec.Equal .x86_64 stepBound machine := by
  change spec.Equal .x86_64 stepBound Lantern.Proofs.X86_64.lantern_node_fork.machine
  rw [Lantern.Proofs.X86_64.lantern_node_fork.sameMachine]
  exact equalOfApp Lantern.X86_64.lantern_app_fork.equal

theorem publicTrace : spec.PublicTrace machine := by
  change spec.PublicTrace Lantern.Proofs.X86_64.lantern_node_fork.machine
  rw [Lantern.Proofs.X86_64.lantern_node_fork.sameMachine]
  exact Lantern.X86_64.lantern_app_fork.publicTrace

theorem controlTrace : ControlTrace machine controlExecution :=
  fun e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂ =>
    Lantern.X86_64.lantern_app_fork.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
      he₁ he₂ ha₁.1 ha₂.1 hp hm hx₁ hx₂

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, he, ha⟩ := Lantern.X86_64.lantern_app_fork.nonVacuity
  exact ⟨e, m, a, he, (Lantern.Proofs.X86_64.lantern_node_fork.admitted_iff e m a).mpr ha⟩

end Lantern.X86_64.lantern_node_fork
