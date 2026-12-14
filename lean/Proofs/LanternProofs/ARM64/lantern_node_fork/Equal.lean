import LanternProofs.ARM64.lantern_node_fork.Placement
import LanternProofs.ARM64.lantern_app_fork.Equal

noncomputable section

namespace Lantern.Proofs.ARM64.lantern_node_fork

open Lantern.Reference Lantern.Reference.NodeFork

open Lantern.Proofs.ARM64.Contract

abbrev retiredPcs := Lantern.Proofs.ARM64.lantern_app_fork.path

/-- Exact architectural walk, raw accesses, retired PCs, and ABI return. -/
abbrev execute (e : Env) (m : Memory) (a : Args)
    (he : spec.entry m a) (ha : machine.admissible e m a) :=
  Lantern.Proofs.ARM64.lantern_app_fork.eval_fn e m a he ha.1.1 ha.1.2

end Lantern.Proofs.ARM64.lantern_node_fork

namespace Lantern.ARM64.lantern_node_fork

open Lantern.Reference.NodeFork

abbrev machine := Lantern.Proofs.ARM64.lantern_node_fork.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_node_fork.stepBound
abbrev controlExecution := Lantern.Proofs.ARM64.lantern_app_fork.controlExecution

theorem equal : spec.Equal .arm64 stepBound machine := by
  change spec.Equal .arm64 stepBound Lantern.Proofs.ARM64.lantern_node_fork.machine
  rw [Lantern.Proofs.ARM64.lantern_node_fork.sameMachine]
  exact equalOfApp Lantern.ARM64.lantern_app_fork.equal

theorem publicTrace : spec.PublicTrace machine := by
  change spec.PublicTrace Lantern.Proofs.ARM64.lantern_node_fork.machine
  rw [Lantern.Proofs.ARM64.lantern_node_fork.sameMachine]
  exact Lantern.ARM64.lantern_app_fork.publicTrace

theorem controlTrace : ControlTrace machine controlExecution :=
  fun e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂ =>
    Lantern.ARM64.lantern_app_fork.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
      he₁ he₂ ha₁.1 ha₂.1 hp hm hx₁ hx₂

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, he, ha⟩ := Lantern.ARM64.lantern_app_fork.nonVacuity
  exact ⟨e, m, a, he, (Lantern.Proofs.ARM64.lantern_node_fork.admitted_iff e m a).mpr ha⟩

end Lantern.ARM64.lantern_node_fork
