import LanternProofs.RISCV64.lantern_node_fork.Placement
import LanternProofs.RISCV64.lantern_app_fork.Equal

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_fork

open Lantern.Reference Lantern.Reference.NodeFork

open Lantern.Proofs.RISCV64.Contract

abbrev retiredTrace := Lantern.Proofs.RISCV64.lantern_app_fork.trace
abbrev orderedAccesses := Lantern.RISCV64.lantern_app_fork.orderedAccesses

/-- Exact Sail walk, status, memory, and the integer and floating-point ABI state. -/
abbrev execute (e : Env) (m : Memory) (a : Args)
    (he : spec.entry m a) (ha : machine.admissible e m a) :=
  Lantern.Proofs.RISCV64.lantern_app_fork.execute e m a he ha.1

end Lantern.Proofs.RISCV64.lantern_node_fork

namespace Lantern.RISCV64.lantern_node_fork

open Lantern.Reference.NodeFork

abbrev machine := Lantern.Proofs.RISCV64.lantern_node_fork.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_node_fork.stepBound
abbrev controlExecution := Lantern.RISCV64.lantern_app_fork.controlExecution

theorem equal : spec.Equal .riscv64 stepBound machine := by
  change spec.Equal .riscv64 stepBound Lantern.Proofs.RISCV64.lantern_node_fork.machine
  rw [Lantern.Proofs.RISCV64.lantern_node_fork.sameMachine]
  exact equalOfApp Lantern.RISCV64.lantern_app_fork.equal

theorem publicTrace : spec.PublicTrace machine := by
  change spec.PublicTrace Lantern.Proofs.RISCV64.lantern_node_fork.machine
  rw [Lantern.Proofs.RISCV64.lantern_node_fork.sameMachine]
  exact Lantern.RISCV64.lantern_app_fork.publicTrace

theorem controlTrace : ControlTrace machine controlExecution :=
  fun e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂ =>
    Lantern.RISCV64.lantern_app_fork.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
      he₁ he₂ ha₁.1 ha₂.1 hp hm hx₁ hx₂

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, he, ha⟩ := Lantern.RISCV64.lantern_app_fork.nonVacuity
  exact ⟨e, m, a, he, (Lantern.Proofs.RISCV64.lantern_node_fork.admitted_iff e m a).mpr ha⟩

end Lantern.RISCV64.lantern_node_fork
