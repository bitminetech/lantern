import LanternProofs.ARM64.ForkDataRoot.Equal
import LanternProofs.ARM64.ForkDataRoot.Witness

namespace Lantern.ARM64.lantern_compute_fork_data_root

open Lantern.Reference.ForkDataRoot
open Lantern.Proofs.ARM64.Contract


abbrev machine := ForkDataRoot.machine
abbrev stepBound := ForkDataRoot.stepBound

theorem equal : spec.Equal .arm64 stepBound machine := ForkDataRoot.equal
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := ForkDataRoot.nonVacuity
theorem publicTrace : spec.PublicTrace machine := ForkDataRoot.publicTrace

theorem controlTrace
    (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Lantern.Reference.ForkDataRoot.Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address)
    (entry₁ : Lantern.Reference.ForkDataRoot.spec.entry m₁ a)
    (entry₂ : Lantern.Reference.ForkDataRoot.spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (_publicInputs : ∀ p, Lantern.Reference.ForkDataRoot.spec.readable m₁ a p →
       ¬Lantern.Reference.ForkDataRoot.spec.secret m₁ a p → m₁ p = m₂ p)
    (run₁ : ∃ trace : List Event, DWalk e₁.prog e₁.mkEvent 0 e₁.state f₁ trace ∧ pcs₁ = trace.map Event.pc)
    (run₂ : ∃ trace : List Event, DWalk e₂.prog e₂.mkEvent 0 e₂.state f₂ trace ∧ pcs₂ = trace.map Event.pc) :
    pcs₁ = pcs₂ :=
  by
  obtain ⟨_,w₁,rfl⟩ := run₁
  obtain ⟨_,w₂,rfl⟩ := run₂
  exact congrArg (List.map Event.pc) (ForkDataRoot.publicEvents entry₁ entry₂ adm₁ adm₂ pub w₁ w₂).1

end Lantern.ARM64.lantern_compute_fork_data_root
