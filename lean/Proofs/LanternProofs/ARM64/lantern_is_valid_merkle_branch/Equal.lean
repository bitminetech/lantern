import LanternProofs.ARM64.MerkleBranch.Equal
import LanternProofs.ARM64.MerkleBranch.Witness

namespace Lantern.ARM64.lantern_is_valid_merkle_branch

open Lantern.Reference.MerkleBranch
open Lantern.Proofs.ARM64.Contract


abbrev machine := MerkleBranch.machine
abbrev stepBound := MerkleBranch.stepBound

theorem equal : spec.Equal .arm64 stepBound machine := MerkleBranch.equal
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := MerkleBranch.nonVacuity
theorem publicTrace : spec.PublicTrace machine := MerkleBranch.publicTrace

theorem controlTrace
    (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Lantern.Reference.MerkleBranch.Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address)
    (entry₁ : Lantern.Reference.MerkleBranch.spec.entry m₁ a)
    (entry₂ : Lantern.Reference.MerkleBranch.spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (_publicInputs : ∀ p, Lantern.Reference.MerkleBranch.spec.readable m₁ a p →
       ¬Lantern.Reference.MerkleBranch.spec.secret m₁ a p → m₁ p = m₂ p)
    (run₁ : ∃ trace : List Event, DWalk e₁.prog e₁.mkEvent 0 e₁.state f₁ trace ∧ pcs₁ = trace.map Event.pc)
    (run₂ : ∃ trace : List Event, DWalk e₂.prog e₂.mkEvent 0 e₂.state f₂ trace ∧ pcs₂ = trace.map Event.pc) :
    pcs₁ = pcs₂ :=
  by
  obtain ⟨_,w₁,rfl⟩ := run₁
  obtain ⟨_,w₂,rfl⟩ := run₂
  exact congrArg (List.map Event.pc) (MerkleBranch.publicEvents entry₁ entry₂ adm₁ adm₂ pub w₁ w₂).1

end Lantern.ARM64.lantern_is_valid_merkle_branch
