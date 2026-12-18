import LanternProofs.ARM64.MerkleRoot.Equal
import LanternProofs.ARM64.MerkleRoot.Witness

namespace Lantern.ARM64.lantern_merkle_root

open Lantern.Reference.MerkleRoot
open Lantern.Proofs.ARM64.Contract


abbrev machine := MerkleRoot.machine
abbrev stepBound := MerkleRoot.stepBound

theorem equal : spec.Equal .arm64 stepBound machine := MerkleRoot.equal
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := MerkleRoot.nonVacuity
theorem publicTrace : spec.PublicTrace machine := MerkleRoot.publicTrace

theorem controlTrace
    (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Lantern.Reference.MerkleRoot.Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address)
    (entry₁ : Lantern.Reference.MerkleRoot.spec.entry m₁ a)
    (entry₂ : Lantern.Reference.MerkleRoot.spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (_publicInputs : ∀ p, Lantern.Reference.MerkleRoot.spec.readable m₁ a p →
       ¬Lantern.Reference.MerkleRoot.spec.secret m₁ a p → m₁ p = m₂ p)
    (run₁ : ∃ trace : List Event, DWalk e₁.prog e₁.mkEvent 0 e₁.state f₁ trace ∧ pcs₁ = trace.map Event.pc)
    (run₂ : ∃ trace : List Event, DWalk e₂.prog e₂.mkEvent 0 e₂.state f₂ trace ∧ pcs₂ = trace.map Event.pc) :
    pcs₁ = pcs₂ :=
  by
  obtain ⟨_,w₁,rfl⟩ := run₁
  obtain ⟨_,w₂,rfl⟩ := run₂
  exact congrArg (List.map Event.pc) (MerkleRoot.publicEvents entry₁ entry₂ adm₁ adm₂ pub w₁ w₂).1

end Lantern.ARM64.lantern_merkle_root
