import LanternProofs.X86_64.MerkleBranch.Equal
import LanternProofs.X86_64.MerkleBranch.Witness

namespace Lantern.X86_64.lantern_is_valid_merkle_branch

open Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract


abbrev machine := MerkleBranch.machine
abbrev stepBound := MerkleBranch.stepBound

theorem equal : spec.Equal .x86_64 stepBound machine := MerkleBranch.equal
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
    (run₁ : ∃ tr : List (BitVec 64 × X86.Instr),
       Lantern.Models.X86_64.Run e₁.fetch e₁.cpu tr f₁ ∧
       Lantern.Proofs.X86_64.Contract.closes 0 tr = true ∧ pcs₁ = tr.map Prod.fst)
    (run₂ : ∃ tr : List (BitVec 64 × X86.Instr),
       Lantern.Models.X86_64.Run e₂.fetch e₂.cpu tr f₂ ∧
       Lantern.Proofs.X86_64.Contract.closes 0 tr = true ∧ pcs₂ = tr.map Prod.fst) :
    pcs₁ = pcs₂ :=
  by
  obtain ⟨l,w,c,rfl⟩ := run₁
  obtain ⟨l',w',c',rfl⟩ := run₂
  exact (MerkleBranch.publicObservations e₁ e₂ m₁ m₂ a f₁ f₂ l l'
    entry₁ entry₂ adm₁ adm₂ pub w c w' c').1

end Lantern.X86_64.lantern_is_valid_merkle_branch
