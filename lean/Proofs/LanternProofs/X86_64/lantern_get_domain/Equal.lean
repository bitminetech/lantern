import LanternProofs.X86_64.GetDomain.Equal
import LanternProofs.X86_64.GetDomain.Witness

namespace Lantern.X86_64.lantern_get_domain

open Lantern.Reference.GetDomain
open Lantern.Proofs.X86_64.Contract


abbrev machine := GetDomain.machine
abbrev stepBound := GetDomain.stepBound

theorem equal : spec.Equal .x86_64 stepBound machine := GetDomain.equal
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := GetDomain.nonVacuity
theorem publicTrace : spec.PublicTrace machine := GetDomain.publicTrace

theorem controlTrace
    (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Lantern.Reference.GetDomain.Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address)
    (entry₁ : Lantern.Reference.GetDomain.spec.entry m₁ a)
    (entry₂ : Lantern.Reference.GetDomain.spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (publicInputs : ∀ p, Lantern.Reference.GetDomain.spec.readable m₁ a p →
       ¬Lantern.Reference.GetDomain.spec.secret m₁ a p → m₁ p = m₂ p)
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
  exact (GetDomain.publicObservations e₁ e₂ m₁ m₂ a f₁ f₂ l l'
    entry₁ entry₂ adm₁ adm₂ pub publicInputs w c w' c').1

end Lantern.X86_64.lantern_get_domain
