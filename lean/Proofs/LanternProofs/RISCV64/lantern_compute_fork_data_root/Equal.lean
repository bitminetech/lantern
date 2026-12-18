import LanternProofs.RISCV64.ForkDataRoot.Equal
import LanternProofs.RISCV64.ForkDataRoot.Witness

namespace Lantern.RISCV64.lantern_compute_fork_data_root

abbrev machine := Lantern.Proofs.RISCV64.ForkDataRoot.machine
abbrev stepBound := Lantern.Proofs.RISCV64.ForkDataRoot.stepBound

theorem equal : Lantern.Reference.ForkDataRoot.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.ForkDataRoot.equal

theorem publicTrace : Lantern.Reference.ForkDataRoot.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.ForkDataRoot.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ForkDataRoot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.ForkDataRoot.nonVacuity

open Lantern.Proofs.RISCV64.Contract

theorem controlTrace
    (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Lantern.Reference.ForkDataRoot.Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address)
    (entry₁ : Lantern.Reference.ForkDataRoot.spec.entry m₁ a)
    (entry₂ : Lantern.Reference.ForkDataRoot.spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (publicInputs : ∀ p, Lantern.Reference.ForkDataRoot.spec.readable m₁ a p →
       ¬Lantern.Reference.ForkDataRoot.spec.secret m₁ a p → m₁ p = m₂ p)
    (exec₁ : ∃ trace, e₁.execRun e₁.sail e₁.cpu f₁.sail f₁.cpu trace ∧ pcs₁ = trace.map Event.pc)
    (exec₂ : ∃ trace, e₂.execRun e₂.sail e₂.cpu f₂.sail f₂.cpu trace ∧ pcs₂ = trace.map Event.pc) :
    pcs₁ = pcs₂ :=
  Lantern.Proofs.RISCV64.ForkDataRoot.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    entry₁ entry₂ adm₁ adm₂ pub publicInputs exec₁ exec₂

end Lantern.RISCV64.lantern_compute_fork_data_root
