import LanternReference.RlpPrefix
import LanternProofs.RISCV64.RlpHeader.Equal

noncomputable section

namespace Lantern.RISCV64.lantern_rlp_prefix

abbrev machine := Lantern.Proofs.RISCV64.RlpHeader.machine false
abbrev stepBound := Lantern.Proofs.RISCV64.RlpHeader.stepBound

theorem equal : Lantern.Reference.RlpPrefix.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.RlpHeader.equal false

theorem publicTrace : Lantern.Reference.RlpPrefix.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.RlpHeader.publicTrace false

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Lantern.Reference.RlpPrefix.Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Lantern.Reference.Address) (h₁ : Lantern.Reference.RlpPrefix.spec.entry m₁ a)
    (h₂ : Lantern.Reference.RlpPrefix.spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (bytes : ∀ p, Lantern.Reference.RlpPrefix.spec.readable m₁ a p →
      ¬Lantern.Reference.RlpPrefix.spec.secret m₁ a p → m₁ p = m₂ p) :
    Lantern.Proofs.RISCV64.RlpHeader.controlExecution e₁ f₁ pcs₁ →
      Lantern.Proofs.RISCV64.RlpHeader.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.RISCV64.RlpHeader.controlTrace false e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    h₁ h₂ ha₁ ha₂ pub (fun p hp => bytes p hp (fun h => h))

theorem nonVacuity : ∃ e m a, Lantern.Reference.RlpPrefix.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.RlpHeader.nonVacuity false

end Lantern.RISCV64.lantern_rlp_prefix
