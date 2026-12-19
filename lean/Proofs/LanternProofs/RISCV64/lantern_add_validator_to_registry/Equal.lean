import LanternReference.AddValidatorToRegistry
import LanternProofs.RISCV64.AddValidatorToRegistry.Public
import LanternProofs.RISCV64.AddValidatorToRegistry.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_add_validator_to_registry

abbrev machine := Lantern.Proofs.RISCV64.AddValidatorToRegistry.machine
abbrev stepBound := Lantern.Proofs.RISCV64.AddValidatorToRegistry.stepBound

theorem equal : Lantern.Reference.AddValidatorToRegistry.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.AddValidatorToRegistry.equal

theorem publicTrace : Lantern.Reference.AddValidatorToRegistry.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.AddValidatorToRegistry.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AddValidatorToRegistry.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.AddValidatorToRegistry.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.AddValidatorToRegistry.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.AddValidatorToRegistry.spec.entry m a → Lantern.Reference.AddValidatorToRegistry.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.AddValidatorToRegistry.spec.readable m a p → ¬Lantern.Reference.AddValidatorToRegistry.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.AddValidatorToRegistry.controlExecution e f xs → Lantern.Proofs.RISCV64.AddValidatorToRegistry.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.AddValidatorToRegistry.controlTrace

end Lantern.RISCV64.lantern_add_validator_to_registry
