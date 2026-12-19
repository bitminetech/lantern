import LanternReference.AddValidatorToRegistry
import LanternProofs.ARM64.AddValidatorToRegistry.Public
import LanternProofs.ARM64.AddValidatorToRegistry.Witness

noncomputable section

namespace Lantern.ARM64.lantern_add_validator_to_registry

abbrev machine := Lantern.Proofs.ARM64.AddValidatorToRegistry.machine
abbrev stepBound := Lantern.Proofs.ARM64.AddValidatorToRegistry.stepBound

theorem equal : Lantern.Reference.AddValidatorToRegistry.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.AddValidatorToRegistry.equal

theorem publicTrace : Lantern.Reference.AddValidatorToRegistry.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.AddValidatorToRegistry.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AddValidatorToRegistry.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.AddValidatorToRegistry.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.AddValidatorToRegistry.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.AddValidatorToRegistry.spec.entry m a → Lantern.Reference.AddValidatorToRegistry.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.AddValidatorToRegistry.spec.readable m a p → ¬Lantern.Reference.AddValidatorToRegistry.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.AddValidatorToRegistry.controlExecution e f xs → Lantern.Proofs.ARM64.AddValidatorToRegistry.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.AddValidatorToRegistry.controlTrace

end Lantern.ARM64.lantern_add_validator_to_registry
