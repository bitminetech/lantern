import LanternReference.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Public
import LanternProofs.RISCV64.AddBuilderToRegistry.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_add_builder_to_registry

abbrev machine := Lantern.Proofs.RISCV64.AddBuilderToRegistry.machine
abbrev stepBound := Lantern.Proofs.RISCV64.AddBuilderToRegistry.stepBound

theorem equal : Lantern.Reference.AddBuilderToRegistry.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.AddBuilderToRegistry.equal

theorem publicTrace : Lantern.Reference.AddBuilderToRegistry.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.AddBuilderToRegistry.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AddBuilderToRegistry.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.AddBuilderToRegistry.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.AddBuilderToRegistry.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.AddBuilderToRegistry.spec.entry m a → Lantern.Reference.AddBuilderToRegistry.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.AddBuilderToRegistry.spec.readable m a p → ¬Lantern.Reference.AddBuilderToRegistry.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.AddBuilderToRegistry.controlExecution e f xs → Lantern.Proofs.RISCV64.AddBuilderToRegistry.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.AddBuilderToRegistry.controlTrace

end Lantern.RISCV64.lantern_add_builder_to_registry
