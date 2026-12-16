import LanternReference.NodeEntryServing
import LanternProofs.RISCV64.NodeEntryServing.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_node_entry_serving

abbrev machine := Lantern.Proofs.RISCV64.NodeEntryServing.machine
abbrev stepBound := Lantern.Proofs.RISCV64.NodeEntryServing.stepBound

theorem equal : Lantern.Reference.NodeEntryServing.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.NodeEntryServing.equal

theorem publicTrace : Lantern.Reference.NodeEntryServing.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.NodeEntryServing.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEntryServing.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.NodeEntryServing.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.NodeEntryServing.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.NodeEntryServing.spec.entry m a → Lantern.Reference.NodeEntryServing.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.NodeEntryServing.spec.readable m a p → ¬Lantern.Reference.NodeEntryServing.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.NodeEntryServing.controlExecution e f xs → Lantern.Proofs.RISCV64.NodeEntryServing.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.NodeEntryServing.controlTrace

end Lantern.RISCV64.lantern_node_entry_serving
