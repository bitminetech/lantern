import LanternReference.NodeEntryServing
import LanternProofs.ARM64.NodeEntryServing.Witness

noncomputable section

namespace Lantern.ARM64.lantern_node_entry_serving

abbrev machine := Lantern.Proofs.ARM64.NodeEntryServing.machine
abbrev stepBound := Lantern.Proofs.ARM64.NodeEntryServing.stepBound

theorem equal : Lantern.Reference.NodeEntryServing.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.NodeEntryServing.equal

theorem publicTrace : Lantern.Reference.NodeEntryServing.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.NodeEntryServing.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEntryServing.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.NodeEntryServing.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.NodeEntryServing.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.NodeEntryServing.spec.entry m a → Lantern.Reference.NodeEntryServing.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.NodeEntryServing.spec.readable m a p → ¬Lantern.Reference.NodeEntryServing.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.NodeEntryServing.controlExecution e f xs → Lantern.Proofs.ARM64.NodeEntryServing.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.NodeEntryServing.controlTrace

end Lantern.ARM64.lantern_node_entry_serving
