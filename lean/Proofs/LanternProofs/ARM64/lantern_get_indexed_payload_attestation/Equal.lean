import LanternReference.GetIndexedPayloadAttestation
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Public
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Witness

noncomputable section

namespace Lantern.ARM64.lantern_get_indexed_payload_attestation

abbrev machine := Lantern.Proofs.ARM64.GetIndexedPayloadAttestation.machine
abbrev stepBound := Lantern.Proofs.ARM64.GetIndexedPayloadAttestation.stepBound

theorem equal : Lantern.Reference.GetIndexedPayloadAttestation.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.GetIndexedPayloadAttestation.equal

theorem publicTrace : Lantern.Reference.GetIndexedPayloadAttestation.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.GetIndexedPayloadAttestation.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetIndexedPayloadAttestation.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.GetIndexedPayloadAttestation.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetIndexedPayloadAttestation.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetIndexedPayloadAttestation.spec.entry m a → Lantern.Reference.GetIndexedPayloadAttestation.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetIndexedPayloadAttestation.spec.readable m a p → ¬Lantern.Reference.GetIndexedPayloadAttestation.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.GetIndexedPayloadAttestation.controlExecution e f xs → Lantern.Proofs.ARM64.GetIndexedPayloadAttestation.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.GetIndexedPayloadAttestation.controlTrace

end Lantern.ARM64.lantern_get_indexed_payload_attestation
