import LanternReference.GetIndexedPayloadAttestation
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Public
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Witness

noncomputable section

namespace Lantern.X86_64.lantern_get_indexed_payload_attestation

abbrev machine := Lantern.Proofs.X86_64.GetIndexedPayloadAttestation.machine
abbrev stepBound := Lantern.Proofs.X86_64.GetIndexedPayloadAttestation.stepBound

theorem equal : Lantern.Reference.GetIndexedPayloadAttestation.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.GetIndexedPayloadAttestation.equal

theorem publicTrace : Lantern.Reference.GetIndexedPayloadAttestation.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.GetIndexedPayloadAttestation.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetIndexedPayloadAttestation.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.GetIndexedPayloadAttestation.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetIndexedPayloadAttestation.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetIndexedPayloadAttestation.spec.entry m a → Lantern.Reference.GetIndexedPayloadAttestation.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetIndexedPayloadAttestation.spec.readable m a p → ¬Lantern.Reference.GetIndexedPayloadAttestation.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.GetIndexedPayloadAttestation.controlExecution e f xs → Lantern.Proofs.X86_64.GetIndexedPayloadAttestation.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.GetIndexedPayloadAttestation.controlTrace

end Lantern.X86_64.lantern_get_indexed_payload_attestation
