import LanternReference.VerifyAttestationPayloadStatus
import LanternProofs.ARM64.VerifyAttestationPayloadStatus

namespace Lantern.ARM64.lantern_verify_attestation_payload_status

abbrev machine := Lantern.ARM64.VerifyAttestationPayloadStatus.machine
abbrev stepBound := Lantern.ARM64.VerifyAttestationPayloadStatus.stepBound

theorem equal : Lantern.Reference.VerifyAttestationPayloadStatus.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.VerifyAttestationPayloadStatus.equal

theorem publicTrace : Lantern.Reference.VerifyAttestationPayloadStatus.spec.PublicTrace machine :=
  Lantern.ARM64.VerifyAttestationPayloadStatus.publicTrace

theorem controlTrace : Lantern.Reference.VerifyAttestationPayloadStatus.ControlTrace machine
    Lantern.ARM64.VerifyAttestationPayloadStatus.controlExecution :=
  Lantern.ARM64.VerifyAttestationPayloadStatus.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.VerifyAttestationPayloadStatus.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.VerifyAttestationPayloadStatus.nonVacuity

end Lantern.ARM64.lantern_verify_attestation_payload_status
