import LanternReference.VerifyAttestationPayloadStatus
import LanternProofs.X86_64.VerifyAttestationPayloadStatus

namespace Lantern.X86_64.lantern_verify_attestation_payload_status

abbrev machine := Lantern.X86_64.VerifyAttestationPayloadStatus.machine
abbrev stepBound := Lantern.X86_64.VerifyAttestationPayloadStatus.stepBound

theorem equal : Lantern.Reference.VerifyAttestationPayloadStatus.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.VerifyAttestationPayloadStatus.equal

theorem publicTrace : Lantern.Reference.VerifyAttestationPayloadStatus.spec.PublicTrace machine :=
  Lantern.X86_64.VerifyAttestationPayloadStatus.publicTrace

theorem controlTrace : Lantern.Reference.VerifyAttestationPayloadStatus.ControlTrace machine
    Lantern.X86_64.VerifyAttestationPayloadStatus.controlExecution :=
  Lantern.X86_64.VerifyAttestationPayloadStatus.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.VerifyAttestationPayloadStatus.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.VerifyAttestationPayloadStatus.nonVacuity

end Lantern.X86_64.lantern_verify_attestation_payload_status
