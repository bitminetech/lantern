import LanternReference.VerifyAttestationPayloadStatus
import LanternProofs.RISCV64.VerifyAttestationPayloadStatus

noncomputable section

namespace Lantern.RISCV64.lantern_verify_attestation_payload_status

abbrev machine := Lantern.RISCV64.VerifyAttestationPayloadStatus.machine
abbrev stepBound := Lantern.RISCV64.VerifyAttestationPayloadStatus.stepBound

theorem equal : Lantern.Reference.VerifyAttestationPayloadStatus.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.VerifyAttestationPayloadStatus.equal

theorem publicTrace : Lantern.Reference.VerifyAttestationPayloadStatus.spec.PublicTrace machine :=
  Lantern.RISCV64.VerifyAttestationPayloadStatus.publicTrace

theorem controlTrace : Lantern.Reference.VerifyAttestationPayloadStatus.ControlTrace machine
    Lantern.RISCV64.VerifyAttestationPayloadStatus.controlExecution :=
  Lantern.RISCV64.VerifyAttestationPayloadStatus.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.VerifyAttestationPayloadStatus.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.VerifyAttestationPayloadStatus.nonVacuity

end Lantern.RISCV64.lantern_verify_attestation_payload_status
