import LanternReference.AttestationScore.Agreement
import LanternProofs.ARM64.AttestationScore

namespace Lantern.ARM64.lantern_attestation_score

abbrev machine := Lantern.ARM64.AttestationScore.machine
abbrev stepBound := Lantern.ARM64.AttestationScore.stepBound

theorem equal : Lantern.Reference.AttestationScore.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AttestationScore.equal

theorem publicTrace : Lantern.Reference.AttestationScore.spec.PublicTrace machine :=
  Lantern.ARM64.AttestationScore.publicTrace

theorem controlTrace : Lantern.Reference.AttestationScore.ControlTrace machine
    Lantern.ARM64.AttestationScore.controlExecution :=
  Lantern.ARM64.AttestationScore.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AttestationScore.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AttestationScore.nonVacuity

end Lantern.ARM64.lantern_attestation_score
