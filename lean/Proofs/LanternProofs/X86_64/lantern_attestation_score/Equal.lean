import LanternReference.AttestationScore.Agreement
import LanternProofs.X86_64.AttestationScore

namespace Lantern.X86_64.lantern_attestation_score

abbrev machine := Lantern.X86_64.AttestationScore.machine
abbrev stepBound := Lantern.X86_64.AttestationScore.stepBound

theorem equal : Lantern.Reference.AttestationScore.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AttestationScore.equal

theorem publicTrace : Lantern.Reference.AttestationScore.spec.PublicTrace machine :=
  Lantern.X86_64.AttestationScore.publicTrace

theorem controlTrace : Lantern.Reference.AttestationScore.ControlTrace machine
    Lantern.X86_64.AttestationScore.controlExecution :=
  Lantern.X86_64.AttestationScore.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AttestationScore.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AttestationScore.nonVacuity

end Lantern.X86_64.lantern_attestation_score
