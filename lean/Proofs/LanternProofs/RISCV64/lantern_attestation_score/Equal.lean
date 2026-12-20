import LanternReference.AttestationScore.Agreement
import LanternProofs.RISCV64.AttestationScore

noncomputable section

namespace Lantern.RISCV64.lantern_attestation_score

abbrev machine := Lantern.Proofs.RISCV64.AttestationScore.machine
abbrev stepBound := Lantern.Proofs.RISCV64.AttestationScore.stepBound

theorem equal : Lantern.Reference.AttestationScore.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.AttestationScore.equal

theorem publicTrace : Lantern.Reference.AttestationScore.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.AttestationScore.publicTrace

theorem controlTrace : Lantern.Reference.AttestationScore.ControlTrace machine
    Lantern.Proofs.RISCV64.AttestationScore.controlExecution :=
  Lantern.Proofs.RISCV64.AttestationScore.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AttestationScore.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.AttestationScore.nonVacuity

end Lantern.RISCV64.lantern_attestation_score
