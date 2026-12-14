import LanternReference.CommitteeFraction
import LanternProofs.RISCV64.CommitteeFraction

noncomputable section

namespace Lantern.RISCV64.lantern_committee_fraction

abbrev machine := Lantern.RISCV64.CommitteeFraction.machine
abbrev stepBound := Lantern.RISCV64.CommitteeFraction.stepBound

theorem equal : Lantern.Reference.CommitteeFraction.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.CommitteeFraction.equal

theorem publicTrace : Lantern.Reference.CommitteeFraction.spec.PublicTrace machine :=
  Lantern.RISCV64.CommitteeFraction.publicTrace

theorem controlTrace : Lantern.Reference.CommitteeFraction.ControlTrace machine
    Lantern.RISCV64.CommitteeFraction.controlExecution :=
  Lantern.RISCV64.CommitteeFraction.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CommitteeFraction.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.CommitteeFraction.nonVacuity

end Lantern.RISCV64.lantern_committee_fraction
