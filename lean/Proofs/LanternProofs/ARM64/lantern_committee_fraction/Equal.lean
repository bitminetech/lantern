import LanternReference.CommitteeFraction
import LanternProofs.ARM64.CommitteeFraction

namespace Lantern.ARM64.lantern_committee_fraction

abbrev machine := Lantern.ARM64.CommitteeFraction.machine
abbrev stepBound := Lantern.ARM64.CommitteeFraction.stepBound

theorem equal : Lantern.Reference.CommitteeFraction.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.CommitteeFraction.equal

theorem publicTrace : Lantern.Reference.CommitteeFraction.spec.PublicTrace machine :=
  Lantern.ARM64.CommitteeFraction.publicTrace

theorem controlTrace : Lantern.Reference.CommitteeFraction.ControlTrace machine
    Lantern.ARM64.CommitteeFraction.controlExecution :=
  Lantern.ARM64.CommitteeFraction.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CommitteeFraction.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.CommitteeFraction.nonVacuity

end Lantern.ARM64.lantern_committee_fraction
