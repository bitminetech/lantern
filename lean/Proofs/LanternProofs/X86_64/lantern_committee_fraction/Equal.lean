import LanternReference.CommitteeFraction
import LanternProofs.X86_64.CommitteeFraction

namespace Lantern.X86_64.lantern_committee_fraction

abbrev machine := Lantern.X86_64.CommitteeFraction.machine
abbrev stepBound := Lantern.X86_64.CommitteeFraction.stepBound

theorem equal : Lantern.Reference.CommitteeFraction.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.CommitteeFraction.equal

theorem publicTrace : Lantern.Reference.CommitteeFraction.spec.PublicTrace machine :=
  Lantern.X86_64.CommitteeFraction.publicTrace

theorem controlTrace : Lantern.Reference.CommitteeFraction.ControlTrace machine
    Lantern.X86_64.CommitteeFraction.controlExecution :=
  Lantern.X86_64.CommitteeFraction.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CommitteeFraction.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.CommitteeFraction.nonVacuity

end Lantern.X86_64.lantern_committee_fraction
