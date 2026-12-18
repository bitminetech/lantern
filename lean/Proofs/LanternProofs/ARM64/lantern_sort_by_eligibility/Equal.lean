import LanternReference.SortByEligibility
import LanternProofs.ARM64.SortByEligibility

namespace Lantern.ARM64.lantern_sort_by_eligibility

abbrev machine := Lantern.ARM64.SortByEligibility.machine
abbrev stepBound := Lantern.ARM64.SortByEligibility.stepBound

theorem equal : Lantern.Reference.SortByEligibility.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SortByEligibility.equal

theorem publicTrace : Lantern.Reference.SortByEligibility.spec.PublicTrace machine :=
  Lantern.ARM64.SortByEligibility.publicTrace

theorem controlTrace : Lantern.Reference.SortByEligibility.ControlTrace machine
    Lantern.ARM64.SortByEligibility.controlExecution :=
  Lantern.ARM64.SortByEligibility.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SortByEligibility.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SortByEligibility.nonVacuity

end Lantern.ARM64.lantern_sort_by_eligibility
