import LanternReference.SortByEligibility
import LanternProofs.X86_64.SortByEligibility

namespace Lantern.X86_64.lantern_sort_by_eligibility

abbrev machine := Lantern.X86_64.SortByEligibility.machine
abbrev stepBound := Lantern.X86_64.SortByEligibility.stepBound

theorem equal : Lantern.Reference.SortByEligibility.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SortByEligibility.equal

theorem publicTrace : Lantern.Reference.SortByEligibility.spec.PublicTrace machine :=
  Lantern.X86_64.SortByEligibility.publicTrace

theorem controlTrace : Lantern.Reference.SortByEligibility.ControlTrace machine
    Lantern.X86_64.SortByEligibility.controlExecution :=
  Lantern.X86_64.SortByEligibility.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SortByEligibility.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SortByEligibility.nonVacuity

end Lantern.X86_64.lantern_sort_by_eligibility
