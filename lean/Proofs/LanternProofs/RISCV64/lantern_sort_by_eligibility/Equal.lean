import LanternReference.SortByEligibility
import LanternProofs.RISCV64.SortByEligibility

noncomputable section

namespace Lantern.RISCV64.lantern_sort_by_eligibility

abbrev machine := Lantern.RISCV64.SortByEligibility.machine
abbrev stepBound := Lantern.RISCV64.SortByEligibility.stepBound

theorem equal : Lantern.Reference.SortByEligibility.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.SortByEligibility.equal

theorem publicTrace : Lantern.Reference.SortByEligibility.spec.PublicTrace machine :=
  Lantern.RISCV64.SortByEligibility.publicTrace

theorem controlTrace : Lantern.Reference.SortByEligibility.ControlTrace machine
    Lantern.RISCV64.SortByEligibility.controlExecution :=
  Lantern.RISCV64.SortByEligibility.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SortByEligibility.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.SortByEligibility.nonVacuity

end Lantern.RISCV64.lantern_sort_by_eligibility
