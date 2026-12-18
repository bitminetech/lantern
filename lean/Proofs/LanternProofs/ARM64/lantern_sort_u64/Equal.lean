import LanternReference.SortU64
import LanternProofs.ARM64.SortU64

namespace Lantern.ARM64.lantern_sort_u64

abbrev machine := Lantern.ARM64.SortU64.machine
abbrev stepBound := Lantern.ARM64.SortU64.stepBound

theorem equal : Lantern.Reference.SortU64.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SortU64.equal

theorem publicTrace : Lantern.Reference.SortU64.spec.PublicTrace machine :=
  Lantern.ARM64.SortU64.publicTrace

theorem controlTrace : Lantern.Reference.SortU64.ControlTrace machine
    Lantern.ARM64.SortU64.controlExecution :=
  Lantern.ARM64.SortU64.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SortU64.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SortU64.nonVacuity

end Lantern.ARM64.lantern_sort_u64
