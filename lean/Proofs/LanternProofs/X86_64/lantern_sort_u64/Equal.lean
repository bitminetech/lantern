import LanternReference.SortU64
import LanternProofs.X86_64.SortU64

namespace Lantern.X86_64.lantern_sort_u64

abbrev machine := Lantern.X86_64.SortU64.machine
abbrev stepBound := Lantern.X86_64.SortU64.stepBound

theorem equal : Lantern.Reference.SortU64.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SortU64.equal

theorem publicTrace : Lantern.Reference.SortU64.spec.PublicTrace machine :=
  Lantern.X86_64.SortU64.publicTrace

theorem controlTrace : Lantern.Reference.SortU64.ControlTrace machine
    Lantern.X86_64.SortU64.controlExecution :=
  Lantern.X86_64.SortU64.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SortU64.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SortU64.nonVacuity

end Lantern.X86_64.lantern_sort_u64
