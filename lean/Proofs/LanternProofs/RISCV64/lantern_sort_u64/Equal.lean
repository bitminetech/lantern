import LanternReference.SortU64
import LanternProofs.RISCV64.SortU64

noncomputable section

namespace Lantern.RISCV64.lantern_sort_u64

abbrev machine := Lantern.RISCV64.SortU64.machine
abbrev stepBound := Lantern.RISCV64.SortU64.stepBound

theorem equal : Lantern.Reference.SortU64.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.SortU64.equal

theorem publicTrace : Lantern.Reference.SortU64.spec.PublicTrace machine :=
  Lantern.RISCV64.SortU64.publicTrace

theorem controlTrace : Lantern.Reference.SortU64.ControlTrace machine
    Lantern.RISCV64.SortU64.controlExecution :=
  Lantern.RISCV64.SortU64.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SortU64.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.SortU64.nonVacuity

end Lantern.RISCV64.lantern_sort_u64
