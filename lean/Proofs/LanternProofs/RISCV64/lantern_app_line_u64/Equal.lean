import LanternReference.AppLineU64
import LanternProofs.RISCV64.AppLineU64

noncomputable section

namespace Lantern.RISCV64.lantern_app_line_u64

abbrev machine := Lantern.RISCV64.AppLineU64.machine
abbrev stepBound := Lantern.RISCV64.AppLineU64.stepBound

theorem equal : Lantern.Reference.AppLineU64.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppLineU64.equal

theorem publicTrace : Lantern.Reference.AppLineU64.spec.PublicTrace machine :=
  Lantern.RISCV64.AppLineU64.publicTrace

theorem controlTrace : Lantern.Reference.AppLineU64.ControlTrace machine
    Lantern.RISCV64.AppLineU64.controlExecution :=
  Lantern.RISCV64.AppLineU64.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineU64.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppLineU64.nonVacuity

end Lantern.RISCV64.lantern_app_line_u64
