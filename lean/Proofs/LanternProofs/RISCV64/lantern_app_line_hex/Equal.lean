import LanternReference.AppLineHex
import LanternProofs.RISCV64.AppLineHex

noncomputable section

namespace Lantern.RISCV64.lantern_app_line_hex

abbrev machine := Lantern.RISCV64.AppLineHex.machine
abbrev stepBound := Lantern.RISCV64.AppLineHex.stepBound

theorem equal : Lantern.Reference.AppLineHex.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppLineHex.equal

theorem publicTrace : Lantern.Reference.AppLineHex.spec.PublicTrace machine :=
  Lantern.RISCV64.AppLineHex.publicTrace

theorem controlTrace : Lantern.Reference.AppLineHex.ControlTrace machine
    Lantern.RISCV64.AppLineHex.controlExecution :=
  Lantern.RISCV64.AppLineHex.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineHex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppLineHex.nonVacuity

end Lantern.RISCV64.lantern_app_line_hex
