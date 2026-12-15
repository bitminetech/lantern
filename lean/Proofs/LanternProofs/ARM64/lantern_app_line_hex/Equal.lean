import LanternReference.AppLineHex
import LanternProofs.ARM64.AppLineHex

namespace Lantern.ARM64.lantern_app_line_hex

abbrev machine := Lantern.ARM64.AppLineHex.machine
abbrev stepBound := Lantern.ARM64.AppLineHex.stepBound

theorem equal : Lantern.Reference.AppLineHex.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppLineHex.equal

theorem publicTrace : Lantern.Reference.AppLineHex.spec.PublicTrace machine :=
  Lantern.ARM64.AppLineHex.publicTrace

theorem controlTrace : Lantern.Reference.AppLineHex.ControlTrace machine
    Lantern.ARM64.AppLineHex.controlExecution :=
  Lantern.ARM64.AppLineHex.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineHex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppLineHex.nonVacuity

end Lantern.ARM64.lantern_app_line_hex
