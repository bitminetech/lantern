import LanternReference.AppDecimal
import LanternProofs.ARM64.AppDecimal

namespace Lantern.ARM64.lantern_app_decimal

abbrev machine := Lantern.ARM64.AppDecimal.machine
abbrev stepBound := Lantern.ARM64.AppDecimal.stepBound

theorem equal : Lantern.Reference.AppDecimal.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppDecimal.equal

theorem publicTrace : Lantern.Reference.AppDecimal.spec.PublicTrace machine :=
  Lantern.ARM64.AppDecimal.publicTrace

theorem controlTrace : Lantern.Reference.AppDecimal.ControlTrace machine
    Lantern.ARM64.AppDecimal.controlExecution :=
  Lantern.ARM64.AppDecimal.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDecimal.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppDecimal.nonVacuity

end Lantern.ARM64.lantern_app_decimal
