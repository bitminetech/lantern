import LanternReference.AppDigits
import LanternProofs.ARM64.AppDigits

namespace Lantern.ARM64.lantern_app_digits

abbrev machine := Lantern.ARM64.AppDigits.machine
abbrev stepBound := Lantern.ARM64.AppDigits.stepBound

theorem equal : Lantern.Reference.AppDigits.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppDigits.equal

theorem publicTrace : Lantern.Reference.AppDigits.spec.PublicTrace machine :=
  Lantern.ARM64.AppDigits.publicTrace

theorem controlTrace : Lantern.Reference.AppDigits.ControlTrace machine
    Lantern.ARM64.AppDigits.controlExecution :=
  Lantern.ARM64.AppDigits.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDigits.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppDigits.nonVacuity

end Lantern.ARM64.lantern_app_digits
