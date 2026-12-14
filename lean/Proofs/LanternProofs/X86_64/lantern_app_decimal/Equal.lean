import LanternReference.AppDecimal
import LanternProofs.X86_64.AppDecimal

namespace Lantern.X86_64.lantern_app_decimal

abbrev machine := Lantern.X86_64.AppDecimal.machine
abbrev stepBound := Lantern.X86_64.AppDecimal.stepBound

theorem equal : Lantern.Reference.AppDecimal.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppDecimal.equal

theorem publicTrace : Lantern.Reference.AppDecimal.spec.PublicTrace machine :=
  Lantern.X86_64.AppDecimal.publicTrace

theorem controlTrace : Lantern.Reference.AppDecimal.ControlTrace machine
    Lantern.X86_64.AppDecimal.controlExecution :=
  Lantern.X86_64.AppDecimal.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDecimal.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppDecimal.nonVacuity

end Lantern.X86_64.lantern_app_decimal
