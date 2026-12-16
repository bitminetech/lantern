import LanternReference.AppDigits
import LanternProofs.X86_64.AppDigits

namespace Lantern.X86_64.lantern_app_digits

abbrev machine := Lantern.X86_64.AppDigits.machine
abbrev stepBound := Lantern.X86_64.AppDigits.stepBound

theorem equal : Lantern.Reference.AppDigits.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppDigits.equal

theorem publicTrace : Lantern.Reference.AppDigits.spec.PublicTrace machine :=
  Lantern.X86_64.AppDigits.publicTrace

theorem controlTrace : Lantern.Reference.AppDigits.ControlTrace machine
    Lantern.X86_64.AppDigits.controlExecution :=
  Lantern.X86_64.AppDigits.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDigits.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppDigits.nonVacuity

end Lantern.X86_64.lantern_app_digits
