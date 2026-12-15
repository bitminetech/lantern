import LanternReference.AppLineText
import LanternProofs.X86_64.AppLineText

namespace Lantern.X86_64.lantern_app_line_text

abbrev machine := Lantern.X86_64.AppLineText.machine
abbrev stepBound := Lantern.X86_64.AppLineText.stepBound

theorem equal : Lantern.Reference.AppLineText.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppLineText.equal

theorem publicTrace : Lantern.Reference.AppLineText.spec.PublicTrace machine :=
  Lantern.X86_64.AppLineText.publicTrace

theorem controlTrace : Lantern.Reference.AppLineText.ControlTrace machine
    Lantern.X86_64.AppLineText.controlExecution :=
  Lantern.X86_64.AppLineText.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineText.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppLineText.nonVacuity

end Lantern.X86_64.lantern_app_line_text
