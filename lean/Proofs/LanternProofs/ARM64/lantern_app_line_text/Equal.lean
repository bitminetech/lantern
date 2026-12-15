import LanternReference.AppLineText
import LanternProofs.ARM64.AppLineText

namespace Lantern.ARM64.lantern_app_line_text

abbrev machine := Lantern.ARM64.AppLineText.machine
abbrev stepBound := Lantern.ARM64.AppLineText.stepBound

theorem equal : Lantern.Reference.AppLineText.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppLineText.equal

theorem publicTrace : Lantern.Reference.AppLineText.spec.PublicTrace machine :=
  Lantern.ARM64.AppLineText.publicTrace

theorem controlTrace : Lantern.Reference.AppLineText.ControlTrace machine
    Lantern.ARM64.AppLineText.controlExecution :=
  Lantern.ARM64.AppLineText.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineText.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppLineText.nonVacuity

end Lantern.ARM64.lantern_app_line_text
