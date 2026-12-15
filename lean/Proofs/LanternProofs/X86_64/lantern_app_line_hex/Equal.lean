import LanternReference.AppLineHex
import LanternProofs.X86_64.AppLineHex

namespace Lantern.X86_64.lantern_app_line_hex

abbrev machine := Lantern.X86_64.AppLineHex.machine
abbrev stepBound := Lantern.X86_64.AppLineHex.stepBound

theorem equal : Lantern.Reference.AppLineHex.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppLineHex.equal

theorem publicTrace : Lantern.Reference.AppLineHex.spec.PublicTrace machine :=
  Lantern.X86_64.AppLineHex.publicTrace

theorem controlTrace : Lantern.Reference.AppLineHex.ControlTrace machine
    Lantern.X86_64.AppLineHex.controlExecution :=
  Lantern.X86_64.AppLineHex.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineHex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppLineHex.nonVacuity

end Lantern.X86_64.lantern_app_line_hex
