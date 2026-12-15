import LanternReference.AppLineU64
import LanternProofs.X86_64.AppLineU64

namespace Lantern.X86_64.lantern_app_line_u64

abbrev machine := Lantern.X86_64.AppLineU64.machine
abbrev stepBound := Lantern.X86_64.AppLineU64.stepBound

theorem equal : Lantern.Reference.AppLineU64.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppLineU64.equal

theorem publicTrace : Lantern.Reference.AppLineU64.spec.PublicTrace machine :=
  Lantern.X86_64.AppLineU64.publicTrace

theorem controlTrace : Lantern.Reference.AppLineU64.ControlTrace machine
    Lantern.X86_64.AppLineU64.controlExecution :=
  Lantern.X86_64.AppLineU64.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineU64.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppLineU64.nonVacuity

end Lantern.X86_64.lantern_app_line_u64
