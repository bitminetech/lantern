import LanternReference.AppLineU64
import LanternProofs.ARM64.AppLineU64

namespace Lantern.ARM64.lantern_app_line_u64

abbrev machine := Lantern.ARM64.AppLineU64.machine
abbrev stepBound := Lantern.ARM64.AppLineU64.stepBound

theorem equal : Lantern.Reference.AppLineU64.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppLineU64.equal

theorem publicTrace : Lantern.Reference.AppLineU64.spec.PublicTrace machine :=
  Lantern.ARM64.AppLineU64.publicTrace

theorem controlTrace : Lantern.Reference.AppLineU64.ControlTrace machine
    Lantern.ARM64.AppLineU64.controlExecution :=
  Lantern.ARM64.AppLineU64.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineU64.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppLineU64.nonVacuity

end Lantern.ARM64.lantern_app_line_u64
