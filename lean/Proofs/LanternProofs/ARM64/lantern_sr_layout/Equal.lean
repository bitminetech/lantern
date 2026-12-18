import LanternReference.SrLayout
import LanternProofs.ARM64.SrLayout

namespace Lantern.ARM64.lantern_sr_layout

abbrev machine := Lantern.ARM64.SrLayout.machine
abbrev stepBound := Lantern.ARM64.SrLayout.stepBound

theorem equal : Lantern.Reference.SrLayout.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SrLayout.equal

theorem publicTrace : Lantern.Reference.SrLayout.spec.PublicTrace machine :=
  Lantern.ARM64.SrLayout.publicTrace

theorem controlTrace : Lantern.Reference.SrLayout.ControlTrace machine
    Lantern.ARM64.SrLayout.controlExecution :=
  Lantern.ARM64.SrLayout.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SrLayout.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SrLayout.nonVacuity

end Lantern.ARM64.lantern_sr_layout
