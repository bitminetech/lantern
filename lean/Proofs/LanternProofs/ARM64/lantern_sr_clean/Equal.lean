import LanternReference.SrClean
import LanternProofs.ARM64.SrClean

namespace Lantern.ARM64.lantern_sr_clean

abbrev machine := Lantern.ARM64.SrClean.machine
abbrev stepBound := Lantern.ARM64.SrClean.stepBound

theorem equal : Lantern.Reference.SrClean.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SrClean.equal

theorem publicTrace : Lantern.Reference.SrClean.spec.PublicTrace machine :=
  Lantern.ARM64.SrClean.publicTrace

theorem controlTrace : Lantern.Reference.SrClean.ControlTrace machine
    Lantern.ARM64.SrClean.controlExecution :=
  Lantern.ARM64.SrClean.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SrClean.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SrClean.nonVacuity

end Lantern.ARM64.lantern_sr_clean
