import LanternReference.StateCopySize
import LanternProofs.ARM64.StateCopySize

namespace Lantern.ARM64.lantern_beacon_state_copy_size

abbrev machine := Lantern.ARM64.StateCopySize.machine
abbrev stepBound := Lantern.ARM64.StateCopySize.stepBound

theorem equal : Lantern.Reference.StateCopySize.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.StateCopySize.equal

theorem publicTrace : Lantern.Reference.StateCopySize.spec.PublicTrace machine :=
  Lantern.ARM64.StateCopySize.publicTrace

theorem controlTrace : Lantern.Reference.StateCopySize.ControlTrace machine
    Lantern.ARM64.StateCopySize.controlExecution :=
  Lantern.ARM64.StateCopySize.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StateCopySize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.StateCopySize.nonVacuity

end Lantern.ARM64.lantern_beacon_state_copy_size
