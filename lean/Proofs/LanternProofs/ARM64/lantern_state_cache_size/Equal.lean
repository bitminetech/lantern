import LanternReference.StateCacheSize
import LanternProofs.ARM64.StateCacheSize

namespace Lantern.ARM64.lantern_state_cache_size

abbrev machine := Lantern.ARM64.StateCacheSize.machine
abbrev stepBound := Lantern.ARM64.StateCacheSize.stepBound

theorem equal : Lantern.Reference.StateCacheSize.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.StateCacheSize.equal

theorem publicTrace : Lantern.Reference.StateCacheSize.spec.PublicTrace machine :=
  Lantern.ARM64.StateCacheSize.publicTrace

theorem controlTrace : Lantern.Reference.StateCacheSize.ControlTrace machine
    Lantern.ARM64.StateCacheSize.controlExecution :=
  Lantern.ARM64.StateCacheSize.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StateCacheSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.StateCacheSize.nonVacuity

end Lantern.ARM64.lantern_state_cache_size
