import LanternReference.StateCacheInit
import LanternProofs.ARM64.StateCacheInit

namespace Lantern.ARM64.lantern_state_cache_init

abbrev machine := Lantern.ARM64.StateCacheInit.machine
abbrev stepBound := Lantern.ARM64.StateCacheInit.stepBound

theorem equal : Lantern.Reference.StateCacheInit.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.StateCacheInit.equal

theorem publicTrace : Lantern.Reference.StateCacheInit.spec.PublicTrace machine :=
  Lantern.ARM64.StateCacheInit.publicTrace

theorem controlTrace : Lantern.Reference.StateCacheInit.ControlTrace machine
    Lantern.ARM64.StateCacheInit.controlExecution :=
  Lantern.ARM64.StateCacheInit.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StateCacheInit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.StateCacheInit.nonVacuity

end Lantern.ARM64.lantern_state_cache_init
