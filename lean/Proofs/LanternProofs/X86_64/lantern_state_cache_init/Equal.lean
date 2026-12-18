import LanternReference.StateCacheInit
import LanternProofs.X86_64.StateCacheInit

namespace Lantern.X86_64.lantern_state_cache_init

abbrev machine := Lantern.X86_64.StateCacheInit.machine
abbrev stepBound := Lantern.X86_64.StateCacheInit.stepBound

theorem equal : Lantern.Reference.StateCacheInit.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.StateCacheInit.equal

theorem publicTrace : Lantern.Reference.StateCacheInit.spec.PublicTrace machine :=
  Lantern.X86_64.StateCacheInit.publicTrace

theorem controlTrace : Lantern.Reference.StateCacheInit.ControlTrace machine
    Lantern.X86_64.StateCacheInit.controlExecution :=
  Lantern.X86_64.StateCacheInit.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StateCacheInit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.StateCacheInit.nonVacuity

end Lantern.X86_64.lantern_state_cache_init
