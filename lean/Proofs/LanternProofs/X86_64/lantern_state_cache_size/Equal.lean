import LanternReference.StateCacheSize
import LanternProofs.X86_64.StateCacheSize

namespace Lantern.X86_64.lantern_state_cache_size

abbrev machine := Lantern.X86_64.StateCacheSize.machine
abbrev stepBound := Lantern.X86_64.StateCacheSize.stepBound

theorem equal : Lantern.Reference.StateCacheSize.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.StateCacheSize.equal

theorem publicTrace : Lantern.Reference.StateCacheSize.spec.PublicTrace machine :=
  Lantern.X86_64.StateCacheSize.publicTrace

theorem controlTrace : Lantern.Reference.StateCacheSize.ControlTrace machine
    Lantern.X86_64.StateCacheSize.controlExecution :=
  Lantern.X86_64.StateCacheSize.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StateCacheSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.StateCacheSize.nonVacuity

end Lantern.X86_64.lantern_state_cache_size
