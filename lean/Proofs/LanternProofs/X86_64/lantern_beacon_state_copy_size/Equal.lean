import LanternReference.StateCopySize
import LanternProofs.X86_64.StateCopySize

namespace Lantern.X86_64.lantern_beacon_state_copy_size

abbrev machine := Lantern.X86_64.StateCopySize.machine
abbrev stepBound := Lantern.X86_64.StateCopySize.stepBound

theorem equal : Lantern.Reference.StateCopySize.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.StateCopySize.equal

theorem publicTrace : Lantern.Reference.StateCopySize.spec.PublicTrace machine :=
  Lantern.X86_64.StateCopySize.publicTrace

theorem controlTrace : Lantern.Reference.StateCopySize.ControlTrace machine
    Lantern.X86_64.StateCopySize.controlExecution :=
  Lantern.X86_64.StateCopySize.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StateCopySize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.StateCopySize.nonVacuity

end Lantern.X86_64.lantern_beacon_state_copy_size
