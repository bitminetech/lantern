import LanternReference.NextForkEpoch
import LanternProofs.X86_64.NextForkEpoch

namespace Lantern.X86_64.lantern_next_fork_epoch

abbrev machine := Lantern.X86_64.NextForkEpoch.machine
abbrev stepBound := Lantern.X86_64.NextForkEpoch.stepBound

theorem equal : Lantern.Reference.NextForkEpoch.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NextForkEpoch.equal

theorem publicTrace : Lantern.Reference.NextForkEpoch.spec.PublicTrace machine :=
  Lantern.X86_64.NextForkEpoch.publicTrace

theorem controlTrace : Lantern.Reference.NextForkEpoch.ControlTrace machine
    Lantern.X86_64.NextForkEpoch.controlExecution :=
  Lantern.X86_64.NextForkEpoch.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NextForkEpoch.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NextForkEpoch.nonVacuity

end Lantern.X86_64.lantern_next_fork_epoch
