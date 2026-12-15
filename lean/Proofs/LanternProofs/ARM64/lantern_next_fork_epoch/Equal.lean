import LanternReference.NextForkEpoch
import LanternProofs.ARM64.NextForkEpoch

namespace Lantern.ARM64.lantern_next_fork_epoch

abbrev machine := Lantern.ARM64.NextForkEpoch.machine
abbrev stepBound := Lantern.ARM64.NextForkEpoch.stepBound

theorem equal : Lantern.Reference.NextForkEpoch.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NextForkEpoch.equal

theorem publicTrace : Lantern.Reference.NextForkEpoch.spec.PublicTrace machine :=
  Lantern.ARM64.NextForkEpoch.publicTrace

theorem controlTrace : Lantern.Reference.NextForkEpoch.ControlTrace machine
    Lantern.ARM64.NextForkEpoch.controlExecution :=
  Lantern.ARM64.NextForkEpoch.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NextForkEpoch.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NextForkEpoch.nonVacuity

end Lantern.ARM64.lantern_next_fork_epoch
