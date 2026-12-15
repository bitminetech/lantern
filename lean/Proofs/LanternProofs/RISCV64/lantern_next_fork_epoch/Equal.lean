import LanternReference.NextForkEpoch
import LanternProofs.RISCV64.NextForkEpoch

noncomputable section

namespace Lantern.RISCV64.lantern_next_fork_epoch

abbrev machine := Lantern.RISCV64.NextForkEpoch.machine
abbrev stepBound := Lantern.RISCV64.NextForkEpoch.stepBound

theorem equal : Lantern.Reference.NextForkEpoch.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NextForkEpoch.equal

theorem publicTrace : Lantern.Reference.NextForkEpoch.spec.PublicTrace machine :=
  Lantern.RISCV64.NextForkEpoch.publicTrace

theorem controlTrace : Lantern.Reference.NextForkEpoch.ControlTrace machine
    Lantern.RISCV64.NextForkEpoch.controlExecution :=
  Lantern.RISCV64.NextForkEpoch.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NextForkEpoch.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NextForkEpoch.nonVacuity

end Lantern.RISCV64.lantern_next_fork_epoch
