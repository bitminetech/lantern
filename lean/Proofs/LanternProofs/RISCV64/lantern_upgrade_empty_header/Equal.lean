import LanternReference.UpgradeEmptyHeader
import LanternProofs.RISCV64.UpgradeEmptyHeader

noncomputable section

namespace Lantern.RISCV64.lantern_upgrade_empty_header

abbrev machine := Lantern.RISCV64.UpgradeEmptyHeader.machine
abbrev stepBound := Lantern.RISCV64.UpgradeEmptyHeader.stepBound

theorem equal : Lantern.Reference.UpgradeEmptyHeader.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.UpgradeEmptyHeader.equal

theorem publicTrace : Lantern.Reference.UpgradeEmptyHeader.spec.PublicTrace machine :=
  Lantern.RISCV64.UpgradeEmptyHeader.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeEmptyHeader.ControlTrace machine
    Lantern.RISCV64.UpgradeEmptyHeader.controlExecution :=
  Lantern.RISCV64.UpgradeEmptyHeader.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeEmptyHeader.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.UpgradeEmptyHeader.nonVacuity

end Lantern.RISCV64.lantern_upgrade_empty_header
