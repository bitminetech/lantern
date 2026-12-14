import LanternReference.UpgradeBuilderCount
import LanternProofs.RISCV64.UpgradeBuilderCount

noncomputable section

namespace Lantern.RISCV64.lantern_upgrade_builder_count

abbrev machine := Lantern.RISCV64.UpgradeBuilderCount.machine
abbrev stepBound := Lantern.RISCV64.UpgradeBuilderCount.stepBound

theorem equal : Lantern.Reference.UpgradeBuilderCount.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.UpgradeBuilderCount.equal

theorem publicTrace : Lantern.Reference.UpgradeBuilderCount.spec.PublicTrace machine :=
  Lantern.RISCV64.UpgradeBuilderCount.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeBuilderCount.ControlTrace machine
    Lantern.RISCV64.UpgradeBuilderCount.controlExecution :=
  Lantern.RISCV64.UpgradeBuilderCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeBuilderCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.UpgradeBuilderCount.nonVacuity

end Lantern.RISCV64.lantern_upgrade_builder_count
