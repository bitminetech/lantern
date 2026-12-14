import LanternReference.UpgradeBuilderCount
import LanternProofs.ARM64.UpgradeBuilderCount

namespace Lantern.ARM64.lantern_upgrade_builder_count

abbrev machine := Lantern.ARM64.UpgradeBuilderCount.machine
abbrev stepBound := Lantern.ARM64.UpgradeBuilderCount.stepBound

theorem equal : Lantern.Reference.UpgradeBuilderCount.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.UpgradeBuilderCount.equal

theorem publicTrace : Lantern.Reference.UpgradeBuilderCount.spec.PublicTrace machine :=
  Lantern.ARM64.UpgradeBuilderCount.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeBuilderCount.ControlTrace machine
    Lantern.ARM64.UpgradeBuilderCount.controlExecution :=
  Lantern.ARM64.UpgradeBuilderCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeBuilderCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.UpgradeBuilderCount.nonVacuity

end Lantern.ARM64.lantern_upgrade_builder_count
