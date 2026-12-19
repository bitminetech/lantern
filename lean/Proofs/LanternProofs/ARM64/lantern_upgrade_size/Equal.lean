import LanternReference.UpgradeSize
import LanternProofs.ARM64.UpgradeSize

namespace Lantern.ARM64.lantern_upgrade_size

abbrev machine := Lantern.ARM64.UpgradeSize.machine
abbrev stepBound := Lantern.ARM64.UpgradeSize.stepBound

theorem equal : Lantern.Reference.UpgradeSize.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.UpgradeSize.equal

theorem publicTrace : Lantern.Reference.UpgradeSize.spec.PublicTrace machine :=
  Lantern.ARM64.UpgradeSize.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeSize.ControlTrace machine
    Lantern.ARM64.UpgradeSize.controlExecution :=
  Lantern.ARM64.UpgradeSize.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.UpgradeSize.nonVacuity

end Lantern.ARM64.lantern_upgrade_size
