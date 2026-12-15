import LanternReference.UpgradeEmptyHeader
import LanternProofs.ARM64.UpgradeEmptyHeader

namespace Lantern.ARM64.lantern_upgrade_empty_header

abbrev machine := Lantern.ARM64.UpgradeEmptyHeader.machine
abbrev stepBound := Lantern.ARM64.UpgradeEmptyHeader.stepBound

theorem equal : Lantern.Reference.UpgradeEmptyHeader.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.UpgradeEmptyHeader.equal

theorem publicTrace : Lantern.Reference.UpgradeEmptyHeader.spec.PublicTrace machine :=
  Lantern.ARM64.UpgradeEmptyHeader.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeEmptyHeader.ControlTrace machine
    Lantern.ARM64.UpgradeEmptyHeader.controlExecution :=
  Lantern.ARM64.UpgradeEmptyHeader.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeEmptyHeader.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.UpgradeEmptyHeader.nonVacuity

end Lantern.ARM64.lantern_upgrade_empty_header
