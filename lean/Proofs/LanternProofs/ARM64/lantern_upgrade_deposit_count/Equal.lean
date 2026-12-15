import LanternReference.UpgradeDepositCount
import LanternProofs.ARM64.UpgradeDepositCount

namespace Lantern.ARM64.lantern_upgrade_deposit_count

abbrev machine := Lantern.ARM64.UpgradeDepositCount.machine
abbrev stepBound := Lantern.ARM64.UpgradeDepositCount.stepBound

theorem equal : Lantern.Reference.UpgradeDepositCount.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.UpgradeDepositCount.equal

theorem publicTrace : Lantern.Reference.UpgradeDepositCount.spec.PublicTrace machine :=
  Lantern.ARM64.UpgradeDepositCount.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeDepositCount.ControlTrace machine
    Lantern.ARM64.UpgradeDepositCount.controlExecution :=
  Lantern.ARM64.UpgradeDepositCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeDepositCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.UpgradeDepositCount.nonVacuity

end Lantern.ARM64.lantern_upgrade_deposit_count
