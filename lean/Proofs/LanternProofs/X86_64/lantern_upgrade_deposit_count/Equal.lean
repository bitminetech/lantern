import LanternReference.UpgradeDepositCount
import LanternProofs.X86_64.UpgradeDepositCount

namespace Lantern.X86_64.lantern_upgrade_deposit_count

abbrev machine := Lantern.X86_64.UpgradeDepositCount.machine
abbrev stepBound := Lantern.X86_64.UpgradeDepositCount.stepBound

theorem equal : Lantern.Reference.UpgradeDepositCount.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.UpgradeDepositCount.equal

theorem publicTrace : Lantern.Reference.UpgradeDepositCount.spec.PublicTrace machine :=
  Lantern.X86_64.UpgradeDepositCount.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeDepositCount.ControlTrace machine
    Lantern.X86_64.UpgradeDepositCount.controlExecution :=
  Lantern.X86_64.UpgradeDepositCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeDepositCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.UpgradeDepositCount.nonVacuity

end Lantern.X86_64.lantern_upgrade_deposit_count
