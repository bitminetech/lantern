import LanternReference.UpgradeDepositCount
import LanternProofs.RISCV64.UpgradeDepositCount

noncomputable section

namespace Lantern.RISCV64.lantern_upgrade_deposit_count

abbrev machine := Lantern.RISCV64.UpgradeDepositCount.machine
abbrev stepBound := Lantern.RISCV64.UpgradeDepositCount.stepBound

theorem equal : Lantern.Reference.UpgradeDepositCount.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.UpgradeDepositCount.equal

theorem publicTrace : Lantern.Reference.UpgradeDepositCount.spec.PublicTrace machine :=
  Lantern.RISCV64.UpgradeDepositCount.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeDepositCount.ControlTrace machine
    Lantern.RISCV64.UpgradeDepositCount.controlExecution :=
  Lantern.RISCV64.UpgradeDepositCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeDepositCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.UpgradeDepositCount.nonVacuity

end Lantern.RISCV64.lantern_upgrade_deposit_count
