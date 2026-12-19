import LanternReference.UpgradeSize
import LanternProofs.RISCV64.UpgradeSize

noncomputable section

namespace Lantern.RISCV64.lantern_upgrade_size

abbrev machine := Lantern.Proofs.RISCV64.UpgradeSize.machine
abbrev stepBound := Lantern.Proofs.RISCV64.UpgradeSize.stepBound

theorem equal : Lantern.Reference.UpgradeSize.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.UpgradeSize.equal

theorem publicTrace : Lantern.Reference.UpgradeSize.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.UpgradeSize.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeSize.ControlTrace machine
    Lantern.Proofs.RISCV64.UpgradeSize.controlExecution :=
  Lantern.Proofs.RISCV64.UpgradeSize.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.UpgradeSize.nonVacuity

end Lantern.RISCV64.lantern_upgrade_size
