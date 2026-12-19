import LanternReference.UpgradeSize
import LanternProofs.X86_64.UpgradeSize

namespace Lantern.X86_64.lantern_upgrade_size

abbrev machine := Lantern.X86_64.UpgradeSize.machine
abbrev stepBound := Lantern.X86_64.UpgradeSize.stepBound

theorem equal : Lantern.Reference.UpgradeSize.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.UpgradeSize.equal

theorem publicTrace : Lantern.Reference.UpgradeSize.spec.PublicTrace machine :=
  Lantern.X86_64.UpgradeSize.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeSize.ControlTrace machine
    Lantern.X86_64.UpgradeSize.controlExecution :=
  Lantern.X86_64.UpgradeSize.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.UpgradeSize.nonVacuity

end Lantern.X86_64.lantern_upgrade_size
