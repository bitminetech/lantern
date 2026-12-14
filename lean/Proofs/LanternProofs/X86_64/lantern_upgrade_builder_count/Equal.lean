import LanternReference.UpgradeBuilderCount
import LanternProofs.X86_64.UpgradeBuilderCount

namespace Lantern.X86_64.lantern_upgrade_builder_count

abbrev machine := Lantern.X86_64.UpgradeBuilderCount.machine
abbrev stepBound := Lantern.X86_64.UpgradeBuilderCount.stepBound

theorem equal : Lantern.Reference.UpgradeBuilderCount.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.UpgradeBuilderCount.equal

theorem publicTrace : Lantern.Reference.UpgradeBuilderCount.spec.PublicTrace machine :=
  Lantern.X86_64.UpgradeBuilderCount.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeBuilderCount.ControlTrace machine
    Lantern.X86_64.UpgradeBuilderCount.controlExecution :=
  Lantern.X86_64.UpgradeBuilderCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeBuilderCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.UpgradeBuilderCount.nonVacuity

end Lantern.X86_64.lantern_upgrade_builder_count
