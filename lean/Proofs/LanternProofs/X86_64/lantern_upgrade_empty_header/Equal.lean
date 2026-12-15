import LanternReference.UpgradeEmptyHeader
import LanternProofs.X86_64.UpgradeEmptyHeader

namespace Lantern.X86_64.lantern_upgrade_empty_header

abbrev machine := Lantern.X86_64.UpgradeEmptyHeader.machine
abbrev stepBound := Lantern.X86_64.UpgradeEmptyHeader.stepBound

theorem equal : Lantern.Reference.UpgradeEmptyHeader.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.UpgradeEmptyHeader.equal

theorem publicTrace : Lantern.Reference.UpgradeEmptyHeader.spec.PublicTrace machine :=
  Lantern.X86_64.UpgradeEmptyHeader.publicTrace

theorem controlTrace : Lantern.Reference.UpgradeEmptyHeader.ControlTrace machine
    Lantern.X86_64.UpgradeEmptyHeader.controlExecution :=
  Lantern.X86_64.UpgradeEmptyHeader.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeEmptyHeader.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.UpgradeEmptyHeader.nonVacuity

end Lantern.X86_64.lantern_upgrade_empty_header
