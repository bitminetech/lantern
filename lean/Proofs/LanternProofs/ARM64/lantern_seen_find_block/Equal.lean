import LanternReference.SeenFindBlock
import LanternProofs.ARM64.RootLookup

namespace Lantern.ARM64.lantern_seen_find_block

abbrev machine := Lantern.ARM64.RootLookup.machine
abbrev stepBound := Lantern.ARM64.RootLookup.stepBound

theorem equal : Lantern.Reference.SeenFindBlock.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.RootLookup.equal .seen

theorem publicTrace : Lantern.Reference.SeenFindBlock.spec.PublicTrace machine :=
  Lantern.ARM64.RootLookup.publicTrace

theorem controlTrace : Lantern.Reference.RootLookup.ControlTrace .seen machine
    Lantern.ARM64.RootLookup.controlExecution :=
  Lantern.ARM64.RootLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFindBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.RootLookup.nonVacuity

end Lantern.ARM64.lantern_seen_find_block
