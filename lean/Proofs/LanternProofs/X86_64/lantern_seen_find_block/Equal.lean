import LanternReference.SeenFindBlock
import LanternProofs.X86_64.RootLookup

namespace Lantern.X86_64.lantern_seen_find_block

abbrev machine := Lantern.X86_64.RootLookup.machine
abbrev stepBound := Lantern.X86_64.RootLookup.stepBound

theorem equal : Lantern.Reference.SeenFindBlock.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.RootLookup.equal .seen

theorem publicTrace : Lantern.Reference.SeenFindBlock.spec.PublicTrace machine :=
  Lantern.X86_64.RootLookup.publicTrace

theorem controlTrace : Lantern.Reference.RootLookup.ControlTrace .seen machine
    Lantern.X86_64.RootLookup.controlExecution :=
  Lantern.X86_64.RootLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFindBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.RootLookup.nonVacuity

end Lantern.X86_64.lantern_seen_find_block
