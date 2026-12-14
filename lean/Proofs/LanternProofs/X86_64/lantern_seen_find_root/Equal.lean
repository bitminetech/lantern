import LanternReference.SeenFindRoot
import LanternProofs.X86_64.SeenFindRoot

namespace Lantern.X86_64.lantern_seen_find_root

abbrev machine := Lantern.X86_64.SeenFindRoot.machine
abbrev stepBound := Lantern.X86_64.SeenFindRoot.stepBound

theorem equal : Lantern.Reference.SeenFindRoot.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SeenFindRoot.equal

theorem publicTrace : Lantern.Reference.SeenFindRoot.spec.PublicTrace machine :=
  Lantern.X86_64.SeenFindRoot.publicTrace

theorem controlTrace : Lantern.Reference.SeenFindRoot.ControlTrace machine
    Lantern.X86_64.SeenFindRoot.controlExecution :=
  Lantern.X86_64.SeenFindRoot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFindRoot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SeenFindRoot.nonVacuity

end Lantern.X86_64.lantern_seen_find_root
