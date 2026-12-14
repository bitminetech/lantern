import LanternReference.SeenFindRoot
import LanternProofs.ARM64.SeenFindRoot

namespace Lantern.ARM64.lantern_seen_find_root

abbrev machine := Lantern.ARM64.SeenFindRoot.machine
abbrev stepBound := Lantern.ARM64.SeenFindRoot.stepBound

theorem equal : Lantern.Reference.SeenFindRoot.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SeenFindRoot.equal

theorem publicTrace : Lantern.Reference.SeenFindRoot.spec.PublicTrace machine :=
  Lantern.ARM64.SeenFindRoot.publicTrace

theorem controlTrace : Lantern.Reference.SeenFindRoot.ControlTrace machine
    Lantern.ARM64.SeenFindRoot.controlExecution :=
  Lantern.ARM64.SeenFindRoot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFindRoot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SeenFindRoot.nonVacuity

end Lantern.ARM64.lantern_seen_find_root
