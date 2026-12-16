import LanternReference.SeenFindKey
import LanternProofs.ARM64.SeenFindKey

namespace Lantern.ARM64.lantern_seen_find_key

abbrev machine := Lantern.ARM64.SeenFindKey.machine
abbrev stepBound := Lantern.ARM64.SeenFindKey.stepBound

theorem equal : Lantern.Reference.SeenFindKey.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SeenFindKey.equal

theorem publicTrace : Lantern.Reference.SeenFindKey.spec.PublicTrace machine :=
  Lantern.ARM64.SeenFindKey.publicTrace

theorem controlTrace : Lantern.Reference.SeenFindKey.ControlTrace machine
    Lantern.ARM64.SeenFindKey.controlExecution :=
  Lantern.ARM64.SeenFindKey.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFindKey.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SeenFindKey.nonVacuity

end Lantern.ARM64.lantern_seen_find_key
