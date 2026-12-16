import LanternReference.SeenFindKey
import LanternProofs.X86_64.SeenFindKey

namespace Lantern.X86_64.lantern_seen_find_key

abbrev machine := Lantern.X86_64.SeenFindKey.machine
abbrev stepBound := Lantern.X86_64.SeenFindKey.stepBound

theorem equal : Lantern.Reference.SeenFindKey.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SeenFindKey.equal

theorem publicTrace : Lantern.Reference.SeenFindKey.spec.PublicTrace machine :=
  Lantern.X86_64.SeenFindKey.publicTrace

theorem controlTrace : Lantern.Reference.SeenFindKey.ControlTrace machine
    Lantern.X86_64.SeenFindKey.controlExecution :=
  Lantern.X86_64.SeenFindKey.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFindKey.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SeenFindKey.nonVacuity

end Lantern.X86_64.lantern_seen_find_key
