import LanternProofs.ARM64.SeenFindHeader

namespace Lantern.ARM64.lantern_seen_find_header

abbrev machine := Lantern.ARM64.SeenFindHeader.machine
abbrev stepBound := Lantern.ARM64.SeenFindHeader.stepBound

theorem equal : Lantern.Reference.SeenFindHeader.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SeenFindHeader.equal

theorem publicTrace : Lantern.Reference.SeenFindHeader.spec.PublicTrace machine :=
  Lantern.ARM64.SeenFindHeader.publicTrace

theorem controlTrace : Lantern.Reference.SeenFindHeader.ControlTrace machine
    Lantern.ARM64.SeenFindHeader.controlExecution :=
  Lantern.ARM64.SeenFindHeader.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFindHeader.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SeenFindHeader.nonVacuity

end Lantern.ARM64.lantern_seen_find_header
