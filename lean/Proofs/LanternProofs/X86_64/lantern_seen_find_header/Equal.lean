import LanternProofs.X86_64.SeenFindHeader

namespace Lantern.X86_64.lantern_seen_find_header

abbrev machine := Lantern.X86_64.SeenFindHeader.machine
abbrev stepBound := Lantern.X86_64.SeenFindHeader.stepBound

theorem equal : Lantern.Reference.SeenFindHeader.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SeenFindHeader.equal

theorem publicTrace : Lantern.Reference.SeenFindHeader.spec.PublicTrace machine :=
  Lantern.X86_64.SeenFindHeader.publicTrace

theorem controlTrace : Lantern.Reference.SeenFindHeader.ControlTrace machine
    Lantern.X86_64.SeenFindHeader.controlExecution :=
  Lantern.X86_64.SeenFindHeader.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFindHeader.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SeenFindHeader.nonVacuity

end Lantern.X86_64.lantern_seen_find_header
