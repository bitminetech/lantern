import LanternReference.SeenKnown
import LanternProofs.X86_64.SeenKnown

namespace Lantern.X86_64.lantern_seen_known

abbrev machine := Lantern.X86_64.SeenKnown.machine
abbrev stepBound := Lantern.X86_64.SeenKnown.stepBound

theorem equal : Lantern.Reference.SeenKnown.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SeenKnown.equal

theorem publicTrace : Lantern.Reference.SeenKnown.spec.PublicTrace machine :=
  Lantern.X86_64.SeenKnown.publicTrace

theorem controlTrace : Lantern.Reference.SeenKnown.ControlTrace machine
    Lantern.X86_64.SeenKnown.controlExecution :=
  Lantern.X86_64.SeenKnown.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenKnown.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SeenKnown.nonVacuity

end Lantern.X86_64.lantern_seen_known
