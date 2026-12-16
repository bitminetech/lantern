import LanternReference.SeenKnown
import LanternProofs.ARM64.SeenKnown

namespace Lantern.ARM64.lantern_seen_known

abbrev machine := Lantern.ARM64.SeenKnown.machine
abbrev stepBound := Lantern.ARM64.SeenKnown.stepBound

theorem equal : Lantern.Reference.SeenKnown.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SeenKnown.equal

theorem publicTrace : Lantern.Reference.SeenKnown.spec.PublicTrace machine :=
  Lantern.ARM64.SeenKnown.publicTrace

theorem controlTrace : Lantern.Reference.SeenKnown.ControlTrace machine
    Lantern.ARM64.SeenKnown.controlExecution :=
  Lantern.ARM64.SeenKnown.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenKnown.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SeenKnown.nonVacuity

end Lantern.ARM64.lantern_seen_known
