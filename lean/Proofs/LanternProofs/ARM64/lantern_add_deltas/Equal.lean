import LanternReference.AddDeltas
import LanternProofs.ARM64.AddDeltas

namespace Lantern.ARM64.lantern_add_deltas

abbrev machine := Lantern.ARM64.AddDeltas.machine
abbrev stepBound := Lantern.ARM64.AddDeltas.stepBound

theorem equal : Lantern.Reference.AddDeltas.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AddDeltas.equal

theorem publicTrace : Lantern.Reference.AddDeltas.spec.PublicTrace machine :=
  Lantern.ARM64.AddDeltas.publicTrace

theorem controlTrace : Lantern.Reference.AddDeltas.ControlTrace machine
    Lantern.ARM64.AddDeltas.controlExecution :=
  Lantern.ARM64.AddDeltas.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AddDeltas.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AddDeltas.nonVacuity

end Lantern.ARM64.lantern_add_deltas
