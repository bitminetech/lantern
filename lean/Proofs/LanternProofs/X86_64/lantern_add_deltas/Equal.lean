import LanternReference.AddDeltas
import LanternProofs.X86_64.AddDeltas

namespace Lantern.X86_64.lantern_add_deltas

abbrev machine := Lantern.X86_64.AddDeltas.machine
abbrev stepBound := Lantern.X86_64.AddDeltas.stepBound

theorem equal : Lantern.Reference.AddDeltas.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AddDeltas.equal

theorem publicTrace : Lantern.Reference.AddDeltas.spec.PublicTrace machine :=
  Lantern.X86_64.AddDeltas.publicTrace

theorem controlTrace : Lantern.Reference.AddDeltas.ControlTrace machine
    Lantern.X86_64.AddDeltas.controlExecution :=
  Lantern.X86_64.AddDeltas.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AddDeltas.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AddDeltas.nonVacuity

end Lantern.X86_64.lantern_add_deltas
