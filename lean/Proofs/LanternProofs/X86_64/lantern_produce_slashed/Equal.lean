import LanternReference.ProduceSlashed
import LanternProofs.X86_64.ProduceSlashed

namespace Lantern.X86_64.lantern_produce_slashed

abbrev machine := Lantern.X86_64.ProduceSlashed.machine
abbrev stepBound := Lantern.X86_64.ProduceSlashed.stepBound

theorem equal : Lantern.Reference.ProduceSlashed.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.ProduceSlashed.equal

theorem publicTrace : Lantern.Reference.ProduceSlashed.spec.PublicTrace machine :=
  Lantern.X86_64.ProduceSlashed.publicTrace

theorem controlTrace : Lantern.Reference.ProduceSlashed.ControlTrace machine
    Lantern.X86_64.ProduceSlashed.controlExecution :=
  Lantern.X86_64.ProduceSlashed.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceSlashed.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.ProduceSlashed.nonVacuity

end Lantern.X86_64.lantern_produce_slashed
