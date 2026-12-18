import LanternReference.ProduceSlashed
import LanternProofs.ARM64.ProduceSlashed

namespace Lantern.ARM64.lantern_produce_slashed

abbrev machine := Lantern.ARM64.ProduceSlashed.machine
abbrev stepBound := Lantern.ARM64.ProduceSlashed.stepBound

theorem equal : Lantern.Reference.ProduceSlashed.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.ProduceSlashed.equal

theorem publicTrace : Lantern.Reference.ProduceSlashed.spec.PublicTrace machine :=
  Lantern.ARM64.ProduceSlashed.publicTrace

theorem controlTrace : Lantern.Reference.ProduceSlashed.ControlTrace machine
    Lantern.ARM64.ProduceSlashed.controlExecution :=
  Lantern.ARM64.ProduceSlashed.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceSlashed.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.ProduceSlashed.nonVacuity

end Lantern.ARM64.lantern_produce_slashed
