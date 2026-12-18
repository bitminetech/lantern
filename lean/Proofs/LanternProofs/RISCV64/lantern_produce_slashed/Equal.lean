import LanternReference.ProduceSlashed
import LanternProofs.RISCV64.ProduceSlashed

noncomputable section

namespace Lantern.RISCV64.lantern_produce_slashed

abbrev machine := Lantern.RISCV64.ProduceSlashed.machine
abbrev stepBound := Lantern.RISCV64.ProduceSlashed.stepBound

theorem equal : Lantern.Reference.ProduceSlashed.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.ProduceSlashed.equal

theorem publicTrace : Lantern.Reference.ProduceSlashed.spec.PublicTrace machine :=
  Lantern.RISCV64.ProduceSlashed.publicTrace

theorem controlTrace : Lantern.Reference.ProduceSlashed.ControlTrace machine
    Lantern.RISCV64.ProduceSlashed.controlExecution :=
  Lantern.RISCV64.ProduceSlashed.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceSlashed.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.ProduceSlashed.nonVacuity

end Lantern.RISCV64.lantern_produce_slashed
