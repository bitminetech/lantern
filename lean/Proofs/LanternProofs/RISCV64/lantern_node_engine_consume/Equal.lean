import LanternReference.NodeEngineConsume
import LanternProofs.RISCV64.NodeEngineConsume

noncomputable section

namespace Lantern.RISCV64.lantern_node_engine_consume

abbrev machine := Lantern.RISCV64.NodeEngineConsume.machine
abbrev stepBound := Lantern.RISCV64.NodeEngineConsume.stepBound

theorem equal : Lantern.Reference.NodeEngineConsume.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeEngineConsume.equal

theorem publicTrace : Lantern.Reference.NodeEngineConsume.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeEngineConsume.publicTrace

theorem controlTrace : Lantern.Reference.NodeEngineConsume.ControlTrace machine
    Lantern.RISCV64.NodeEngineConsume.controlExecution :=
  Lantern.RISCV64.NodeEngineConsume.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEngineConsume.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeEngineConsume.nonVacuity

end Lantern.RISCV64.lantern_node_engine_consume
