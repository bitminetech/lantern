import LanternReference.NodeEngineConsume
import LanternProofs.ARM64.NodeEngineConsume

namespace Lantern.ARM64.lantern_node_engine_consume

abbrev machine := Lantern.ARM64.NodeEngineConsume.machine
abbrev stepBound := Lantern.ARM64.NodeEngineConsume.stepBound

theorem equal : Lantern.Reference.NodeEngineConsume.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeEngineConsume.equal

theorem publicTrace : Lantern.Reference.NodeEngineConsume.spec.PublicTrace machine :=
  Lantern.ARM64.NodeEngineConsume.publicTrace

theorem controlTrace : Lantern.Reference.NodeEngineConsume.ControlTrace machine
    Lantern.ARM64.NodeEngineConsume.controlExecution :=
  Lantern.ARM64.NodeEngineConsume.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEngineConsume.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeEngineConsume.nonVacuity

end Lantern.ARM64.lantern_node_engine_consume
