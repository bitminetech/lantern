import LanternReference.NodeEngineConsume
import LanternProofs.X86_64.NodeEngineConsume

namespace Lantern.X86_64.lantern_node_engine_consume

abbrev machine := Lantern.X86_64.NodeEngineConsume.machine
abbrev stepBound := Lantern.X86_64.NodeEngineConsume.stepBound

theorem equal : Lantern.Reference.NodeEngineConsume.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeEngineConsume.equal

theorem publicTrace : Lantern.Reference.NodeEngineConsume.spec.PublicTrace machine :=
  Lantern.X86_64.NodeEngineConsume.publicTrace

theorem controlTrace : Lantern.Reference.NodeEngineConsume.ControlTrace machine
    Lantern.X86_64.NodeEngineConsume.controlExecution :=
  Lantern.X86_64.NodeEngineConsume.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEngineConsume.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeEngineConsume.nonVacuity

end Lantern.X86_64.lantern_node_engine_consume
