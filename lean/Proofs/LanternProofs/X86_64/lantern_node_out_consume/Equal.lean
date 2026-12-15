import LanternReference.NodeOutConsume
import LanternProofs.X86_64.NodeOutConsume

namespace Lantern.X86_64.lantern_node_out_consume

abbrev machine := Lantern.X86_64.NodeOutConsume.machine
abbrev stepBound := Lantern.X86_64.NodeOutConsume.stepBound

theorem equal : Lantern.Reference.NodeOutConsume.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeOutConsume.equal

theorem publicTrace : Lantern.Reference.NodeOutConsume.spec.PublicTrace machine :=
  Lantern.X86_64.NodeOutConsume.publicTrace

theorem controlTrace : Lantern.Reference.NodeOutConsume.ControlTrace machine
    Lantern.X86_64.NodeOutConsume.controlExecution :=
  Lantern.X86_64.NodeOutConsume.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeOutConsume.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeOutConsume.nonVacuity

end Lantern.X86_64.lantern_node_out_consume
