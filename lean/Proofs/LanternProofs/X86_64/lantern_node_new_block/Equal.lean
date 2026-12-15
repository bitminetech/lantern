import LanternReference.NodeNewBlock
import LanternProofs.X86_64.NodeNewBlock

namespace Lantern.X86_64.lantern_node_new_block

abbrev machine := Lantern.X86_64.NodeNewBlock.machine
abbrev stepBound := Lantern.X86_64.NodeNewBlock.stepBound

theorem equal : Lantern.Reference.NodeNewBlock.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeNewBlock.equal

theorem publicTrace : Lantern.Reference.NodeNewBlock.spec.PublicTrace machine :=
  Lantern.X86_64.NodeNewBlock.publicTrace

theorem controlTrace : Lantern.Reference.NodeNewBlock.ControlTrace machine
    Lantern.X86_64.NodeNewBlock.controlExecution :=
  Lantern.X86_64.NodeNewBlock.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeNewBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeNewBlock.nonVacuity

end Lantern.X86_64.lantern_node_new_block
