import LanternReference.NodeNewCheckpoint
import LanternProofs.X86_64.NodeNewCheckpoint

namespace Lantern.X86_64.lantern_node_new_checkpoint

abbrev machine := Lantern.X86_64.NodeNewCheckpoint.machine
abbrev stepBound := Lantern.X86_64.NodeNewCheckpoint.stepBound

theorem equal : Lantern.Reference.NodeNewCheckpoint.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeNewCheckpoint.equal

theorem publicTrace : Lantern.Reference.NodeNewCheckpoint.spec.PublicTrace machine :=
  Lantern.X86_64.NodeNewCheckpoint.publicTrace

theorem controlTrace : Lantern.Reference.NodeNewCheckpoint.ControlTrace machine
    Lantern.X86_64.NodeNewCheckpoint.controlExecution :=
  Lantern.X86_64.NodeNewCheckpoint.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeNewCheckpoint.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeNewCheckpoint.nonVacuity

end Lantern.X86_64.lantern_node_new_checkpoint
