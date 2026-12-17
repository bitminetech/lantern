import LanternReference.NodeSyncGap
import LanternProofs.X86_64.NodeSyncGap

namespace Lantern.X86_64.lantern_node_sync_gap

abbrev machine := Lantern.X86_64.NodeSyncGap.machine
abbrev stepBound := Lantern.X86_64.NodeSyncGap.stepBound

theorem equal : Lantern.Reference.NodeSyncGap.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeSyncGap.equal

theorem publicTrace : Lantern.Reference.NodeSyncGap.spec.PublicTrace machine :=
  Lantern.X86_64.NodeSyncGap.publicTrace

theorem controlTrace : Lantern.Reference.NodeSyncGap.ControlTrace machine
    Lantern.X86_64.NodeSyncGap.controlExecution :=
  Lantern.X86_64.NodeSyncGap.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeSyncGap.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeSyncGap.nonVacuity

end Lantern.X86_64.lantern_node_sync_gap
