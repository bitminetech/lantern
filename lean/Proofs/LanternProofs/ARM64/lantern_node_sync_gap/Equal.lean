import LanternReference.NodeSyncGap
import LanternProofs.ARM64.NodeSyncGap

namespace Lantern.ARM64.lantern_node_sync_gap

abbrev machine := Lantern.ARM64.NodeSyncGap.machine
abbrev stepBound := Lantern.ARM64.NodeSyncGap.stepBound

theorem equal : Lantern.Reference.NodeSyncGap.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeSyncGap.equal

theorem publicTrace : Lantern.Reference.NodeSyncGap.spec.PublicTrace machine :=
  Lantern.ARM64.NodeSyncGap.publicTrace

theorem controlTrace : Lantern.Reference.NodeSyncGap.ControlTrace machine
    Lantern.ARM64.NodeSyncGap.controlExecution :=
  Lantern.ARM64.NodeSyncGap.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeSyncGap.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeSyncGap.nonVacuity

end Lantern.ARM64.lantern_node_sync_gap
