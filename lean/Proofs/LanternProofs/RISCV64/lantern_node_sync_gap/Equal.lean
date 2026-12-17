import LanternReference.NodeSyncGap
import LanternProofs.RISCV64.NodeSyncGap

noncomputable section

namespace Lantern.RISCV64.lantern_node_sync_gap

abbrev machine := Lantern.RISCV64.NodeSyncGap.machine
abbrev stepBound := Lantern.RISCV64.NodeSyncGap.stepBound

theorem equal : Lantern.Reference.NodeSyncGap.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeSyncGap.equal

theorem publicTrace : Lantern.Reference.NodeSyncGap.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeSyncGap.publicTrace

theorem controlTrace : Lantern.Reference.NodeSyncGap.ControlTrace machine
    Lantern.RISCV64.NodeSyncGap.controlExecution :=
  Lantern.RISCV64.NodeSyncGap.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeSyncGap.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeSyncGap.nonVacuity

end Lantern.RISCV64.lantern_node_sync_gap
