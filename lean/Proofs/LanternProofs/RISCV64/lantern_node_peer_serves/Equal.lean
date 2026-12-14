import LanternReference.NodePeerServes
import LanternProofs.RISCV64.NodePeerServes

noncomputable section

namespace Lantern.RISCV64.lantern_node_peer_serves

abbrev machine := Lantern.RISCV64.NodePeerServes.machine
abbrev stepBound := Lantern.RISCV64.NodePeerServes.stepBound

theorem equal : Lantern.Reference.NodePeerServes.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodePeerServes.equal

theorem publicTrace : Lantern.Reference.NodePeerServes.spec.PublicTrace machine :=
  Lantern.RISCV64.NodePeerServes.publicTrace

theorem controlTrace : Lantern.Reference.NodePeerServes.ControlTrace machine
    Lantern.RISCV64.NodePeerServes.controlExecution :=
  Lantern.RISCV64.NodePeerServes.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePeerServes.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodePeerServes.nonVacuity

end Lantern.RISCV64.lantern_node_peer_serves
